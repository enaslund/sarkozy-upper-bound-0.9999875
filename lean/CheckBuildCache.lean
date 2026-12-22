import Lake.Build.ModuleArtifacts
import Lean.Elab.ParseImportsFast
import Lean.Util.LakePath

/-! Check first-party output bytes, sources and embedded certificate inputs
against their recorded Lake traces. Then ask Lake to check the entire release
dependency graph, including each importer's saved dependency hash. -/

open System Lean Lake

private def releaseTargets : List Name := [
  `Sarkozy, `Supplement, `Challenge, `Solution, `ClosingChallenge, `ClosingSolution,
  `FourCycleChallenge, `FourCycleSolution]

/-- Paths whose contents are embedded in declarations via `include_str`. -/
private def certificateInputs (modName : Name) : List FilePath := Id.run do
  let root : FilePath := ".." / "certificates" / "root_caps" / "data"
  let high : FilePath := ".." / "certificates" / "high_roots" / "data"
  match modName with
  | `Supplement.AnchorPrice => return ["anchors.json", "LL20_factors.txt", "LL22_factors.txt"].map (fun (name : String) => root / name)
  | `Sarkozy.UpperCapsPaper.HistoricalSums => return ["anchors.json", "LL20_sums.json", "LL22_sums.json"].map (fun (name : String) => root / name)
  | `Supplement.SelectedUpperRootHistoricalFirstRowRegression => return [root / "anchors.json"]
  | `Supplement.SelectedUpperRootHistoricalHighData =>
    return ["LL20_factors.txt", "LL22_factors.txt", "LL20_sums.json", "LL22_sums.json"].map (fun (name : String) => high / name)
  | `Supplement.HistoricalNativeBases =>
    return [root / "LL20_factors.txt", root / "LL22_factors.txt", high / "LL20_factors.txt", high / "LL22_factors.txt"]
  | `Supplement.LedgerInputs => return [root / "closing_inputs.json"]
  | `Supplement.UpperScaleRows => return [root / "bands.txt"]
  | `PrimeCertificates.UpperBands => return [root / "bands.txt", high / "route_a.json"]
  | _ => return []

private partial def recordedHash? (suffix : String) (entry : Json) : Option String := do
  let items ← entry.getArr?.toOption
  if let #[.str path, .str hash] := items then
    if path == suffix || path.endsWith ("/" ++ suffix) then return hash
  items.findSome? (recordedHash? suffix)

private def checkInput (inputs : Json) (tracePath path : FilePath) (suffix : String) : IO Unit := do
  let some expected := recordedHash? suffix inputs
    | throw <| IO.userError s!"{tracePath} has no input hash for {path}"
  let actual ← computeFileHash path true
  unless toString actual == expected do
    throw <| IO.userError s!"{path} differs from {tracePath}: expected {expected}, found {actual}"

private def checkOutputs (modName : Name) : IO Nat := do
  let buildDir : FilePath := ".lake/build"
  let libDir := buildDir / "lib" / "lean"
  let tracePath := modToFilePath libDir modName "trace"
  let trace ← IO.ofExcept <| Json.parse (← IO.FS.readFile tracePath)
  let inputs ← IO.ofExcept <| trace.getObjVal? "inputs"
  let source := modToFilePath "." modName "lean"
  checkInput inputs tracePath source (source.toString.dropPrefix "./").toString
  for path in certificateInputs modName do
    checkInput inputs tracePath path (path.toString.dropPrefix "../").toString
  let outputs ← IO.ofExcept <| trace.getObjVal? "outputs" >>= fromJson? (α := ModuleOutputDescrs)
  let libraryFiles := outputs.oleanParts.push outputs.ilean ++
    outputs.irSig?.toArray ++ outputs.ir?.toArray
  let generatedFiles := #[outputs.c] ++ outputs.bc?.toArray
  for (dir, files) in #[(libDir, libraryFiles), (buildDir / "ir", generatedFiles)] do
    for artifact in files do
      let path := modToFilePath dir modName artifact.ext
      let actual ← computeBinFileHash path
      unless actual == artifact.hash do
        throw <| IO.userError s!"{path} differs from {tracePath}: expected {artifact.hash}, found {actual}"
  return libraryFiles.size + generatedFiles.size

def main : IO Unit := do
  let roots ← IO.mkRef (`HistoricalNativeCli :: releaseTargets)
  for library in [`Sarkozy, `Supplement, `PrimeCertificates] do
    forEachModuleInDir library.toString fun name => roots.modify ((library ++ name) :: ·)
  let mut pending ← roots.get
  let mut checked : Std.HashSet Name := {}
  let mut files := 0
  while let modName :: rest := pending do
    pending := rest
    unless checked.contains modName do
      checked := checked.insert modName
      let source := modToFilePath "." modName "lean"
      let header ← parseImports' (← IO.FS.readFile source) source.toString
      for dep in header.imports do
        if [`Sarkozy, `Supplement, `PrimeCertificates].contains dep.module.getRoot then
          pending := dep.module :: pending
      files := files + (← checkOutputs modName)
  let binary : FilePath := ".lake" / "build" / "bin" / (if System.Platform.isWindows then "historicalProfiles.exe" else "historicalProfiles")
  let linkTrace ← IO.ofExcept <| Json.parse (← IO.FS.readFile (binary.addExtension "trace"))
  let expected ← IO.ofExcept <| linkTrace.getObjVal? "outputs" >>= fromJson? (α := Hash)
  let actual ← computeBinFileHash binary
  unless actual == expected do
    throw <| IO.userError s!"{binary} differs from its linker trace"
  -- A valid child and a valid importer can come from different builds.
  -- Lake recomputes the import traces in the modes used by each importer.
  let lake ← determineLakePath
  let args := #["--rehash", "--no-build", "--no-cache", "--fail-fast", "build"] ++
    releaseTargets.toArray.map (·.toString) ++ #["historicalProfiles"]
  let child ← IO.Process.spawn {
    cmd := lake.toString
    args := args
    env := #[("LAKE_ARTIFACT_CACHE", some "false")]
  }
  let status ← child.wait
  unless status == 0 do
    throw <| IO.userError s!"Lake's release dependency freshness check failed (exit {status})"
  IO.println s!"Cache integrity passed for {files} outputs of {checked.size} release modules."
