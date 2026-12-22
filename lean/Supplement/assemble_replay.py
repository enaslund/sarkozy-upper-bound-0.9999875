#!/usr/bin/env python3
"""Generate and kernel-check a balanced assembly of historical nonstar root certificates.

Examples (run from any directory, with the repository's Lean toolchain on PATH):

  python3 assemble_replay.py --cut LL20 --plan
  python3 assemble_replay.py --cut LL20 --classes 0 1 --roots-per-block 1 --output /tmp/ll20-two
  python3 assemble_replay.py --cut LL20 --full --output /scratch/ll20

Each invocation writes to its own output directory. Rerun the same command to resume.
A complete root is the smallest independently accepted unit of the historical checker.
--roots-per-block limits the number of whole roots passed to the emitter at once.
--memory-mb sets Lean's per-process memory option. Blocks compile one at a time.
"""

import argparse
import ast
from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

# Keep both installed checkers read-only, including on a --plan run.
sys.dont_write_bytecode = True
import lean_replay

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
CHECKER = lean_replay.HERE
DATA = CHECKER / "data"
sys.path.insert(0, str(CHECKER))
from check_tree import Checker


@dataclass(frozen=True)
class Root:
    key: int
    identifier: int
    mass: int


def enumerate_roots(cut):
    graph = DATA / f"{cut}_refine_graph.txt"
    order_path = DATA / f"{cut}_refine_order.txt"
    checker = Checker(SimpleNamespace(graph=graph, order_file=order_path, dmax=20, save_vals=None,
        class_costs=None, factors=None, exhaustive=False, class_order="index"))
    edges = [(i, j) for j in range(checker.n) for i in range(checker.n) if checker.sig[i][j]]
    order = list(map(int, order_path.read_text().split()))
    if sorted(order) != list(range(len(edges))):
        raise ValueError("invalid physical edge permutation")
    rank = [0] * len(edges)
    for i, edge in enumerate(order):
        rank[edge] = i
    checker.setup(edges, rank)
    roots = sorted((Root(lean_replay.key(p, edges), cid, 1 << (len(edges)-(p | a).bit_count()))
                    for cid, (p, a) in enumerate(checker.classes)), key=lambda r: r.key)
    mass = (1 << len(edges)) - checker.terminal
    if (len(roots) != lean_replay.COUNTS[cut] or len({r.key for r in roots}) != len(roots)
            or sum(r.mass for r in roots) != mass):
        raise ValueError("historical root count, uniqueness or mass differs from the physical enumeration")
    return roots, mass


def compare_reference(cut, roots):
    """Read only root headers of the previously kernel-accepted F3 reference chunks."""
    folder = LEAN / "Sarkozy" / "F3Kernel" / "CertificateData" / cut
    pos = 0
    for path in sorted(folder.glob("C[0-9][0-9][0-9][0-9].lean")):
        with path.open() as f:
            for line in f:
                if line.startswith("noncomputable def tokens : List Nat := ["):
                    literal = line.partition(" := [")[2].strip().removesuffix("]")
                    for field in literal.split(","):
                        word = int(field.strip(), 16)
                        if word % 4 == 0:
                            if pos == len(roots) or word//4 != roots[pos].key:
                                raise ValueError(f"reference header mismatch at {path.name}, position {pos}")
                            pos += 1
                    break
            else:
                raise ValueError(f"could not read the token list in {path}")
    if pos != len(roots):
        raise ValueError(f"reference lists contained {pos} headers, expected {len(roots)}")


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def identity(cut, groups, lean):
    paths = [Path(__file__), HERE / "lean_replay.py", CHECKER / "check_tree.py",
             CHECKER / "generate_tree.cpp", CHECKER / "sum_coefficients.cpp", LEAN / "lean-toolchain",
             DATA / "anchors.json"]
    for module in ("HistoricalAssembly", "PartitionDataSegment"):
        paths.append(LEAN / f".lake/build/lib/lean/Supplement/{module}.trace")
    paths.extend(DATA / f"{cut}_{f}" for f in ("refine_graph.txt", "refine_order.txt",
        "refine_factors.txt", "factors.txt", "sums.json", "tail_classes.txt"))
    return {"cut": cut, "lean": subprocess.check_output([lean, "--version"], text=True).strip(),
            "input_sha256": {p.name: file_hash(p) for p in paths},
            "groups": [[r.identifier for r in g] for g in groups]}


def save(path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(data, encoding="utf-8")
    tmp.replace(path)


class Builder:
    def __init__(self, out, lean, env, memory, lock_fd):
        self.out, self.lean, self.env, self.memory = out, lean, env, memory
        self.lock_fd = lock_fd

    def compile(self, name, source=None):
        src = self.out / (name.replace(".", "/") + ".lean")
        obj = self.out / (name.replace(".", "/") + ".olean")
        stamp = obj.with_suffix(".verified.json")
        if source is not None and (not src.exists() or src.read_text() != source):
            save(src, source)
        def objects():
            files = sorted(obj.parent.glob(obj.name + "*"))
            ir = obj.with_suffix(".ir")
            files.extend(sorted(ir.parent.glob(ir.name + "*")))
            return {p.name: file_hash(p) for p in files}
        src_sha = file_hash(src)
        if stamp.exists() and obj.exists() and json.loads(stamp.read_text()) == [src_sha, objects()]:
            return
        if stamp.exists():
            stamp.unlink()
        print(f"Checking {name}", file=sys.stderr, flush=True)
        cmd = [self.lean, "-R", self.out, "-o", obj, "-DwarningAsError=true", "-DautoImplicit=false"]
        if self.memory:
            cmd.extend(["-M", str(self.memory)])
        subprocess.run([*cmd, src], cwd=self.out, env=self.env, check=True, pass_fds=(self.lock_fd,))
        save(stamp, json.dumps([src_sha, objects()]))


def read_rows(path):
    with path.open() as f:
        for line in f:
            if line.startswith("def expected : List (List ℕ) := ["):
                break
        else:
            raise ValueError(f"missing integer rows in {path.name}")
        rows = []
        for _ in range(19):
            line = next(f).strip().rstrip(",")
            if len(rows) == 18 and line.endswith("]]"):
                line = line[:-1]
            row = ast.literal_eval(line)
            if not isinstance(row, list) or len(row) != 6 or any(type(x) != int or x < 0 for x in row):
                raise ValueError(f"invalid integer rows in {path.name}")
            rows.append(row)
        return rows


def rows_literal(rows):
    return "[\n  " + ",\n  ".join("[" + ", ".join(map(str, row)) + "]" for row in rows) + "]"


PRELUDE = """open Sarkozy.F3Kernel Sarkozy.HistoricalAssembly Sarkozy.HistoricalForest
open Sarkozy.Supplement.AnchorPrice Sarkozy.Supplement.PartitionData
"""


@dataclass
class Node:
    name: str
    lo: int
    hi: int
    mass: int
    rows: list


def leaf(builder, cut, prefix, index, roots, lo, binaries):
    raw = f"{prefix}.Block{index:06d}"
    stem = f"{cut}Block{index:06d}"
    path = builder.out / (raw.replace(".", "/") + ".lean")
    # A successful emitter writes by rename. An interrupted generator leaves no reusable source.
    digest = path.with_suffix(".emitted")
    if not (digest.exists() and path.exists() and digest.read_text() == file_hash(path)):
        with tempfile.TemporaryDirectory(dir=builder.out) as tmp:
            tmp = Path(tmp)
            ids = tmp / "ids"
            ids.write_text(" ".join(str(r.identifier) for r in roots))
            dest = tmp / "block.lean"
            subprocess.run([sys.executable, "-B", HERE / "lean_replay.py", "--cut", cut,
                "--class-file", ids, "--namespace", stem, "--generator", binaries[0],
                "--summer", binaries[1], "--output", dest], check=True)
            dest.replace(path)
        save(digest, file_hash(path))
    builder.compile(raw)
    node = Node(f"{prefix}.Leaf{index:06d}", lo, roots[-1].key+1, sum(r.mass for r in roots), read_rows(path))
    c = "." + cut.lower()
    src = f"""module

public import Supplement.HistoricalAssembly
import {raw}

public section

namespace {node.name}
{PRELUDE}
noncomputable def chunks : List CertificateChunk := [⟨{stem}.tokens, {stem}.summary⟩]
@[expose] def table : Table := rowTable {rows_literal(node.rows)}

theorem selected_keys : chunksKeys chunks = [{", ".join(str(r.key) for r in roots)}] := by
  simpa only [chunks, chunksKeys, List.append_nil] using {stem}.root_keys

theorem verified : Verified {c} {lo} {node.hi} {node.mass} chunks table := by
  have v := singleton {c} (lo := {lo}) {stem}.first_token (by decide +kernel)
    (by decide +kernel) {stem}.accepted {stem}.weights_checked
  rw [{stem}.last_checked, {stem}.counts.2] at v
  exact v

end {node.name}
"""
    builder.compile(node.name, src)
    return node


def join(builder, cut, name, a, b):
    rows = [[x+y for x, y in zip(left, right, strict=True)]
            for left, right in zip(a.rows, b.rows, strict=True)]
    node = Node(name, a.lo, b.hi, a.mass+b.mass, rows)
    src = f"""module

public import Supplement.HistoricalAssembly
import {a.name}
import {b.name}

public section

namespace {name}
{PRELUDE}
noncomputable def chunks : List CertificateChunk := {a.name}.chunks ++ {b.name}.chunks
@[expose] def table : Table := rowTable {rows_literal(rows)}

private theorem sum_eq : add {a.name}.table {b.name}.table = table := by
  funext j i odd
  exact (show ∀ j i odd, add {a.name}.table {b.name}.table j i odd = table j i odd by decide +kernel) j i odd

theorem verified : Verified .{cut.lower()} {a.lo} {b.hi} {node.mass} chunks table := by
  rw [← sum_eq]
  exact {a.name}.verified.append {b.name}.verified

end {name}
"""
    builder.compile(name, src)
    return node


def finish(builder, cut, prefix, node, full):
    name = f"{prefix}.Result"
    src = f"""module

public import Supplement.HistoricalAssembly
import {node.name}

public section

namespace {name}
{PRELUDE}
noncomputable def chunks : List CertificateChunk := {node.name}.chunks
@[expose] def table : Table := rowTable {rows_literal(node.rows)}

theorem verified : Verified .{cut.lower()} 0 {node.hi} {node.mass} chunks table := {node.name}.verified

theorem accepted : ChunksAccepted {cut} 0 chunks := verified.accepted
"""
    if full:
        expected = json.loads((DATA / f"{cut}_sums.json").read_text())["tables"]
        expected_rows = [[int(x) for pair in row for x in pair] for row in expected]
        if node.rows != expected_rows:
            raise ValueError("full parity sums differ from the published 114 integers")
        src += f"""
theorem coverage : FullCoverage .{cut.lower()} chunks := by
  apply Or.inr
  rw [verified.mass_eq, show (constants .{cut.lower()}) = {cut} by rfl, {cut}_nonstarMass]
  decide +kernel

theorem exact_prices : ∀ j i, table j i false = (entry .{cut.lower()} j (i.val+2)).evenSum ∧
    table j i true = (entry .{cut.lower()} j (i.val+2)).oddSum := by decide +kernel

theorem totalsWithin : TotalsWithin .{cut.lower()} (chunksOutputs {cut} 0 chunks) :=
  verified.within (fun j i => ⟨(exact_prices j i).1.le, (exact_prices j i).2.le⟩)

theorem operatorBounds : type_of% (@{cut}_full_weights chunks 0 accepted coverage totalsWithin) :=
  @{cut}_full_weights chunks 0 accepted coverage totalsWithin
"""
    src += f"\nend {name}\n"
    builder.compile(name, src)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--cut", choices=lean_replay.COUNTS, required=True)
    selection = p.add_mutually_exclusive_group()
    selection.add_argument("--classes", nargs="+", type=int)
    selection.add_argument("--class-file", type=Path, help="whitespace-separated original class IDs")
    selection.add_argument("--full", action="store_true", help="check the entire forest")
    p.add_argument("--plan", action="store_true", help="enumerate and summarize without creating files")
    p.add_argument("--show-roots", action="store_true", help="print each selected original class ID and its packed key")
    p.add_argument("--output", type=Path, help="directory for generated sources, objects and resumable state")
    p.add_argument("--roots-per-block", type=int, default=8)
    p.add_argument("--memory-mb", type=int, help="optional maximum memory per Lean compiler invocation")
    p.add_argument("--lake", default="lake", help="Lake executable for the pinned repository toolchain")
    args = p.parse_args()
    if args.roots_per_block < 1 or (args.memory_mb is not None and args.memory_mb < 1):
        p.error("block and memory budgets must be positive")
    if not args.plan and (not args.output or not (args.full or args.classes or args.class_file)):
        p.error("specify --output and one of --full, --classes or --class-file")
    roots, target_mass = enumerate_roots(args.cut)
    compare_reference(args.cut, roots)
    ids = args.classes
    if args.class_file:
        ids = list(map(int, args.class_file.read_text().split()))
    if ids is not None:
        chosen = set(ids)
        if not chosen or len(ids) != len(chosen) or min(ids)<0 or max(ids)>=len(roots):
            p.error("expected nonempty, distinct original class IDs within the cut")
        roots = [r for r in roots if r.identifier in chosen]
    groups = [roots[i:i+args.roots_per_block] for i in range(0, len(roots), args.roots_per_block)]
    full = len(roots) == lean_replay.COUNTS[args.cut]
    mass = sum(r.mass for r in roots)
    print(json.dumps({"cut": args.cut, "selected_roots": len(roots), "blocks": len(groups),
        "first_key": roots[0].key, "last_key": roots[-1].key, "selection_is_full": full,
        "stage": "plan" if args.plan else "inventory",
        "reference_headers_matched": lean_replay.COUNTS[args.cut], "mass": str(mass), "nonstar_mass": str(target_mass)}, sort_keys=True), flush=True)
    if args.show_roots:
        for r in roots:
            print(f"{r.identifier} {r.key}")
    if args.plan:
        return
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    # Generated modules and proof stamps must belong to this exact run and source checkout.
    manifest = out / "assembly.json"
    with (out / ".assembly.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if not manifest.exists() and any(f.name not in (".assembly.lock", "assembly.json.tmp")
                                         for f in out.iterdir()):
            p.error("new assemblies need an empty output directory")
        subprocess.run([args.lake, "build", "Supplement.HistoricalAssembly", "Supplement.PartitionDataSegment"],
                       cwd=LEAN, check=True, pass_fds=(lock.fileno(),))
        lean = subprocess.check_output([args.lake, "env", "which", "lean"], cwd=LEAN, text=True).strip()
        paths = subprocess.check_output([args.lake, "env", "printenv", "LEAN_PATH"], cwd=LEAN, text=True).strip()
        spec = identity(args.cut, groups, lean)
        if manifest.exists():
            if json.loads(manifest.read_text()) != spec:
                p.error("the selected roots, block plan or source dependencies changed; choose a new output directory")
        else:
            save(manifest, json.dumps(spec, sort_keys=True) + "\n")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *(
            str((LEAN / path).resolve()) for path in paths.split(os.pathsep))]))
        builder = Builder(out, lean, env, args.memory_mb, lock.fileno())
        prefix = "HistoricalReplay" + args.cut
        (out / prefix).mkdir(exist_ok=True)
        lo, stack = 0, []
        with tempfile.TemporaryDirectory(prefix="historical-emitter-") as tmp:
            bins = [Path(tmp) / "generate", Path(tmp) / "sum"]
            for src, exe, libs in zip(["generate_tree", "sum_coefficients"], bins,
                    [[], ["-lgmpxx", "-lgmp", "-lz"]], strict=True):
                subprocess.run(["g++", "-O3", "-std=c++17", CHECKER / f"{src}.cpp", *libs, "-o", exe], check=True)
            for i, group in enumerate(groups):
                n = leaf(builder, args.cut, prefix, i, group, lo, bins)
                lo = n.hi
                # Merge adjacent equal-sized runs immediately; at most one 114-bin table
                # per level stays live, even when the full run spans thousands of files.
                level = 0
                while stack and stack[-1][0] == level:
                    _, left = stack.pop()
                    n = join(builder, args.cut, f"{prefix}.Join{level:02d}_{i:06d}", left, n)
                    level += 1
                stack.append((level, n))
        _, n = stack.pop()
        while stack:
            level, left = stack.pop()
            n = join(builder, args.cut, f"{prefix}.Tail{level:02d}", left, n)
        finish(builder, args.cut, prefix, n, full)
        print(f"Kernel checked {prefix}.Result in {out}", flush=True)


if __name__ == "__main__":
    main()
