#!/usr/bin/env python3
"""Kernel-check compact archives in order, keeping an opaque result per batch.

Run under the project's Lake environment. Each token fragment is proved with
the pinned Lean compiler. After the span can be imported using only its public
olean, the temporary fragment objects can be regenerated from the archive.
Interrupted batches reuse already verified fragments with matching digests.
"""
import argparse
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

import compact_historical
import emit_historical_span
import lean_replay


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path, data):
    tmp = path.with_suffix(path.suffix+".new")
    tmp.write_bytes(data)
    tmp.replace(path)


def write_json(path, obj):
    write(path, (json.dumps(obj, sort_keys=True)+"\n").encode())


def call_lean(lean, work, name, arts, env, output=True):
    setup = work/"setup.json"
    write_json(setup, dict(name=name, isModule=True, importArts=arts,
                           package=None, dynlibs=[], plugins=[], options={}))
    cmd = [lean, "--setup="+str(setup), "-DwarningAsError=true", "-DautoImplicit=false", "-R", work]
    if output:
        cmd += ["-o", work/(name+".olean")]
    logfile = work/(name+".log")
    with logfile.open("w") as log:
        result = subprocess.run([*cmd, work/(name+".lean")], cwd=work, env=env, stdout=log,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"Lean rejected {name} (exit {result.returncode})\n{logfile.read_text()[-4000:]}")


def compile_one(lean, work, name, sources, arts, env):
    obj = work/(name+".olean")
    stamp = work/(name+".checked.json")
    src_sha = sha256(sources.encode()).hexdigest()
    if stamp.exists() and obj.exists() and json.loads(stamp.read_text()) == [src_sha, digest(obj)]:
        return obj
    write(work/(name+".lean"), sources.encode())
    call_lean(lean, work, name, arts, env)
    write_json(stamp, [src_sha, digest(obj)])
    # This directory contains only this runner's generated artifacts. The public
    # object is sufficient for the fragment's checked interface in later stages.
    for suf in (".ir", ".ir.sig", ".olean.private", ".olean.server", ".lean"):
        (work/(name+suf)).unlink(missing_ok=True)
    return obj


def verify(cut, idx, packet, record, lo, out, lean, limit, env):
    name = f"{cut}Span{idx:06}"
    work = out/("work-"+name)
    work.mkdir(exist_ok=True)
    packet_sha = digest(packet)
    if packet_sha != record["sha256"]:
        raise ValueError("generation receipt does not match its packet")
    final = out/(name+".olean")
    receipt = out/(name+".checked.json")
    if receipt.exists() and final.exists():
        prior = json.loads(receipt.read_text())
        if ([prior["packet"], prior["lo"], prior["olean"]] ==
                [packet_sha, lo, digest(final)]):
            return
    sources = emit_historical_span.sources(packet, name, lo, limit, split=True)
    arts = {}
    for module, source in sources.items():
        obj = compile_one(lean, work, module, source, arts, env)
        arts[module] = [[str(obj)], []]
    # Exercise the public interface in a distinct directory without the private
    # fragments on the search path or in the audit module's artifact mapping.
    with tempfile.TemporaryDirectory(prefix="span-audit-", dir=out) as tmp:
        audit = Path(tmp)
        public = audit/(name+".olean")
        shutil.copyfile(obj, public)
        test = f"module\nimport {name}\n#print axioms Sarkozy.Supplement.PartitionData.{name}.checked_span\n"
        (audit/"Check.lean").write_text(test)
        call_lean(lean, audit, "Check", {name: [[str(public)], []]}, env, output=False)
        axioms = " ".join((audit/"Check.log").read_text().split())
        if not axioms.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"):
            raise ValueError("unexpected transitive axiom inventory: "+axioms)
        public.replace(final)
    checked = dict(batch=idx, packet=packet_sha, lo=lo, hi=record["last"]+1, roots=record["roots"],
                   leaves=record["leaves"], olean=digest(final), axioms=axioms)
    write_json(receipt, checked)
    shutil.rmtree(work)
    print(json.dumps(checked, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packets", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, required=True, help="exclusive batch index")
    parser.add_argument("--wait-for-generation", action="store_true")
    parser.add_argument("--segment-tokens", type=int, default=512)
    parser.add_argument("--lean", default="lean", help="pinned Lean compiler in the project environment")
    args = parser.parse_args()
    if not 0 <= args.start < args.stop or args.segment_tokens < 1:
        parser.error("invalid batch range or segment size")
    packets = args.packets.resolve()
    out = args.output.resolve()
    out.mkdir(exist_ok=True, parents=True)
    manifest = packets/"manifest.json"
    generation = json.loads(manifest.read_text())
    cut = generation["cut"]
    lean = str(Path(shutil.which(args.lean) or args.lean).resolve())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(Path(x).resolve()) for x in env["LEAN_PATH"].split(os.pathsep))
    module = "Supplement/SelectedUpperRootHistoricalSpan.olean"
    span = next(Path(p)/module for p in env["LEAN_PATH"].split(os.pathsep) if (Path(p)/module).is_file())
    tools = [Path(__file__), Path(emit_historical_span.__file__), Path(compact_historical.__file__),
             Path(lean_replay.__file__), lean_replay.HERE.parent/"high_roots"/"data"/f"{cut}_factors.txt", span]
    settings = dict(generation=digest(manifest), segment_tokens=args.segment_tokens,
                    compiler=subprocess.check_output([lean, "--githash"], text=True).strip(),
                    sources={s.name: digest(s) for s in tools})
    with (out/".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        cfg = out/"manifest.json"
        if cfg.exists() and json.loads(cfg.read_text()) != settings:
            parser.error("checker or archive provenance differs from the local output manifest")
        if not cfg.exists() and any(p.name != ".lock" for p in out.iterdir()):
            parser.error("new verification requires an empty output directory")
        write_json(cfg, settings)
        for idx in range(args.start, args.stop):
            packet = packets/f"batch-{idx:06}.sroot.xz"
            generated = packet.with_suffix(".json")
            while not generated.exists():
                if not args.wait_for_generation:
                    parser.error(f"missing generated batch {idx}")
                time.sleep(15)
            previous = packets/f"batch-{idx-1:06}.sroot.json"
            lo = json.loads(previous.read_text())["last"]+1 if idx else 0
            verify(cut, idx, packet, json.loads(generated.read_text()), lo, out,
                   lean, args.segment_tokens, env)


if __name__ == "__main__":
    main()
