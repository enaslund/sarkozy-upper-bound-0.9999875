"""Replay selected proofs of the histogram, closing and physical operator estimates with independent checkers.

From the repository root on Linux x86-64, run

    elan toolchain install leanprover/lean4:v4.35.0-rc3
    cd lean
    lake exe cache get
    python3 -B scripts/check_portable_proofs.py

The default checker is Lean4Lean. Select a single witness with --witness.
For a numerical part or the conditional induction use, for example,

    python3 -B scripts/check_portable_proofs.py --engine con-ron --witness histogram-part-zero
    python3 -B scripts/check_portable_proofs.py --engine con-ron --jobs 4 --witness table13-induction

Use Con-Ron for --witness physical-upper-words as its dependency closure
exceeds the default Lean4Lean heartbeat limit. The whole induction can take hours. It exports the theorem with the two
partition charges as arguments. PublishedResult supplies them from the 35
physical histogram parts. Each run reports the checker and export digests,
checks the exported theorem bodies and axiom declarations, and requires the
independent checker to report a positive number of checked declarations.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from release_build import build_lock


ROOT = Path(__file__).resolve().parents[1]
HIST = "Sarkozy.PaperNumbers.HistogramReplay"
RESTORATION = "Sarkozy.RecordInduction.Selected.Restoration.Census"
WITNESSES = {
    "certificate-27-9": {
        "Supplement.SelectedUpperRootHistoricalFirstRowRegression": (
            "Sarkozy.HistoricalHigh.FirstRowReview.nonstar_at_endpoint",
            "Sarkozy.HistoricalHigh.FirstRowReview.printed_recipe_lower",
            "Sarkozy.HistoricalHigh.FirstRowReview.corrected_recipe_upper",
        ),
    },
    "historical-native-agreement": {
        "Supplement.HistoricalNativeAgreement": (
            "Sarkozy.F3Kernel.Executable.Archive.check_agrees",
            "Sarkozy.F3Kernel.Executable.Archive.numerator_agrees",
            "Sarkozy.F3Kernel.Executable.Archive.bases_agree",
        ),
    },
    "historical-census": {
        "Supplement.HistoricalExecutableHistogram": (
            "Sarkozy.F3Kernel.Executable.span_of_counted_batches",
        ),
    },
    "historical-span": {
        "Supplement.HistoricalExecutableForest": (
            "Sarkozy.F3Kernel.Executable.span_of_batches",
        ),
    },
    "ordinary-l-marginal-all": {
        "Supplement.SelectedOrdinaryMarginalComplete": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column.selected",
        ),
    },
    "historical-archive-span": {
        "Supplement.HistoricalNativeReceipt": (
            "Sarkozy.F3Kernel.Executable.Archive.span_of_archive",
        ),
    },
    "historical-archive-join": {
        "Supplement.HistoricalNativeBatchForest": (
            "Sarkozy.F3Kernel.Executable.Archive.original_of_batches",
        ),
    },
    "historical-grid": {
        "Supplement.HistoricalNativeGrid": (
            "Sarkozy.F3Kernel.Executable.Archive.grid_price",
            "Sarkozy.F3Kernel.Executable.Archive.bases_agree",
        ),
    },
    "dense-lr-all": {
        "Supplement.PhysicalUpperLineDenseLRPrices": (
            "Sarkozy.RecordInduction.Selected.Repair.DenseRecords.signedChangeAt_lr",
        ),
    },
    "dense-signed-all": {
        "Supplement.PhysicalUpperLineDenseLRPrices": (
            "Sarkozy.RecordInduction.Selected.Repair.DenseRecords.correctedForms_proved",
        ),
    },
    "matching-pair-exterior": {
        "Supplement.PhysicalSelectedMiddleMatchingExteriorLaw": (
            "Sarkozy.RecordInduction.Selected.Repair.MatchingStar.native_exterior",
        ),
    },
    "dense-rl-all": {
        "Supplement.PhysicalUpperLineDenseLowRLPrices": (
            "Sarkozy.RecordInduction.Selected.Repair.DenseRecords.signedChangeAt_rl",
        ),
    },
    "ordinary-l-all": {
        "Supplement.SelectedOrdinaryBaseVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base.selected_matching",
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base.selected_fold",
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base.selected_joint",
        ),
    },
    "finite-upper-remaining-energy": {
        "Supplement.PhysicalSelectedFiniteUpperRemainingEnergy": (
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.jointBound_of_remainingEnergy",
        ),
    },
    "finite-upper-higher-parities": {
        "Supplement.PhysicalSelectedFiniteUpperHigherSlotSum": (
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.higher_slots_sum",
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.subset_parity_caps",
        ),
    },
    "finite-upper-higher-price": {
        "Supplement.PhysicalSelectedFiniteUpperHigherPrice": (
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.higherRawPrice_le",
        ),
    },
    "finite-upper-mean-price": {
        "Supplement.PhysicalSelectedFiniteUpperPublishedPrice": (
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.publishedUpperNet",
        ),
    },
    "finite-upper-signed-mean": {
        "Supplement.PhysicalSelectedFiniteUpperPricedResidual": (
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.signed_after_priced_mean",
        ),
    },
    "finite-upper-packets": {
        "Supplement.PhysicalSelectedFiniteUpperPacketSum": (
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.packet_parity_sum",
        ),
    },
    "historical-executable": {
        "Supplement.HistoricalExecutablePrices": (
            "Sarkozy.F3Kernel.Executable.run_eq",
            "Sarkozy.F3Kernel.Executable.checkSegment_sound",
            "Sarkozy.F3Kernel.Executable.grouped_price",
        ),
    },
    "ordinary-f-matching-all": {
        "Supplement.SelectedFoldLowVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow.selected",
        ),
    },
    "ordinary-l-marginal-tail": {
        "Supplement.SelectedOrdinaryMarginalVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal.selected",
        ),
    },
    "certificate-27-9-operators": {
        "Supplement.SelectedUpperRootHistoricalFirstRowRegression": (
            "Sarkozy.HistoricalHigh.FirstRowReview.exact_nonstar_operators",
            "Sarkozy.HistoricalHigh.LL20_first_cap_of_six",
        ),
    },
    "restoration-on-blocks": {
        "Supplement.SelectedRestorationPhysicalPrices": (
            "Sarkozy.RecordInduction.Selected.Restoration.Census.selected_word_gain",
            "Sarkozy.RecordInduction.Selected.Restoration.gain_tendsto",
        ),
    },
    "ordinary-middle-density": {
        "Supplement.SelectedUpperRowConditions": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeWalk.selected",
            "Sarkozy.RecordInduction.UpperPrime.JointRows.LayerEdgeWalk.selected",
        ),
    },
    "raw-dense-repairs": {
        "Supplement.PhysicalUpperLineDenseDisjoint": (
            "Sarkozy.RecordInduction.UpperRepair.DenseMerge.shared_label_mass",
            "Sarkozy.RecordInduction.UpperRepair.DenseMerge.raw_contract_of_disjoint",
        ),
        "Supplement.PhysicalUpperLineDenseMarginals": (
            "Sarkozy.RecordInduction.UpperRepair.DenseMerge.component_completions",
            "Sarkozy.RecordInduction.UpperRepair.DenseMerge.raw_pair_density",
        ),
    },
    "paper-clique": {
        "Supplement.PhysicalCliqueSixAtom": (
            "Sarkozy.RecordInduction.PaperClique.chosen_weight",
            "Sarkozy.RecordInduction.PaperClique.query_brackets",
        ),
    },
    "actual-dense-correction": {
        "Supplement.PhysicalUpperLineDenseSelectedCorrection": (
            "Sarkozy.RecordInduction.UpperRepair.DenseMerge.selected_raw_deficits",
            "Sarkozy.RecordInduction.UpperRepair.DenseMerge.selected_coupling",
        ),
    },
    "ordinary-f-matching": {
        "Supplement.SelectedUpperRowTwinMatchTailVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail.selected",
        ),
    },
    "ordinary-l-joint-tail": {
        "Supplement.SelectedOrdinaryJointVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint.selected",
        ),
    },
    "ordinary-l-tail": {
        "Supplement.SelectedUpperRowOrdinaryLayerVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.selected_matching",
            "Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.selected_fold",
        ),
    },
    "dense-high-prices": {
        "Supplement.PhysicalUpperLineDenseHighPrices": (
            "Sarkozy.RecordInduction.Selected.Repair.DenseRecords.signedChangeAt_high",
            "Sarkozy.RecordInduction.Selected.Repair.DenseRecords.lowerCorrectedForms_iff",
        ),
    },
    "ordinary-f-joint": {
        "Supplement.SelectedUpperRowTwinJointVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint.selected",
        ),
    },
    "reserved-layer-joint-all": {
        "Supplement.SelectedReservedLowJoint": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.reserved_all",
        ),
    },
    "reserved-layer-joint": {
        "Supplement.SelectedUpperRowLayerJointReservedTail": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.reserved_above",
        ),
    },
    "ordinary-f-rows": {
        "Supplement.SelectedUpperRowTwinFoldVerified": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold.selected",
        ),
        "Supplement.SelectedUpperRowTwinMarginal": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.selected",
        ),
    },
    "reserved-layer": {
        "Supplement.SelectedUpperRowConditions": (
            "Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.selected",
            "Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal.selected",
            "Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle.selected",
        ),
    },
    "restoration": {
        "Supplement.SelectedRestorationCensus": (f"{RESTORATION}.zero_gain_count",),
        "Supplement.SelectedRestorationBlocks": (
            f"{RESTORATION}.nonempty_gates", f"{RESTORATION}.geometric_block_cap",
        ),
    },
    "coherent-middle": {
        "Supplement.SelectedMiddleCoherentLayerVerified": (
            "Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.raw_order",
        ),
    },
    "four-cycle": {
        "Supplement.FourCycleElementary": ("Sarkozy.DLK.Incidence.fourCycle",),
    },
    "histogram": {
        "Supplement.SelectedHistogramSieveWindows": (
            f"{HIST}.BitSieve.slice_of_window",
            f"{HIST}.BitSieve.matches_of_slices",
        ),
        "Supplement.SelectedHistogramBitSieveOdd": (f"{HIST}.BitSieve.checkedRange_of_masks",),
        "Supplement.SelectedHistogramPrimeLayout": (f"{HIST}.PrimeLayout.primeList_eq",),
        "Supplement.SelectedHistogramWordFold": (f"{HIST}.WordFold.transition_of_scan",),
        "Supplement.SelectedHistogramPartStream": (f"{HIST}.PartStream.entries_of_checked",),
        "Supplement.SelectedHistogramCheck": (f"{HIST}.check_iff",),
    },
    "closing": {
        "Supplement.SelectedClosingBudget": (
            "Sarkozy.RecordInduction.Selected.PublishedBound.adjacent_prices",
            "Sarkozy.RecordInduction.Selected.PublishedBound.closes_with_margin",
        ),
        "Supplement.SelectedClosingTable13": (
            "Sarkozy.RecordInduction.Selected.PublishedBound.table13JointPrice_eq",
            "Sarkozy.RecordInduction.Selected.PublishedBound.table13_closing_margin",
        ),
    },
}
EXTENDED_WITNESSES = {
    "published-physical-estimates": {
        "Supplement.PublishedResult": (
            "Sarkozy.RecordInduction.Selected.PublishedBound.cardinality_of_physical_estimates",
            "Sarkozy.RecordInduction.Selected.PublishedBound.bounds_of_physical_estimates",
        ),
    },
    "physical-upper-words": {
        "Supplement.PhysicalSelectedFiniteUpperWordCredit": (
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.positive_words_paid",
            "Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.four_energies_le_wordResidual",
        ),
    },
    "histogram-part-zero": {
        "Supplement.SelectedHistogramPartZero": (f"{HIST}.PartZero.entrySum_eq", f"{HIST}.PartZero.block_count"),
    },
    "joint-induction-core": {
        "Supplement.PhysicalSelectedJointAllowanceClosing": (
            "Sarkozy.RecordInduction.BlockClosing.PhysicalRecords.powerSavingBound_at_jointTheta",
        ),
    },
    "table13-fixed-laws": {
        "Supplement.PublishedLinePrices": ("Sarkozy.RecordInduction.Selected.PublishedBound.bounds_at_remaining_forms",),
    },
    "table13-induction": {
        "Supplement.PublishedAssumptions": ("Sarkozy.RecordInduction.Selected.PublishedBound.bounds_at_table13",),
    },
}
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def inspect_export(path, targets):
    """Read the name table, the requested theorem bodies and every axiom declaration."""
    names = {0: ""}
    found = set()
    axioms = set()
    with path.open(encoding="utf-8") as stream:
        meta = json.loads(next(stream))["meta"]
        for line in stream:
            obj = json.loads(line)
            if "in" in obj:
                if "str" in obj:
                    component = obj["str"]
                    suffix = component["str"]
                else:
                    component = obj["num"]
                    suffix = str(component["i"])
                prefix = names[component["pre"]]
                names[obj["in"]] = f"{prefix}.{suffix}" if prefix else suffix
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
            elif "thm" in obj and "value" in obj["thm"]:
                name = names[obj["thm"]["name"]]
                if name in targets:
                    found.add(name)
    missing = targets - found
    if missing:
        raise ValueError(f"Missing exported theorem bodies: {sorted(missing)}")
    unexpected = axioms - STANDARD_AXIOMS
    if unexpected:
        raise ValueError(f"Additional exported axioms: {sorted(unexpected)}")
    return meta, sorted(axioms)


def binary_sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    groups = WITNESSES | EXTENDED_WITNESSES
    parser.add_argument("--witness", choices=groups, help="run just one group of proofs")
    parser.add_argument("--engine", choices=("lean4lean", "con-ron"), default="lean4lean")
    parser.add_argument("--checker", help="path to the selected checker executable")
    parser.add_argument("--jobs", type=int, help="number of workers for Con-Ron (default 2)")
    args = parser.parse_args()

    if args.jobs is not None and (args.engine != "con-ron" or args.jobs < 1):
        parser.error("--jobs requires --engine con-ron and a positive worker count")

    lake = os.environ.get("LAKE", "lake")
    with build_lock():
        prefix = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    search_path = os.pathsep.join([str(Path(prefix) / "bin"), os.environ.get("PATH", "")])
    checker = shutil.which(args.checker or args.engine, path=search_path)
    if checker is None:
        raise SystemExit(f"{args.engine} is unavailable. Supply its executable with --checker.")
    checker = str(Path(checker).resolve())
    print(f"{args.engine} SHA-256 {binary_sha256(checker)}  {checker}", flush=True)
    selected = [args.witness] if args.witness else WITNESSES

    with tempfile.TemporaryDirectory(prefix="sarkozy-proof-exports-") as directory:
        for witness in selected:
            group = groups[witness]
            targets = [name for declarations in group.values() for name in declarations]
            path = Path(directory) / f"{witness}.jsonl"
            with build_lock():
                subprocess.run([lake, "build", *group], cwd=ROOT, check=True)
                with path.open("wb") as output:
                    subprocess.run([lake, "env", "leanexport", *group, "--", *targets],
                                   cwd=ROOT, stdout=output, check=True)
            meta, axioms = inspect_export(path, set(targets))
            print(f"{witness}: Lean {meta['lean']['version']}, export format {meta['format']['version']}, "
                  f"{path.stat().st_size:,} bytes, axioms {', '.join(axioms)}", flush=True)
            print(f"  export SHA-256 {binary_sha256(path)}", flush=True)
            for name in targets:
                print(f"  {name}", flush=True)
            if args.engine == "lean4lean":
                flags = ["--import"]
                success = r"^checked [1-9][0-9]* declarations$"
            else:
                flags = ["--verified", f"--jobs={args.jobs or 2}", "--progress=5000"]
                success = r"^con-ron: accepted [1-9][0-9]* declarations \(--verified\)$"
            process = subprocess.Popen([lake, "env", checker, *flags, str(path)], cwd=ROOT,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            with process:
                accepted = False
                for line in process.stdout:
                    print(line, end="", flush=True)
                    accepted |= bool(re.fullmatch(success, line.rstrip()))
                if process.wait():
                    raise subprocess.CalledProcessError(process.returncode, process.args)
            if not accepted:
                raise ValueError(f"{args.engine} did not report a positive number of checked declarations")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
