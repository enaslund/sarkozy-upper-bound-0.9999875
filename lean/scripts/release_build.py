"""Run the release build or its cache check against one stable Lake build tree."""

import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
TARGETS = ("Sarkozy", "Supplement", "Challenge", "Solution", "ClosingChallenge",
           "ClosingSolution", "FourCycleChallenge", "FourCycleSolution")


@contextmanager
def build_lock(root=ROOT):
    directory = root / ".lake"
    directory.mkdir(exist_ok=True)
    with (directory / "release-build.lock").open("a+b") as lock:
        if os.name == "nt":
            import errno
            import msvcrt
            import time

            # Windows byte-range locks may extend beyond the end of the file.
            lock.seek(0)
            while True:
                try:
                    msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
                    break
                except OSError as error:
                    if error.errno not in (errno.EACCES, errno.EDEADLK):
                        raise
                    time.sleep(0.25)
        else:
            import fcntl

            fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("check", "cache"))
    parser.add_argument("lake", nargs="+", help="Lake executable and optional global flags")
    args = parser.parse_args()
    if args.mode == "cache":
        commands = [("env", "lean", "--run", "CheckBuildCache.lean")]
    else:
        strict = ("env", "lean", "-DautoImplicit=false", "-DwarningAsError=true")
        commands = [("build", *TARGETS, "historicalProfiles"), (*strict, "Sarkozy/UpperCapsPaper/HistoricalSums.lean"),
                    (*strict, "Supplement/RunHistoricalProfiles.lean"), (*strict, "Audit.lean")]
    with build_lock():
        for command in commands:
            subprocess.run([*args.lake, *command], cwd=ROOT, check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from error
