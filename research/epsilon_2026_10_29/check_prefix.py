"""Re-sieve the conductor prefix and check every interval at the paper's cutoff."""
import json
import sys
from pathlib import Path

PROVIDER = Path(__file__).resolve().parents[1] / "continuation_2026_10_24/global"
sys.path.insert(0, str(PROVIDER))
import prime_moments


def main():
    cutoff = 19951586
    stored = json.loads((PROVIDER / "prime_moments.json").read_text())
    computed = prime_moments.compute([cutoff])
    for field in ("status", "precision", "order", "source_sha256"):
        if computed[field] != stored[field]:
            raise ValueError(f"Prime moment metadata differs in {field}")
    selected = [row for row in stored["rows"] if row["Q"] == cutoff]
    if computed["status"] != "PASS" or selected != computed["rows"]:
        raise ValueError("Conductor prefix differs from the stored moment intervals")
    row, = selected
    print(f"Verified {len(row['moments'])} intervals over {row['prime_count']:,} primes "
          f"congruent to 3 modulo 4 from 7 to {cutoff:,} (exclusive).")


if __name__ == "__main__":
    main()
