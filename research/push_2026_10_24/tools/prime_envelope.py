"""Interval operations imported by the selected construction.

The selected exponent uses the prime moments at Q = 19951586.
The old interpolation between two unrelated cutoffs is unused.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
PREVIOUS = ROOT / 'research/handoff_2026_10_23'
sys.path.insert(0, str(PREVIOUS / 'tools'))
from conditional_scalars import I, exp
