"""Regenerate the first physical part's checked greedy receipts."""

import generate_histogram_prices as prices


BUDGET = prices.BUDGET
DIRECTORY = prices.DIRECTORY
FIRST_CANDIDATE = 19_951_587
FIRST_BIN = 174
main = prices.main
wrap = prices.wrap


def load_bins():
    return prices.load_bins("Zero")


def load_weights():
    return prices.read_chunks((DIRECTORY / "SelectedHistogramLogsData.lean").read_text(), "weights")


def replay():
    _, carries, closed = prices.replay(0, "Zero")
    return carries, closed


def render():
    return prices.data_source(0, "Zero", *replay())


if __name__ == "__main__":
    main()
