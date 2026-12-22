PYTHON ?= python3
LAKE ?= lake
ROOT_CAP_WORKERS ?= 4

.PHONY: verify verify-full closing middle-check help check paper lean-check lean-cache-check manifest root-caps root-cap-rows

help:
	@echo 'verify      Check the scalar assemblies and finite certificates using grouped root sums'
	@echo 'verify-full Also regenerate the two historical partitions and re-sieve the middle primes'
	@echo 'closing     Recompute all 13 intervals and check the closing against the manuscript'
	@echo 'middle-check  Re-sieve the selected prime blocks and compare them with the original CSV'
	@echo 'high-caps          Check 168 spectral endpoint tests and their selection on the 310 bands'
	@echo 'soft-nine          Reconstruct the 16 nine-label comparisons and the cubic controls'
	@echo 'tail-repairs       Verify all 94 all-prime repair coefficients and the tail polynomials'
	@echo 'dense-caps         Reconstruct the four physical dense certificates and comparison prices'
	@echo 'check       Validate release files, hashes, imports, archives and privacy checks'
	@echo 'paper       Build the PDF and independently compile the TeX upload archive'
	@echo 'lean-check  Build the Lean companion and audit all Sarkozy declarations'
	@echo 'lean-cache-check  Compare existing release-library outputs with their Lake build hashes'
	@echo 'manifest    Refresh the release inventory after intentional changes'
	@echo 'root-caps   Verify the complete LL20 and LL22 partitions and band caps'
	@echo 'root-cap-rows  Recompute the caps from the supplied integer sums'

root-caps:
	$(PYTHON) -B certificates/root_caps/verify.py --workers $(ROOT_CAP_WORKERS)

root-cap-rows:
	$(PYTHON) -B certificates/root_caps/verify.py --rows-only

check:
	$(PYTHON) -B scripts/check_release.py

paper:
	$(PYTHON) -B paper/package_publication.py

lean-check:
	cd lean && $(PYTHON) -B scripts/release_build.py check -- $(LAKE)

lean-cache-check:
	cd lean && $(PYTHON) -B scripts/release_build.py cache -- $(LAKE)

manifest:
	$(PYTHON) -B scripts/check_release.py --write-manifest

.PHONY: dense-caps
dense-caps:
	$(PYTHON) -B certificates/dense_support/verify.py

.PHONY: tail-repairs
tail-repairs:
	$(PYTHON) -B certificates/tail_repairs/verify.py

.PHONY: soft-nine
soft-nine:
	$(PYTHON) -B certificates/soft_nine/verify.py

.PHONY: high-caps
high-caps:
	$(PYTHON) -B certificates/high_roots/check.py

# The full partition replay includes the row checks.
verify: root-cap-rows dense-caps high-caps soft-nine tail-repairs closing

verify-full: root-caps dense-caps high-caps soft-nine tail-repairs closing middle-check

closing:
	$(PYTHON) -B research/epsilon_2026_10_29/check_prefix.py
	$(PYTHON) -B research/four_routes_2026_10_26/dense_moments/check_middle_histogram_independently.py
	$(PYTHON) -B research/astra_2026_10_29/local_checks.py
	$(PYTHON) -B research/epsilon_2026_10_29/verify.py

middle-check:
	$(PYTHON) -B lean/Supplement/check_selected_histogram.py --original-csv research/advance_2026_10_24/global/final_budget_partitions/exact_block_histogram.csv
	$(PYTHON) -B lean/Supplement/generate_restoration_census.py --check
