SHELL := /bin/bash
.SHELLFLAGS := -eu -o pipefail -c
.PHONY: check finite replay cached source negative diagnostic
check:
	sha256sum --quiet -c SHA256SUMS
	python3 -B tools/records.py
	$(MAKE) finite
finite:
	for t in stress price endpoints entropy; do python3 -B tests/$$t.py | cmp audit/$$t.txt -; echo "PASS $$t"; done
replay:
	bash tools/run.sh replay
cached:
	@test -n "$(REPO)" || { echo 'Set REPO to a checkout with an existing Mathlib cache.'; exit 2; }
	python3 -B tools/cached.py "$(REPO)"
source:
	lake build
	lake env bash tools/run.sh source
negative:
	for case in negative negative-rigidity negative-price; do bash tools/run.sh $$case; done
diagnostic:
	ulimit -c 0; export PATH="$$(lean --print-prefix)/bin:$$PATH"; for case in negative negative-rigidity negative-price; do python3 -B tools/diagnostic.py "$$case"; done

.PHONY: degree5
degree5:
	python3 -B tests/degree5.py | cmp audit/degree5.txt -
	@echo 'PASS degree5'
