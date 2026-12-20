SHELL := /bin/bash
.SHELLFLAGS := -eu -o pipefail -c
.PHONY: check finite repo replay source cached negative
check:
	sha256sum --quiet -c SHA256SUMS
	python3 -B check/inspect.py
	$(MAKE) finite
finite:
	for t in attack cutoff entropy replay; do python3 -B tests/$$t.py | cmp audit/$$t.txt -; echo "PASS $$t"; done
repo:
	python3 -B tests/repo_controls.py "$(REPO)" | cmp audit/repo.txt -
	python3 -B tests/attack.py --repo "$(REPO)" | cmp audit/attack-repo.txt -
	@echo 'PASS. Both cross-checks with the earlier checkout.'
replay:
	bash check/run.sh replay
negative:
	bash check/run.sh negative
source:
	lake build
	lake env bash check/run.sh source
cached:
	@test -n "$(REPO)" || { echo 'Set REPO to the path of the earlier checkout with its dependency cache.'; exit 2; }
	python3 -B check/cached.py "$(REPO)"
