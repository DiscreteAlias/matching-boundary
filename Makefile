SHELL := /bin/bash
.SHELLFLAGS := -eu -o pipefail -c
.PHONY: check finite repo replay source cached negative diagnostic
.PHONY: universal-replay universal-attack universal-compare universal-source
check:
	sha256sum --quiet -c SHA256SUMS
	python3 -B check/inspect.py
	$(MAKE) finite
	$(MAKE) -C linear check
	$(MAKE) -C degree-two check
	python3 -uB universal/tools/local.py check
finite:
	for t in attack cutoff entropy replay; do python3 -B tests/$$t.py | cmp audit/$$t.txt -; echo "PASS $$t"; done
repo:
	python3 -B tests/repo_controls.py "$(REPO)" | cmp audit/repo.txt -
	python3 -B tests/attack.py --repo "$(REPO)" | cmp audit/attack-repo.txt -
	@echo 'PASS. Both cross-checks with the earlier checkout.'
replay:
	bash check/run.sh replay
	$(MAKE) -C linear replay
	$(MAKE) -C degree-two replay
	$(MAKE) universal-replay
diagnostic:
	ulimit -c 0; export PATH="$$(lean --print-prefix)/bin:$$PATH"; python3 -B check/diagnostic.py
	$(MAKE) -C linear diagnostic
	$(MAKE) -C degree-two diagnostic
	$(MAKE) universal-attack
negative:
	bash check/run.sh negative
	$(MAKE) -C linear negative
source:
	lake build
	lake env bash check/run.sh source
	$(MAKE) -C linear cached REPO="$(CURDIR)"
	$(MAKE) -C degree-two cached REPO="$(CURDIR)"
	$(MAKE) universal-source REPO="$(CURDIR)"
cached:
	@test -n "$(REPO)" || { echo 'Set REPO to the path of the earlier checkout with its dependency cache.'; exit 2; }
	python3 -B check/cached.py "$(REPO)"
	$(MAKE) -C linear cached REPO="$$(realpath -- "$(REPO)")"
	$(MAKE) -C degree-two cached REPO="$$(realpath -- "$(REPO)")"
	$(MAKE) universal-source REPO="$(REPO)"
universal-replay universal-attack:
	ulimit -c 0; export PATH="$$(lean --print-prefix)/bin:$$PATH"; python3 -uB universal/tools/local.py $(@:universal-%=%)
universal-compare universal-source:
	@test -n "$(REPO)" || { echo 'Set REPO to a matching checkout with compiled dependencies.'; exit 2; }
	export PATH="$$(lean --print-prefix)/bin:$$PATH"; python3 -uB universal/tools/local.py $(@:universal-%=%) --cache "$$(realpath -- "$(REPO)")"
