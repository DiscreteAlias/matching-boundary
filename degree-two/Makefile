SHELL := /bin/bash
.PHONY: check records finite replay source cached diagnostic
check: records finite
records:
	sha256sum --quiet -c SHA256SUMS
	python3 -B tools/records.py
finite:
	set -o pipefail && python3 -B tests/attack.py | tee >(cat >&2) | cmp audit/attack.txt -
	set -o pipefail && python3 -B tests/certificates.py | tee >(cat >&2) | cmp audit/certificates.txt -
replay:
	bash tools/run.sh replay
source:
	lake env bash tools/run.sh source
cached:
	@test -n "$(REPO)" || { echo 'Use make cached REPO=/path/to/local/Lake/project'; exit 1; }
	python3 -B tools/cached.py "$(REPO)"
diagnostic:
	bash tools/run.sh diagnostic
