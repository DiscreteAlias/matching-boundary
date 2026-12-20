#!/usr/bin/env bash
# Use already provisioned local dependencies and checker binaries.
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lean --version | grep -q '4[.]37[.]0-rc2,.*97c12b4b3a30da846df0acb6ea9bedffa21428ea'
if [[ "${1:-}" == diagnostic ]]; then
  for c in negative negative-clock negative-bridge negative-strict; do
    python3 -B tools/diagnostic.py "$c"
  done
  exit 0
fi
python3 -B tools/records.py --binaries
mkdir -p "${OUT:-out}"
work="$(mktemp -d "${OUT:-out}"/two.XXXXXXXX)"
echo "Working directory $work"
mapfile -t roots < tools/roots.txt
case "$1" in
 source)
  mkdir -p "$work/objects"
  export LEAN_PATH="$(realpath "$work/objects"):${LEAN_PATH:?Use lake env or make cached}"
  read -r -a modules <tools/modules.txt
  for name in "${modules[@]}"; do
    echo "Compiling $name"
    lean -R proof -o "$work/objects/$name.olean" "proof/$name.lean"
  done
  lean tools/axioms.lean >"$work/axioms.txt"
  lean tools/statements.lean >"$work/statements.txt"
  cmp audit/axioms.txt "$work/axioms.txt"
  cmp audit/statements.txt "$work/statements.txt"
  leanexport Strict -- "${roots[@]}" >"$work/degree-two.ndjson"
  gzip -dc exports/degree-two.ndjson.gz | cmp - "$work/degree-two.ndjson"
  echo "PASS. All ${#modules[@]} modules compiled. Statements, axiom lists and source export match."
  ;;
 replay)
  gzip -dc exports/degree-two.ndjson.gz >"$work/degree-two.ndjson"
  ;;
 *) exit 2;;
esac
python3 -B tools/export.py "$work/degree-two.ndjson" >"$work/inspect.json"
cmp "$work/inspect.json" audit/export.json
python3 -B tools/replay.py "$work/degree-two.ndjson" "$work/valid.json"
echo 'PASS. All six checker binaries accepted the proof export.'
if [[ "${CLEAN_SCRATCH:-0}" == 1 ]]; then
  rm -rf -- "$work"
fi
