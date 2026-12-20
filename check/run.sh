#!/usr/bin/env bash
# Local only. Supply trusted compiler/checkers and local packages.
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lean --version | grep -q '4[.]37[.]0-rc2,.*97c12b4b3a30da846df0acb6ea9bedffa21428ea'
mkdir -p "${OUT:-out}"
work="$(mktemp -d "${OUT:-out}"/boundary.XXXXXXXX)"
echo "Working directory $work"
mapfile -t roots < check/roots.txt
case "$1" in
 source)
  mkdir -p "$work/objects"
  export LEAN_PATH="$work/objects:${LEAN_PATH:?Use lake env or the cached target}"
  for name in Graph Degree Series Message Tree Flow Path Curve Eval Ratio Error Compare Separation Split Family Threshold Boundary; do
    echo "Compiling $name"
    lean -R proof -o "$work/objects/$name.olean" "proof/$name.lean"
  done
  lean check/axioms.lean >"$work/axioms.txt"
  lean check/statements.lean >"$work/statements.txt"
  cmp audit/axioms.txt "$work/axioms.txt"
  cmp audit/statements.txt "$work/statements.txt"
  leanexport Boundary -- "${roots[@]}" >"$work/sharp.ndjson"
  gzip -dc exports/sharp.ndjson.gz | cmp - "$work/sharp.ndjson"
  echo "All statements, axiom lists and the source export match byte for byte."
  ;;
 replay|negative)
  gzip -dc exports/sharp.ndjson.gz >"$work/sharp.ndjson"
  ;;
 *) exit 2;;
esac
if [[ "$1" == negative ]]; then
  python3 -B check/export.py "$work/sharp.ndjson" "$work/invalid.ndjson" >"$work/inspect.json"
  cmp "$work/inspect.json" audit/export.json
  echo 'One damaged proof follows. Some checkers may panic or abort.'
  python3 -B check/replay.py "$work/invalid.ndjson" "$work/negative.json" --expect-rejection
  echo 'PASS. All six statuses nonzero. Inspect diagnostics before interpreting a nonzero status.'
else
  python3 -B check/export.py "$work/sharp.ndjson" >"$work/inspect.json"
  cmp "$work/inspect.json" audit/export.json
  python3 -B check/replay.py "$work/sharp.ndjson" "$work/valid.json"
  echo 'PASS. Six valid replays.'
fi
if [[ "${CLEAN_SCRATCH:-0}" == 1 ]]; then
  rm -rf -- "$work"
fi
