#!/bin/bash
# Compile the proof and test its definitions. Usage: LEAN=/path/to/lean bash check.sh
# Lean 4.35.0, no Mathlib. Compiled files go to a temporary folder.
set -e
cd "$(dirname "$0")"; L=${LEAN:-lean}; PY=$(command -v python3 || command -v python)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cp ./*.lean compare.py "$d"; cd "$d"; export LEAN_PATH=.
# Formula and Pile do not need each other, so they are compiled at the same time.
"$L" -o Formula.olean Formula.lean & a=$!
"$L" -o Pile.olean Pile.lean & b=$!
wait $a; wait $b
"$L" -o Race.olean Race.lean
"$L" -o Check.olean Check.lean
"$PY" -B compare.py "$L"
