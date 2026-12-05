#!/usr/bin/env bash
# Install the N = 4, 6, 7 Lean certificates in a disposable checkout of Leaps in
# Bounds and run its own checkers on them. It modifies that checkout only; it
# never submits anything.
#
# usage: scripts/verify_leaps_direct.sh PATH/TO/LEAPS-CHECKOUT
# The checkout must be at $LEAPS_COMMIT (default below) with `formal/` set up
# (`cd formal && lake exe cache get`) and the Python requirements installed;
# set LEAPS_PYTHON to that Python.
set -euo pipefail

leaps=$(cd "${1:?usage: $0 PATH/TO/LEAPS-CHECKOUT}" && pwd)
expected=${LEAPS_COMMIT:-cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc}
actual=$(git -C "$leaps" rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
  echo "Expected Leaps in Bounds commit $expected, got $actual" >&2
  exit 1
fi

repo=$(cd "$(dirname "$0")/.." && pwd)
src="$repo/certificates/leaps-in-bounds"
cp "$src/formal/LeapsInBounds/Proofs/CircleInCircleLeanCertificate.lean" \
  "$leaps/formal/LeapsInBounds/Proofs/"
ids=(circle-in-circle-4-lower-1-sqrt2 circle-in-circle-6-lower-3 circle-in-circle-7-lower-3)
files=()
for id in "${ids[@]}"; do
  cp "$src/circle-in-circle/$id.yml" "$leaps/certificates/circle-in-circle/"
  files+=("certificates/circle-in-circle/$id.yml")
done

python=${LEAPS_PYTHON:-python3}
cd "$leaps"
"$python" scripts/check_certificates.py --allow-pending --new "${files[@]}"
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} "$python" scripts/verify_certificates.py \
  "${ids[@]}" --dry-run --base HEAD
