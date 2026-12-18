#!/usr/bin/env bash
# Run leanprover/comparator on PaleyChallenges/comparator.json, including the NanoDa kernel.
# Usage: scripts/verify_comparator.sh
#
# Environment:
#   COMPARATOR_BIN, COMPARATOR_LEAN4EXPORT  existing binaries (otherwise cloned and built in cache)
#   COMPARATOR_LANDRUN, COMPARATOR_NANODA   landrun and nanoda_bin (default: found in PATH)
#   PALEY_COMPARATOR_CACHE                  tool cache (default: ~/.cache/paley-comparator)
#   LEAN_NUM_THREADS                        threads for prebuild and comparator (default 4)
set -euo pipefail
if [ "$#" -ne 0 ]; then
  echo "usage: scripts/verify_comparator.sh" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
config=PaleyChallenges/comparator.json
cache=${PALEY_COMPARATOR_CACHE:-"$HOME/.cache/paley-comparator"}
comparator=${COMPARATOR_BIN:-"$cache/comparator/.lake/build/bin/comparator"}
lean4export=${COMPARATOR_LEAN4EXPORT:-"$cache/lean4export/.lake/build/bin/lean4export"}
landrun=${COMPARATOR_LANDRUN:-$(command -v landrun || true)}
nanoda=${COMPARATOR_NANODA:-$(command -v nanoda_bin || true)}
for tool in "$comparator" "$lean4export" "$landrun" "$nanoda"; do
  [ -n "$tool" ] && [ -x "$tool" ] || {
    echo "error: comparator, lean4export, landrun and nanoda_bin must be executable" >&2
    exit 1
  }
done

cd "$root"
[ -f "$config" ] || { echo "error: $config not found" >&2; exit 1; }
python3 scripts/build_challenge.py --check

rm -rf "$root/.lake/build/lib/lean/PaleyChallenges" "$root/.lake/build/ir/PaleyChallenges"
echo "=== comparator: PaleyChallenges"
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4} nice -n 10   lake build PaleyChallenges.Challenge PaleyChallenges.Solution < /dev/null || {
  echo "=== PaleyChallenges: FAIL (build)"; exit 1;
}
if COMPARATOR_LEAN4EXPORT="$lean4export" COMPARATOR_NANODA="$nanoda"   COMPARATOR_LANDRUN="$landrun" LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}   nice -n 10 lake env "$comparator" "$config"; then
  echo "=== PaleyChallenges: PASS"
else
  echo "=== PaleyChallenges: FAIL"; exit 1;
fi
