#!/usr/bin/env bash
# Run from the root of this checkout on Linux with Lean, Lake and bubblewrap.
set -euo pipefail
lake build ExpIntegral
lake env lean --trust=0 Audit.lean
lake env leanchecker ExpIntegral
mapfile -t roots < <(awk '/^#print axioms ExpIntegral\./ { print $3 }' Audit.lean)
if (( ${#roots[@]} != 9 )); then
    echo "Expected nine audited statements." >&2
    exit 1
fi
tempdir=$(mktemp -d)
trap 'rm -rf -- "$tempdir"' EXIT
lake env leanexport ExpIntegral -- "${roots[@]}" > "$tempdir/proof.ndjson"
sha256sum "$tempdir/proof.ndjson"
lake check --from-export="$tempdir/proof.ndjson" --paranoid --json
