#!/usr/bin/env bash
# Run from formal/ after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify.py 2>&1 | tee logs/axioms-and-controls.txt
leanchecker -v --fresh Books 2>&1 | tee logs/kernel-Books.txt
grep -Fxq 'replaying Books with --fresh' logs/kernel-Books.txt
echo 'Fresh replay of Books including imports passed.'
