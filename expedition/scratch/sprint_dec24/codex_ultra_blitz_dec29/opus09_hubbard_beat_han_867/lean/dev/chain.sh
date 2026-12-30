#!/bin/bash
# chain.sh: lake build, a second no-op lake build, the axioms, leanchecker --fresh Hubbard; each stage under guard.sh, stop at the first failure
cd "$(dirname "$0")/.."; rm -f dev/chain.done; export NEED="${NEED:-10}"
run(){ out="$1"; shift; ./guard.sh "$@" > "dev/$out" 2>&1; rc=$?; echo "FINAL rc $rc $(date +%T)" >> "dev/$out"; [ $rc = 0 ] || { echo "failed: $out rc $rc" > dev/chain.done; exit $rc; }; }
run lake.out timeout 590 lake build Hubbard
run lake2.out timeout 100 lake build Hubbard
run axioms.out timeout 120 lake env lean dev/ax.lean
run checker.out timeout 600 lake env "$HOME/.local/bin/leanchecker" --fresh Hubbard
echo ok > dev/chain.done
