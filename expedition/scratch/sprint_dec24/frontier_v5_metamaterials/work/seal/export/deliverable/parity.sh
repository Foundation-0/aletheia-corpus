#!/bin/sh
# Regenerate inside a private copy so failed runs cannot change the sealed data.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
cp ./*.py lattice_solver.cpp "$tmp/"
for mode in plain optimized warnings; do
    case "$mode" in
        plain) set -- -I -B ;;
        optimized) set -- -I -O -B ;;
        warnings) set -- -I -B -W error ;;
    esac
    for prog in run_all independent_verifier audit_verifier; do
        out="$tmp/$prog.$mode"
        if [ "$prog" = run_all ]; then
            python3 "$@" "$tmp/$prog.py" --write >"$out"
            cmp results.json "$tmp/results.json"
        else
            python3 "$@" "$tmp/$prog.py" >"$out"
        fi
        cmp "$tmp/$prog.plain" "$out"
        if [ "$prog" = audit_verifier ]; then cmp audit_receipt.json "$out"; fi
        printf '%s %s ' "$mode" "$prog"
        sha256sum "$out" | cut -d' ' -f1
    done
done
