#!/usr/bin/env bash
set -eu
export CUDA_VISIBLE_DEVICES="" TMPDIR="$PWD"
one_mode() {
    local file=$1
    shift
    local start=$SECONDS rc=0
    python3 "$@" -u independent_kg3_recheck.py finish > "$file.out" 2> "$file.err" || rc=$?
    printf '%s exit %s seconds %s\n' "$file" "$rc" "$((SECONDS-start))"
    wc -c "$file.err"
    sha256sum "$file.out" "$file.err"
    if test "$rc" -eq 0; then
        sha256sum independent_coefficients.tsv
    fi
    return "$rc"
}
one_mode independent -I -B -W error
one_mode independent_opt -I -O -B
cmp independent.out independent_opt.out
echo "finish parity OK"
