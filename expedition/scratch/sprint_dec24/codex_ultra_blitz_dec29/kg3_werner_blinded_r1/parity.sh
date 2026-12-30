#!/usr/bin/env bash
set -eu
export CUDA_VISIBLE_DEVICES="" TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
snapshot="$HOME/.cache/aletheia-snaps/kg3_werner_blinded_r1"
run_mode() {
    local tag=$1
    shift
    local start=$SECONDS rc=0
    echo "starting $tag python3 $*"
    python3 "$@" "$snapshot/verify_kg3_werner.py" > "$tag.out" 2>"$tag.err" || rc=$?
    echo "exit $rc after $((SECONDS-start))s"
    wc -c "$tag.err"
    sha256sum "$tag.out" "$tag.err"
    if cmp "$tag.out" "$snapshot/verify_stdout.txt"; then echo 'identical stdout'; fi
}
case "$1" in
    warning) run_mode warning -I -B -W error ;;
    base) run_mode base -I -B ;;
    optimized) run_mode optimized -I -O -B ;;
esac
