#!/bin/bash
set -eu
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
SNAP=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/heisenberg_lti_blinded_r1
record_run() {
    out=$1
    shift
    printf '%s ' "$@" > "$out.status"
    if "$@" > "$out.log" 2> "$out.err"; then
        echo 'exit=0' >> "$out.status"
    else
        rc=$?
        echo "exit=$rc" >> "$out.status"
        return "$rc"
    fi
    test ! -s "$out.err"
    sha256sum "$out.log"
}
parity_check() {
    tag=$1
    shift
    record_run "$tag.base" python3 -I -B "$@"
    record_run "$tag.opt" python3 -I -O -B "$@"
    record_run "$tag.warn" python3 -I -B -W error "$@"
    cmp "$tag.base.log" "$tag.opt.log"
    cmp "$tag.base.log" "$tag.warn.log"
}
case "$1" in
    candidate)
        parity_check candidate "$SNAP/verify_heisenberg_lti.py" --jobs=6
        cmp candidate.base.log "$SNAP/verification.txt"
        record_run mutations python3 -I -B "$SNAP/mutate_heisenberg_lti.py"
        cmp mutations.log "$SNAP/mutation_audit.txt"
        record_run torus python3 -I -B "$SNAP/verify_heisenberg_lti.py" --torus-check ;;
    independent)
        parity_check independent independent_heisenberg_recheck.py ;;
    *) exit 2 ;;
esac
