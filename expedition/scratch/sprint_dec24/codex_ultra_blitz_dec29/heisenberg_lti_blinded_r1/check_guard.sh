#!/bin/bash
set -eu
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
SNAP=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/heisenberg_lti_blinded_r1
work=$(mktemp -d "$PWD/patchtest.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cp "$SNAP/verify_heisenberg_lti.py" "$SNAP/mutate_heisenberg_lti.py" "$work"
mkdir "$work/certificates"
cp "$SNAP"/certificates/*.json "$work/certificates/"
chmod u+w "$work/verify_heisenberg_lti.py"
patch --fuzz=0 -d "$work" -p1 < candidate_hardening.patch
sha256sum "$work/verify_heisenberg_lti.py" | cut -d' ' -f1
for input in "$PWD"/probe_inputs/*.json; do
    rc=0
    python3 -I -B -W error "$work/verify_heisenberg_lti.py" "$input" > "$work/probe" || rc=$?
    test "$rc" = 1
    grep '^FAIL ' "$work/probe"
done
python3 -I -B -W error "$work/verify_heisenberg_lti.py" --jobs=6 > guarded.log
cmp "$SNAP/verification.txt" guarded.log
sha256sum guarded.log
python3 -I -B -W error "$work/mutate_heisenberg_lti.py" > guarded_mutations.log
cmp "$SNAP/mutation_audit.txt" guarded_mutations.log
sha256sum guarded_mutations.log
echo 'Guarded copy PASS'
