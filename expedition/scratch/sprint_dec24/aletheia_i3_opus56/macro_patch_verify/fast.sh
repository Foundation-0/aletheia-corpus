cd $R; for f in tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py; do python3 -I -B $f 2>&1 | tail -60 & done; wait
