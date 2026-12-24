Task: Finish `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_ratio_chain/probe_ratio_chain.py` (already written, 31 KB).

1. Running `python3 -I -B probe_ratio_chain.py` hit line 304: `CHECK FAILED: single-sum b(m-form),e,d == DP (n<=120)` — likely the `n=1` (or `n=2`) boundary condition in `b_form_m`/`e_form`/`d_form` (remember `b_form_m` holds for `n >= 2`!).
2. Fix the boundary condition cleanly, run `probe_ratio_chain.py` to completion, inspect EVERY finding on C1..C6, mediant propagation, ratio-of-ratios, explicit ratio envelope `[L, U]`, and root/interlacing structure!
3. Run 3x parity (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming bit-exact `ERZ26_RATIO_CHAIN_CERT.json` SHA-256, `0` bare `assert`s, `<= 15s` runtime.
4. Write concise structured receipt (`<= 25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_ratio_chain_receipt.txt` reporting exact PASS/FAIL + minimal witnesses for C1..C6, mediant weight monotonicity, ratio envelope, root diagnostics, `CHECKS_PASSED`, `PARITY=3/3`, `CERT_SHA256`, and `VERDICT=PASS`.
