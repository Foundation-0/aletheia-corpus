# Surgical Verifier Coverage-Guard Patch (`B1` & `B2`) for Glennie $G_8$ on $J_3(\mathbb{O})$

## Context
Read `REAUDIT_OPUS63B_VERDICT.md` (Section 3, `B1` and `B2`) in the current working directory.
The entire mathematics in `MANUSCRIPT.md` PASSED independent re-audit 100%. **DO NOT alter any mathematical theorem or text in `MANUSCRIPT.md` or `OPUS63_GLENNIE_G8_J3O_REPORT.md` unless a mutation/check count table needs updating (`96 -> 101`).**

## Exact Surgical Repairs Required
1. **Fix `B1` (`verify_glennie_global_j3o.py:1439–1475`):**
   - Derive the actual zero-slot presence mask directly from each generated element (not only trusting the loop label `m`), assert via fail-closed check (NO bare `assert`s, zero floats!) that all 8 distinct masks `{0,1}^3` are observed and each generated element's actual presence mask equals its declared label `m`.
   - Confirm BOTH adversarial edits from `B1` (`(a,b,c) -> (a,b,b)` and `generic_A(rng, m) -> generic_A(rng, (m[0], m[1], m[1]))`) now FAIL at `S3.step2_normal_form_reached`!
2. **Fix `B2` (`verify_glennie_global_j3o.py:1883–1952`):**
   - Independently record the actually observed determinant phases (`+i` and `-i`), actually observed signed witness values (`+4/27` and `-4/27`), and actually observed distinct initial spectral order permutations (all 6 permutations of 3 eigenvalues), and fail-closed the respective checks if any announced phase, sign, or spectral order is missing!
   - Confirm ALL THREE adversarial edits from `B2` (`(1,-1) -> (1,1)` at L1885, `n % 6 -> n % 3` at L1918, `(1,-1) -> (1,1)` at L1934) now FAIL at their assigned checks!
3. **Add 5 New Targeted Mutants to `mutate_glennie_global_j3o.py`:**
   - Add one named mutant for EACH of the 5 adversarial edits listed in `B1` (2 mutants) and `B2` (3 mutants), bringing the total mutation suite from `96` to `101` (or more), and verify **100% (`101/101`) killed by their assigned check**, `0` survived, `0` misattributed!
4. **Strict Zero-Float, Zero-Assert, 3x R4, and SHA256SUMS Verification:**
   - Run `python3 -I -B run_r4.py` (confirm 3 modes `-I -B`, `-I -O -B`, `-I -B -W error` exit 0, 0 stderr bytes, byte-identical stdout & JSON, `102/102` checks passing).
   - Run `python3 -I -B mutate_glennie_global_j3o.py` (confirm `101/101` killed, 0 survived).
   - Refresh `SHA256SUMS.txt` (matching the exact 10 core files in `SHA256SUMS.txt`) and confirm `sha256sum -c SHA256SUMS.txt` RC=0!
   - Keep `PYTHONDONTWRITEBYTECODE=1` (zero `__pycache__`).
5. **Write Receipt:**
   Write `OPUS63C_GUARDS_RECEIPT.md` summarizing the exact line changes, verification of all 5 adversarial kills, `102/102` checks, `101/101` mutations, `3x R4` hashes, and `SHA256SUMS.txt` RC=0.
