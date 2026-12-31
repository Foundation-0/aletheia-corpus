# Independent Adversarial Mathematical & Code Audit (Pure Mathematics)

You are performing a strict, blinded, read-only audit of the 9-file self-contained study bundle in your current directory (`README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `verify_witt_fmm_bridge.py`, `independent_oracle.py`, `mutate_witt_fmm_bridge.py`, `verify_bundle.py`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).

## Audit Requirements
1. Read `README.md`, `MANUSCRIPT.md`, `verify_witt_fmm_bridge.py`, `independent_oracle.py`, `mutate_witt_fmm_bridge.py`, `verify_bundle.py`, and `BUNDLE_RECEIPT.json` in full (using `<=450`-line slices as needed).
2. Independently hand-check every core mathematical theorem, mod-4 Witt carry invariant, ternary L3 threshold bound, and counterexample for hidden assumptions, quantifier errors, or scope overclaims (`N0`/`N1`/`N2`).
3. Verify zero-shared-code independence of `independent_oracle.py`, zero bare `assert`s, zero floats, `crash_as_kill=0` mutation rigor, and that `verify_bundle.py` genuinely checks every published claim rather than print-only checks.
4. Classify issues strictly as `P0` (invalidates core theorem), `P1` (must-fix proof/code gap), or `P2` (minor polish).
5. Start your final response with the exact first line:
   `VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0: <n> | P1: <n> | P2: <n>`
