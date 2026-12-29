# VERDICT: PASS

All four previously failed gates are cured; the three passing gates carry over by an independent byte-identity proof. No residual mismatch inside `deliverable/`.

## Exact checks

1. **Strays:** 23 regular files (22 manifest payloads + `SHA256SUMS`) in subdirs `LubellMulticolour/`, `LubellRigidity/`, `verify/`; 0 symlinks, 0 `.lake` entries (the prior 120-file cache is gone), 0 `__pycache__`/`.pyc`, 0 other strays.
2. **Manifest:** `sha256sum -c SHA256SUMS` -> 22/22 OK, RC 0. `SHA256SUMS` digest `dbb514791a4ff8451bf6af0fc8d23b0a8d8bbe06a29ebc87ffc25bef8f1908d8` matches the expected value.
3. **Non-mutation (independent):** the pre-fix manifest was recovered from the prior audit's transcript (`nl -ba SHA256SUMS` dump); its reconstruction hashes to `202a34a8c76fdc7d2aaebc4c73deba8e55abdfdc6a88181486530fbc0d9d12d4`, the exact digest recorded in the prior audit report, authenticating the baseline. Diff vs current: only `README.md` changed (`4dc58c92...` -> `cd0170ae...`); 21/21 non-README entries identical, 0 added, 0 removed. All `.lean`, `.py`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `axiom_audit.txt` are byte-identical to the audited state (`axiom_audit.txt` still `3f62c9d9...` as recorded). Every claim in `FIX_LUBELL_DELIVERABLE_RECEIPT.md` reproduced.
4. **Leak scan:** all 23 files scanned byte-wise: 0 hits for `/home/`, `/Users/`, `/tmp/`, `shahid`, `sprint_dec24`, `play2_open_frontier`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, and 0 hits for PEM keys, GitHub/OpenAI/AWS/Slack/Google tokens and JWTs.
5. **apros:** `verify_apros_gate.py --dupes --strict deliverable/README.md` -> PASS, 0 failures, 0 warnings, RC 0.

## The 5 README precision items — all cured, checked against the Lean sources

- (1) README:17,29,31: table scoped to positive `k >= 1`; encoding via total `c : Sub n → Fin k` (matches `Upper.lean:28`); `Splits 0 F` uninhabited, even for `F = []`, stated explicitly.
- (2) README:91,93: exhaustive loop `k = 1..n-1` for `n = 4, 5` (374 / 11,479 families, matching the prior oracle counts); higher `k` covered by explicit extremal witnesses for `n <= 8`, full-lattice value by containment and padding, not exhaustive search.
- (3) README:113: weight-1 colours unclassified; `k = n-2` equality cases unclassified qualified to `n >= 5`, with `n = 4, k = 2` noted as classified by `multicolour_equality`.
- (4) README:43,57,75: standalone `pair_gap` scope — legal family with sizes in `[2, n-2]`, pairs (`j = 2`) and co-pairs (`j = n-2`), bound `1 - 1/C(n,2)` (matches `Middle.lean:161-164`); honest prior-art status for `anti_gap` and `pair_gap` (short search, no priority claim, LYM-stability relation).
- (5) README:63-73: complete credit — `LyLyTM/lubellposet-lab` (finite computations for n = 4,5,6 and the F_M census, no general proof), `Matthew-Eucaristo`, `Infinilux`, `isitsolved/lean-receipts`, `Foundation-0/math0#439`, and the source paper's Ramsey bound `R_k = k + 2` stated for `k >= 2`.
- Cross-check of the README table against `Values.lean:170,178,288,301`: `near_value` (`5 <= n`, `n != 6`, `k+2 = n`), `main_value` (`4 <= n`, `k >= 2`, `k = 2 or k+3 <= n`), `six_value` (`n = 6`, `k = 4`, `4 + 2/C(6,3)`), `full_value` (`k >= n-1`, value `n-1`) — all match.

## Gate disposition

| Gate | Prior | Now |
|---|---|---|
| 1 Manifest and base files | FAIL | PASS (strays gone) |
| 2 Build, kernel, axioms | PASS | PASS (byte-identical carry-over) |
| 3 Statements, zero-colour scope | FAIL | PASS (cured, item 1) |
| 4 Independent rational oracle | PASS | PASS (byte-identical carry-over) |
| 5 Python parity | PASS | PASS (byte-identical carry-over) |
| 6 Claims, scope, prior art | FAIL | PASS (items 2-5) |
| 7 Release hygiene | FAIL | PASS (0 leaks, apros 0/0) |

Residual (outside the 23-file deliverable): the companion `OPUS56_LUBELL_TRIPLE_REPORT.md` still carries pre-fix wording and is not manifest-listed; prior-audit online-priority and PR-head items remain outside on-disk scope, which README:75 now states honestly.
