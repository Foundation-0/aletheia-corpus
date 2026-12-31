# Blinded Independent Pure-Mathematics Referee Report: Binary [16, 28] and Ternary [12, 32] Witt Carry Thresholds

You are an independent pure mathematician refereeing two read-only files in the current directory:
1. `report_witt_carry_16_28.md` (proofs, exhaustive reduction tables, and claims: Binary `16 <= L_2* <= 28`, all-length zero-carry whenever two binary modes have dimension 4, binary pair ranks >= 11 for `(4,5)` and `(5,5)` via 440,893 simultaneous lift tests, order-5 action on binary 5-cube exact minimum 36, Ternary `12 <= L_3* <= 32`, ternary diagonal detectors with first dimension 3 exact minimum 32).
2. `verify_witt_carry_16_28.py` (standalone exact integer verification script).

IMPORTANT READING DISCIPLINE: Read files in `<=450`-line slices so nothing is ever truncated!

## Referee Mission (Read-Only — Output Full Structured Report Directly!)
Start your response with a single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Perform an adversarial line-by-line proof & code audit on EVERY claimed theorem (pay special attention to orbit/averaging reductions, necessity vs. sufficiency in symmetry-constrained searches, and exhaustive shape/rank coverage!):
1. **Binary Lower Bound `L_2* >= 16` & Shape Exhaustion:**
   - Verify whether ALL possible mode-dimension triples `(d_1, d_2, d_3)` at length `L = 15` (and all pair ranks `(r_12, r_13, r_23)`) are exhaustively covered without any missing case (e.g., `(4, 5, 6)`, `(4, 5, 7)`, `(4, 5, 5)`, `(5, 5, 5)`, higher dimensions, degenerate/reducible modes).
   - Check the claimed theorem "Two binary modes of dimension four force zero carry at every length" (`4 x 4 x k` for arbitrary `k`!): is the reduction from arbitrary `k` to the finite orbit cover completely rigorous with zero hidden dimension cap?
   - Audit the `(4,5)` and `(5,5)` pair-rank `>= 11` proof and the 440,893 simultaneous lift tests in `verify_witt_carry_16_28.py`: does the canonical representative/orbit cover exhaust ALL isomorphism classes, and is the simultaneous mod-4 lift linear system mathematically equivalent to zero Witt carry?
2. **Simultaneous Order-5 Action Minimum `36` & Upper-Bound Search:**
   - Scrutinize EVERY symmetry-reduction / orbit-averaging / label-XOR assumption used to claim exact minimum `36` under the simultaneous order-5 action on the binary 5-cube! (Check explicitly whether any false per-orbit necessity or unproved invariant-detector averaging reduction slipped in!)
   - Verify the explicit 36-term `5 x 5 x 5` witness directly from the equations/code: does it genuinely cancel mod 2 and have nonzero Witt carry?
3. **Ternary Lower Bound `L_3* >= 12` & Diagonal Minimum `32`:**
   - Audit the prime-field `p = 3` Witt carry criterion (`mod 9` cancellation vs `mod 3` cancellation) and every step of the proof of `L_3* >= 12` (is `L = 11` genuinely excluded in UNRESTRICTED dimensions over `F_3`?).
   - Audit the claimed exact minimum `32` for ternary diagonal detectors with first dimension `3`: verify both the lower bound (`>= 32`) AND the explicit 32-term witness!
4. **Verifier Integrity & Classification:**
   - Audit `verify_witt_carry_16_28.py` in `<=450`-line slices for any algorithmic bug, skipped branch, silent truncation, tautology, or floating-point leak.
   - Classify every finding as `P0` (unsound theorem/gap/false reduction), `P1` (material proof/code/coverage omission), or `P2` (minor tightening/clarity), with exact `file:line` citations!
