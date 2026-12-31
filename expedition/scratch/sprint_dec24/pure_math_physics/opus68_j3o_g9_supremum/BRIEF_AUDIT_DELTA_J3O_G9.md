# Blinded Delta Audit: Repaired `J_3(O)` `||G_9||^2` Supremum Study (Verification of All 7 Audit Repairs)

You are performing a **focused, blinded, read-only delta audit** of a repaired mathematical study in the snapshot directory you are invoked in (`MANUSCRIPT.md`, `REPORT.md`, `verify_j3o_g9_supremum.py`, `mutate_j3o_g9_supremum.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).

## Rules & Constraints
1. **Strict Read-Only Snapshot:** Do NOT edit any file inside the snapshot directory (it is `chmod a-w`). Do NOT create `__pycache__` (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`). Use `/tmp` only for ephemeral scratch scripts, and delete them before exit.
2. **Exact Deliverable Path:** Write your verdict report to:
   `$HOME/.cache/aletheia-snaps/j3o_g9_supremum_delta_audit_verdict.md`
3. **Top-Line Verdict Format (Mandatory):** Line 1-2 MUST be:
   `VERDICT: PASS` (or `PASS_WITH_FIXES` or `FAIL`)
   `P0: <n> | P1: <n> | P2: <n>`
   followed immediately by a concise verification table covering each of the 7 repaired items below plus any new findings.

## Focused Delta Audit Checklist
Independently verify from first principles that EVERY ONE of the 7 repaired items is mathematically airtight and introduces zero regressions:

1. **P1-1 (Theorem 2 gauge order & boundary `y = 0` exclusion, `MANUSCRIPT.md:95, 99, 153-161, 177, 191-199`):**
   - Check the original-coordinate bound `E = O(y^2)` as `y = sqrt(det S_2) -> 0` (excluding boundary equality without dividing by `y`).
   - Check the `y > 0` argument: applying full `SL_2` gauge `L` first, equality + strict slopes forcing transformed `S_1, S_3` scalar, hence `L I L^T` scalar of det 1 -> `L` orthogonal -> original `S_2 = y I` -> `Spin(8)` alone suffices.
   - Check continuity extension at `Delta = 0` / `d = 0` and invariants `y |p_3|^2`, `y |m_1|^2` in slots 1 and 3.

2. **P1-2 (Theorem 3 full criticality including `N = diag(1, -2, 1)`, `MANUSCRIPT.md:211-229, 288`, `verify_j3o_g9_supremum.py:1152-1176`):**
   - Check Lemma 5's closed-form `N`-derivative formula for free orthogonal column lengths `(s_1, m_1, m_2, s_2)` and angle `theta`, AND verify directly from scratch (independent evaluator) that:
     (a) at equal lengths `(s, m, m, s)` (e.g., `y = s = m = 1, sin theta = 4/5`), the `N`-derivative vanishes identically for ALL `theta` (note: an earlier draft heuristic formula `y^2 s m^2 (sin^2 theta - 80/81)[...]` was rejected by the authors as false — verify whether the authors' replacement formula and 1-line index-1<->3 swap symmetry proof are both 100% exact!);
     (b) all 78 traceless gradient components genuinely satisfy criticality at both witnesses;
     (c) differentiating `F_4` invariance at a critical point rigorously places the 52D / 28D orbit tangent spaces in the Hessian kernel, completing Theorem 3's inertia `(0, 23, 52)` and `(0, 22, 28)` and transverse local maximality proof.

3. **P2-3 (Complex frame & Hermitian conjugation conventions, `MANUSCRIPT.md:67, 111, 185`, `verify_j3o_g9_supremum.py:362, 549, 633`):**
   - Verify the specified ordered frame `(1, e_1, e_4, e_5)` with `j = e_2` and consistent conjugate-first Hermitian convention (`2<beta, gamma>`).

4. **P2-4 (Two-part Hessian precision budget, `MANUSCRIPT.md:233-243`, `verify_j3o_g9_supremum.py:1245-1247, 1325`):**
   - Verify part (a) point/direction perturbation `< 2^{-130}` and part (b) entrywise 120-bit floor `<= 23 * 2^{-120}` are both dominated by the `2^{-20}` shift.

5. **P2-5 (Closed mutation & verification gaps, `verify_j3o_g9_supremum.py:1100, 1342-1356`, `mutate_j3o_g9_supremum.py:107, 121-127, 166-178`):**
   - Verify opposite-sign `Q_8` check, independent second-derivative check (`2<g_0, g_2>`), `-6v` / `-3v` tangent check, and strict `exit 1` + empty stderr + assigned-check matching across all 107 mutants.

6. **P2-6 & P2-7 (`G_8` scale `G8x64 = 64 G_8 = 128 nabla_C Q_8`, four seeded triples + 37-variable exact polynomial cyclic identity & pairings, `MANUSCRIPT.md:50-55, 304, 324`, `REPORT.md:20-24`, `verify_j3o_g9_supremum.py:314, 507-523`):**
   - Independently confirm the polynomial identity check in `V:511-523` genuinely tests all 37 variables and has zero vacuity.

7. **Full Replay & Hygiene Check:**
   - Run `sha256sum -c SHA256SUMS.txt` (before & after), `python3 -I -B run_r4.py --check`, and confirm `84/84` checks (`2,875` items), `107/107` killed mutants, 3 isolated Python modes byte-identical, empty stderr, `0` asserts/floats/true divisions, and `0` `__pycache__`.
