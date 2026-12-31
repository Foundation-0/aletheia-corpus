# Independent Read-Only Re-Audit: Global Supremum of the Glennie $G_8$ Witness on Spin-1 Triples in $J_3(\mathbb{O})$

You are conducting a strict, independent, read-only re-audit of a revised mathematical manuscript and exact-arithmetic verification package in the current working directory.

An earlier independent audit confirmed the sharp bound `4/27`, master factorization $Q(A,B,C) = \operatorname{Im}\det[A,C]\cdot\operatorname{Im}\det M_B$, Hessian signature `(0, 20, 52)`, and core identities, but returned `PASS_WITH_FIXES` due to five specific defects (`G1`–`G5`) plus Corollary 3 (`1/54`):
1. `G1` — Step 2 simultaneous reduction had undefined operations on zero slots (`x_1 = 0` or `x_2 = 0`) and relied on a cube-root / open-orbit step.
2. `G2` — Corollary 4 maximiser orbit / stabilizer description claimed one connected $F_4$-orbit instead of checking sign-flip components and stabilizer exactness.
3. `G3` — Verifier lacked a fail-closed fixed manifest of expected check IDs (dropping checks silently still exited 0).
4. `G4` — `R4_PARITY.json` / `SHA256SUMS.txt` integrity and 3-mode reproducibility needed exact post-edit verification.
5. `G5` & Cor. 3 — Exact `1/54` constant derivation in Corollary 3 and necessity-vs-sufficiency precision in the conceptual discussion.

## Your Re-Audit Scope (Read-Only; Do Not Modify Any Files)
1. **Verify `G1`–`G5` and Cor. 3 in `MANUSCRIPT.md`:**
   - Check the repaired Step 2 reduction (zero-slot guards + orthogonal imaginary-unit construction replacing cube roots) for any algebraic gap, division-by-zero, or hidden special case across ALL spin-1 triples in $J_3(\mathbb{O})$.
   - Independently verify the two-orbit maximiser theorem ($\{Q = +4/27\}$ and $\{Q = -4/27\}$, exchanged by $B \mapsto -B$, simply transitive $F_4$-action on each, exact stabilizer).
   - Independently verify the `1/54` derivation in Corollary 3 and check Section 3–5 mathematical accuracy.
2. **Independent Execution & Adversarial Coverage Check (stdout/tmp only, zero writes in CWD):**
   - Run `python3 -I -B verify_glennie_global_j3o.py`, `python3 -I -O -B verify_glennie_global_j3o.py`, `python3 -I -B -W error verify_glennie_global_j3o.py` (confirm byte-identical outputs matching `R4_PARITY.json`).
   - Verify `sha256sum -c SHA256SUMS.txt` exits 0.
   - Check `verify_glennie_global_j3o.py` for zero floats, zero bare `assert`s, and a genuine fail-closed fixed manifest (`102/102`).
   - Test at least 5 targeted adversarial edits (piped via stdin/temp copy outside CWD, e.g., deleting a check, mutating a zero-slot case, flipping an orbit/sign assertion) to verify the verifier fails closed!
   - Spot-check `mutate_glennie_global_j3o.py` and `mutation_report.json` (`96/96` killed by assigned check).

## Required Output Format
End with a clear verdict line:
- `**VERDICT: PASS**` — if ALL of `G1`–`G5` + Cor. 3 are mathematically sound, fail-closed, and verified with zero remaining blockers, OR
- `**VERDICT: PASS_WITH_FIXES**` / `**VERDICT: FAIL**` — listing every remaining blocker with exact file/line evidence.
