Conduct an exact-$\mathbb{Z}/\mathbb{Q}$ number-theory tomography & algebraic proof/counterexample investigation on three explicit open frontier seams in Track 1A (Bala CM-ASD supercongruences & Tate-twist lifts), outputting a standalone certified Python verifier and receipt.

Working directory: `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe` (create it if missing).
Read these compact primary files FIRST (stay concise, `<=400L` slices if any file is longer):
1. `$HOME/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md`
2. `$HOME/Projects/expedition/scratch/track1a_cm_asd/probe_inert_digit.py`
3. `$HOME/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md`
4. `$HOME/Projects/expedition/scratch/track1a_cm_asd/verify_asd.py` (first 250 lines)
5. `$HOME/Projects/expedition/scratch/track1a_w4_audit_receipt.txt` (if present) and any compact findings file in `$HOME/Projects/expedition/scratch/track1a_aty_bala/` listing the 13 extra-passing rows (especially the 4 residual unclassified rows mentioned in `cm_asd_pr_and_paperv3_receipt.txt`).

Three Concrete Frontier Questions to Resolve (Exact Integer / $p$-adic Modular Arithmetic ONLY — ZERO floats!):

### Q1. Inert Prime Extra $p$-adic Digit at $r \ge 4$ & the $(s=4, p=7)$ `[2,3,5,6]` Anomaly
- Background: For $s=3,4$, $r \ge 2$, $\Delta_0 = 0$, the CM-ASD congruence holds modulo $p^{2r-1}$ (sharp at ordinary $p=m=13, n=5$: valuations `3, 5, 7, 9` for $r=2..5$). Yet inert $p=5, s=3, m=n=1$ exhibits valuations `3, 5, 8, 10` (an extra $+1$ digit at $r \ge 4$), while `s=4, p=7` showed a `[2, 3, 5, 6]` exception.
- Task: Run an exact modular sweep across inert primes ($p \equiv 2 \pmod 3$ for $s=3$: $p \in \{5, 11, 17, 23\}$; $p \equiv 3 \pmod 4$ for $s=4$: $p \in \{7, 11, 19, 23\}$) for $r \in \{1, 2, 3, 4, 5\}$ (and $r=6$ where fast), across $m \in \{-3..3\}$ and $n \in \{1..4\}$, tracking exact $v_p((Q_a \Delta)_r)$ (and the individual operator terms).
- Goal: Determine whether the extra $+1$ digit at $r \ge 4$ is (a) a universal inert law modulo an explicit condition on $(p, m, n)$, (b) a $p$-adic valuation jump driven by a specific binomial/Legendre/harmonic term (identify the exact closed formula!), OR (c) falsified by a minimal counterexample $(s, p, m, n, r)$ where inert $v_p = 2r - 1$ at $r = 4$ or $5$! Also explain the exact mechanism of the `s=4, p=7` `[2,3,5,6]` anomaly.

### Q2. Open $Q_{21} \ge 3r - 4$ Conjecture & Joint Reduction of $G(H - N H^2/2) \pmod{N^2}$
- Background: From `scratch/track1a_tate_twist_w4/FINDINGS.md`, `Q21 >= 3r - 4` is open and implies the inert Tate-twist slope $\lfloor 5r/2 \rfloor - 2$ by two-step induction; the next step noted was proving joint reduction of $G(H - N H^2/2) \pmod{N^2}$ for $Q_{21}$.
- Task: Inspect the exact definition of $G, H, N, Q_{21}$ in `scratch/track1a_tate_twist_w4/`, compute exact $p$-adic valuations of $G(H - N H^2/2)$, $Q_{21}$, and the residual modulo $N^2$ and $N^3$ for primes $p \in \{5, 7, 11, 13\}$, $r \in \{1..6\}$, across non-trivial $(m, n)$ pairs.
- Goal: Either derive the exact algebraic congruence proving $G(H - N H^2/2) \equiv 0 \pmod{N^2}$ (and whether it actually closes $Q_{21} \ge 3r - 4$ cleanly for all $p \ge 5$, or requires an extra guard on $p, m, n$!), OR produce the exact minimal counterexample / valuation defect obstruction!

### Q3. The 4 Residual Unclassified Extra-Passing Rows
- Task: Locate the exact 4 residual unclassified extra-passing rows from the Bala supercongruence grid (via `track1a_aty_bala/` or `track1a_cm_asd/` or `track1a_w4_audit/`). Compute their exact invariants (prime $p$, step $s$, parameters, Frobenius trace / $j$-invariant / quadratic symbol / $p$-adic digit expansions / modular congruence classes) and determine whether they share an exact algebraic congruence mechanism or represent accidental modular coincidences (`N0`).

Deliverables & Strict Verification Rules:
1. Write `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe/verify_inert_q21_probe.py`:
   - Pure exact integer / `fractions.Fraction` arithmetic (ZERO floats in any check).
   - ZERO bare `assert` statements (use explicit check counters and raise `ValueError` on mismatch).
   - Emit deterministic JSON certificate `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe/TRACK1A_INERT_Q21_CERT.json` (sorted keys, `sha256` printed).
2. Run 3-way isolated parity check (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical outputs and `0` failures.
3. Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/track1a_inert_q21_probe"` -> MUST `PASS`.
4. Write a concise `<=15` line summary receipt to `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe_receipt.txt` containing:
   - `CHECKS=...`
   - `FAILURES=0`
   - `CERT_SHA256=...`
   - `PY_3X_PARITY=PASS`
   - `AUDIT_CHECK=PASS`
   - `Q1_INERT_VERDICT=...` (exact law or minimal counterexample!)
   - `Q1_S4_P7_MECHANISM=...`
   - `Q2_Q21_VERDICT=...` (exact joint-reduction proof/identity or counterexample!)
   - `Q3_RESIDUAL4_VERDICT=...`
   - `LEAN_READY_THEOREM=...` (concrete statement ready for Pure-`Init` Lean `v4.36.0`!)
   - `VERDICT=N0|N1|N2_CANDIDATE`
