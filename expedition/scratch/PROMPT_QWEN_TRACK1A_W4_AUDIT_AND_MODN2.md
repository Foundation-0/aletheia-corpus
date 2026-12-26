# Blinded Cross-Family Audit of Higher Tate-Twist Wave + Mod-N² Joint Reduction Attack

You are performing an independent mathematical verification and frontier proof attack. Do NOT mention model/vendor/CLI names or absolute `[REDACTED_SECRET:unix_home_path]` paths in your report.

## Primary Files to Read (Full Text)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md`
2. All Python scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/`
3. `/var/tmp/track1a_tate_twist_w4_lean/TateLift.lean` (and `lakefile.toml` / `lean-toolchain`)

## Part 1 — Rigorous Independent Mathematical & Formal Audit
Verify every single claim in `FINDINGS.md` independently (zero rubber-stamping):
1. Check the **Reflected Two-Moment Proof** for $s \in \{1, 2\}$ at $a = -4$, $p \ge 5$:
   - Verify the generating-function identity for $V(x) = \sum A_k$, the termwise carry argument proving $[k^b]_x \in x^2 \mathbb{Z}_p$, and every step yielding $v_p(\Delta_r) \ge 3h$, $v_p(D_3 \Delta_r) \ge 4h - 1$, $v_p(D_4 D_3 \Delta_r) \ge 5h - 4$, and finite loss for arbitrary $K$.
   - Independently re-verify the sharp witness $(p, m, n) = (5, -26, 1)$ at $r = 3$ (order 11 vs 12) and the $p = 7, K = 6$ obstruction.
2. Check the **Two-Step Induction** proving the inert-prime staircase $v_p(Q_0^{(1)} \Delta_r) \ge \lfloor 5r/2 \rfloor - 2$ from $v_p(Q_0^{(2)} Q_0^{(1)} \Delta_r) \ge 3r - 4$ + initial bounds. Verify edge indices ($r = 1, 2, 3, 4$) with zero off-by-one gaps.
3. Check the **$m = 0, p = 5$ Central Ratio** proof showing both (a) $3r - 4$ is optimal for $Q_2 Q_1 \Delta_r$ at every $r \ge 5$ even at inert primes, AND (b) $Q_3 Q_2 Q_1 \Delta_r$ cannot achieve slope $4$ with any fixed loss (requiring $D_3 = 1 - p^3 L$).
4. Check `/var/tmp/track1a_tate_twist_w4_lean/TateLift.lean`:
   - Confirm zero `sorry`, zero `native_decide`, exact theorem count & axiom list (`#print axioms`), non-vacuity of every hypothesis, and run `flock /tmp/lean_build.lock $HOME/.local/bin/leanchecker --fresh TateLift` inside `/var/tmp/track1a_tate_twist_w4_lean`.
   - Re-verify Python `3x -I` byte-identical parity on the verifier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/`.

## Part 2 — Frontier Attack on the Open Mod-$N^2$ Joint Reduction Lemma
Read the exact second-order constant-term reduction of $G(H - NH^2/2) \pmod{N^2}$ in `FINDINGS.md`.
- Test with an independent exact-integer/rational script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/qwen_modn2_probe.py` (`0` bare `assert`s, `3x -I` byte-identical) whether $G(H - NH^2/2) \pmod{N^2}$ satisfies an exact algebraic/Picard–Fuchs / Dwork-crystal identity (or identify the exact obstruction / required counterterm!).
- Attempt a complete proof (or pinpoint the exact minimal sub-lemma still open) for closing $v_p(Q_2 Q_1 \Delta_r) \ge 3r - 4$ unconditionally for $s \in \{3, 4\}$ (and single-trace $s = 6$).

## Output Files
1. Write full blinded audit report + mod-$N^2$ attack findings to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_TRACK1A_W4_TATE_LIFT.md` (zero host paths, zero model/vendor/CLI names, zero internal IDs; clear verdict `PASS`, `PASS_WITH_MINOR_NOTES`, or `FAIL`, plus explicit `BLOCKING` / `MINOR` lists).
2. Write a compact `<= 22`-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/blind_audit_track1a_w4_receipt.txt`.
