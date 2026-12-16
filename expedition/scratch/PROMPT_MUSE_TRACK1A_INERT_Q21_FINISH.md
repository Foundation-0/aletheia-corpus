CONTINUATION TASK — Complete, certify, and audit the exact-$\mathbb{Z}/\mathbb{Q}$ Track 1A frontier number-theory probe already started in `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe`!

Working directory: `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe`

Step 1 (Inspect Existing Work — FAST, do NOT waste turns re-reading long files):
1. Read `./_bench.py` and `./_bench2.py` (already written by the prior exploration pass!) and run them via `python3 -I -B` to see the exact outputs already discovered!
2. Read the short primary receipts/files ONLY as needed (`<=200L`):
   - `$HOME/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md`
   - `$HOME/Projects/expedition/scratch/track1a_cm_asd/probe_inert_digit.py`
   - `$HOME/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md`
   - `$HOME/Projects/expedition/scratch/track1a_w4_audit_receipt.txt` (if present) and `rg -n "extra|unclassified|residual" "$HOME/Projects/expedition/scratch/track1a_aty_bala/" "$HOME/Projects/expedition/scratch/track1a_cm_asd/" "$HOME/Projects/expedition/scratch/track1a_w4_audit/" 2>/dev/null | head -n 30`.

Step 2 (Settle ALL 3 Concrete Frontier Questions with ZERO Floats — Exact Integer / `fractions.Fraction` ONLY):
- **Q1 (Inert Extra $p$-adic Digit at $r \ge 4$ & `s=4, p=7` `[2,3,5,6]` Anomaly):**
  - Run exact modular sweep across inert primes ($s=3$: $p \in \{5, 11, 17, 23\}$; $s=4$: $p \in \{7, 11, 19, 23\}$), $r \in \{1..5\}$ (plus $r=6$ for $p=5,7$), $m \in \{-3..3\}$, $n \in \{1..4\}$.
  - Pinpoint the EXACT law OR minimal counterexample $(s, p, m, n, r)$ where inert $v_p = 2r-1$ at $r \ge 4$, AND pinpoint the exact algebraic mechanism behind the `s=4, p=7` `[2,3,5,6]` exception!
- **Q2 ($Q_{21} \ge 3r - 4$ & Joint Reduction of $G(H - N H^2/2) \pmod{N^2}$):**
  - Compute exact $p$-adic valuations of $Q_{21}$ and $G(H - N H^2/2) \pmod{N^2}$ and $\pmod{N^3}$ across $p \in \{5, 7, 11, 13\}$, $r \in \{1..5\}$ (and $r=6$ for $p=5,7$), non-trivial $(m, n)$.
  - State clearly whether $G(H - N H^2/2) \equiv 0 \pmod{N^2}$ holds universally (or with what exact prime/parameter guard!) AND whether `Q21 >= 3r - 4` holds or hits a minimal counterexample!
- **Q3 (The 4 Residual Unclassified Extra-Passing Rows):**
  - Identify the exact 4 residual unclassified extra-passing rows from the Bala grid (if located on disk; if not in `scratch/`, check `git show origin/feat/bala-cm-asd-genus1:results/bala-cm-asd-genus1/...` in `$HOME/Projects/expedition/publish/math0` READ-ONLY!), compute their exact invariants (prime, step, parameters, modular classes, $p$-adic valuations), and report whether a 3rd mechanism unifies them or they are `N0` modular coincidences.

Step 3 (Build Standalone Certified Verifier & Pass ALL Gates):
1. Remove temporary `_bench.py`/`_bench2.py` AFTER folding all exact verified checks into `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe/verify_inert_q21_probe.py`.
2. `verify_inert_q21_probe.py` MUST have ZERO bare `assert`s (use explicit counters + `raise ValueError(...)`), ZERO floats in any mathematical check, and emit deterministic sorted-key JSON certificate `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe/TRACK1A_INERT_Q21_CERT.json` with its SHA-256.
3. Verify `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical stdout & `FAILURES=0`.
4. Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/track1a_inert_q21_probe"` -> MUST `PASS`.
5. Write a concise `<=15` line receipt to BOTH:
   - `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe_receipt.txt`
   - `./track1a_inert_q21_probe_receipt.txt`
   with fields: `CHECKS=`, `FAILURES=0`, `CERT_SHA256=`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`, `Q1_INERT_VERDICT=`, `Q1_S4_P7_MECHANISM=`, `Q2_Q21_VERDICT=`, `Q3_RESIDUAL4_VERDICT=`, `LEAN_READY_THEOREM=`, `VERDICT=`.
