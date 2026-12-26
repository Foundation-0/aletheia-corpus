Conduct an exact-$\mathbb{Z}/\mathbb{Q}$ frontier number-theory investigation into our brand-new **Multiplicity-Weighted Carry-Harmonic Prime-Lift Phenomenon** (`96` weighted lifts at `(4,7), (5,23), (6,13), (9,11), (10,11)` with `0` false positives vs `6` false positives for single-count carry sums), discovered in `Foundation-0/math0#128`!

Working directory: `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_sweep`
Reference file to fetch FIRST into CWD (then delete before `audit-check`): fetch `studies/bala-inert-harmonic-and-q21/verify_bala_inert_harmonic_q21.py` from branch `feat/bala-inert-harmonic-q21-lean` of `https://github.com/Foundation-0/math0.git` (e.g., via `curl -sL https://raw.githubusercontent.com/Foundation-0/math0/feat/bala-inert-harmonic-q21-lean/studies/bala-inert-harmonic-and-q21/verify_bala_inert_harmonic_q21.py -o ref_verify_math0_128.py` — it defines the exact multiplicity-weighted carry-harmonic sum $W_s$ and the raw $\Delta_r$ / $Q_a \Delta_r$ operators!). Also check `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe/verify_inert_q21_probe.py` if helpful.

Concrete Frontier Questions to Resolve (ZERO floats — exact `int` / `fractions.Fraction` ONLY!):
1. **Exact Closed-Form Structure of $W_s$ (and WHY Single-Count Had 6 False Positives!):**
   - Extract the exact rational sequence $W_s \in \mathbb{Q}$ (as reduced fractions $N_s / D_s$) for ALL $s \in \{3, 4, 5, \dots, 20\}$ (and check if $W_s$ depends on $p$ via the carry multiplicity $\lfloor k/s \rfloor$ / $p$-adic carry structure or is a pure rational sequence indexed by $(s, p)$!).
   - Derive the exact algebraic/combinatorial identity explaining why the multiplicity-weighted sum $W_s(p)$ predicts ALL depth-1 raw $\Delta_1$ lifts ($v_p(\Delta_1) \ge 2$ uniformly across $m \in \mathbb{Z}$) with ZERO false positives, whereas the unweighted single-count sum fails on 6 pairs!
2. **Extended Prime-Lift Atlas ($s \in \{3..16\}$, primes $5 \le p \le 97$):**
   - Compute exact reduced numerators/denominators of the weighted carry-harmonic invariant across $(s, p)$ in the sweep.
   - Verify EVERY predicted prime-lift pair $(s, p)$ directly against the exact integer $\Delta_1(s, p, m, n)$ across multiple $(m, n)$ pairs (`m in {-2,-1,0,1,2}`, `n in {1,2}`) — check `precision` (`0` false positives?) and `recall` (`0` false negatives — are there ANY universal-in-$m$ depth-1 lifts NOT predicted by $W_s(p)$?!).
3. **Wieferich-Type Double-Lift Hunt ($p^2 \mid \operatorname{num}(W_s(p))$ -> $v_p(\Delta_1) \ge 3$?!) & Higher-Depth Propagation ($r = 1, 2, 3, 4$):**
   - Check across ALL $(s, p)$ in the sweep (and up to $s \le 24$ for the fast rational formula!) whether ANY pair satisfies $v_p(W_s(p)) \ge 2$! If found, test whether it actually triggers a **double lift** $v_p(\Delta_1) \ge 3$ across $m$!
   - For the newly discovered lifts `(5, 23)`, `(6, 13)`, `(9, 11)`, `(10, 11)` (and any new $s \le 12$ hits), compute exact valuations of $\Delta_r$ at $r = 1, 2, 3$ (and $r = 4$ where fast) to determine whether the $+1$ lift propagates to odd depths $r = 1, 3, \dots$ ONLY at inert/supersingular primes OR across ordinary/higher-genus steps too!
4. **Standalone Certified Verifier & Audit:**
   - Remove `./ref_verify_math0_128.py` BEFORE running `audit-check` (or keep only your clean new files; check `aletheia audit-check` passes with `0` errors!).
   - Write `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_sweep/verify_weighted_harmonic_lifts.py` (ZERO bare `assert`s, ZERO floats, deterministic sorted-key JSON cert `TRACK1A_WEIGHTED_HARMONIC_CERT.json` with SHA-256).
   - Verify `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical & `FAILURES=0`.
   - Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_sweep"` -> MUST `PASS`.
5. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_receipt.txt`:
   - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
   - `CLOSED_FORM_LAW=...` (exact formula for $W_s(p)$ and why `0` false positives / `0` false negatives!),
   - `ATLAS_HITS=...` (count + notable pairs $(s, p)$ across $s \le 16$, $p \le 97$),
   - `WIEFERICH_DOUBLE_LIFT=...` (any $v_p(W_s) \ge 2$ hit or exact negative bound!),
   - `HIGHER_DEPTH_PROPAGATION=...` (odd-depth / $r \ge 2$ behavior at `(5,23), (6,13), (9,11), (10,11)`),
   - `LEAN_TARGET=...` (universal exact Pure-`Init` Lean `v4.36.0` theorem ready to formalize!),
   - `VERDICT=N0|N1|N2_CANDIDATE`.
