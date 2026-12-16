Investigate TWO sharp `SOP-25` / `SOP-27` exact-$\mathbb{Z}/\mathbb{Q}$ algebraic mysteries in Track 1A ($p$-adic Bala supercongruences, carry-harmonic polynomials $P_{s,p}(m)$, and $Q_{21}$ two-step cancellation)!

CWD: `$HOME/Projects/expedition/scratch/track1a_symmetry_q21_mystery`
Certified primary inputs (read ONLY what you need; ZERO floats, ZERO bare `assert`s):
1. `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_receipt.txt` and its verifier script in `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic/`.
2. `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe_receipt.txt` and its verifier script in `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe/`.

Mystery 1 — **Exact Closed-Form & Odd/Even Pairing Symmetry of $P_{s,p}(m) \in \mathbb{F}_p[m]$:**
- In our `13,863`-check cert, BOTH `(s = 9, p = 11)` AND `(s = 10, p = 11)` have the EXACT SAME nonzero root set `{1, 7} ⊂ F_11^×`!
- Test across ALL `(2k-1, 2k)` pairs for $s \in [3..16]$, primes $p \in [5..67]$:
  1. Does $P_{2k-1, p}(m)$ ALWAYS satisfy an exact proportionality / reflection / duality relation with $P_{2k, p}(m)$ over $\mathbb{F}_p[m]$ (e.g., $P_{2k,p}(m) \equiv c \cdot P_{2k-1,p}(m) \pmod p$ or via $s \leftrightarrow p - s$ reflection)? Find the EXACT closed-form algebraic law!
  2. Express each coefficient $c_j(s, p) \pmod p$ directly in terms of finite harmonic / power-sum / binomial / Bernoulli numbers (check whether $c_j(s, p)$ is a universal rational linear combination of generalized harmonic sums $H_{a, b}(p)$!).
  3. Extend the uniform-lift search ($P_{s,p}(m) \equiv 0 \in \mathbb{F}_p[m]$ identically) across a wider grid (e.g., $s = 3..20$, primes $p = 5..73$ where $p > s$) — does ANY second uniform lift exist beyond `(4, 7)`, or is `(4, 7)` STILL uniquely isolated? Check `p < s` boundary effects too!

Mystery 2 — **Exact Two-Step Cancellation Mechanism for $Q_{21} \ge 3r - 4$:**
- Our prior probe FALSIFIED the single-step congruence $G(H - N H^2 / 2) \equiv 0 \pmod{N^2}$ at `(s=3, p=5, r=1)` (`v_5 = 0 < 2`), yet $v_p((Q_{21})_r) \ge 3r - 4$ STILL held sharply across the entire grid!
- Decompose $(Q_{21})_r$ at `(s=3, p=5)` and `(s=4, p=7)` and `(s=5, p=5,7,11)` symbolically into its exact telescoping / two-step pieces (separating $G$, $H$, $Q_0$, and the $p$-adic carry terms) and identify the EXACT algebraic identity (mod $p^{3r-4}$ or exact $\mathbb{Q}$-identity!) that forces the cancellation even when $v_p(G(H - NH^2/2)) = 0$!

Deliverables (in CWD `$HOME/Projects/expedition/scratch/track1a_symmetry_q21_mystery`):
1. Standalone exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier `verify_track1a_symmetry_q21.py` (ZERO floats, ZERO bare `assert`s) generating deterministic `TRACK1A_SYMMETRY_Q21_CERT.json`.
2. Verify `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `0` failures, AND `$HOME/.local/bin/aletheia audit-check .` -> `PASS`.
3. Write concise `<= 16` line receipt to `$HOME/Projects/expedition/scratch/track1a_symmetry_q21_receipt.txt`:
   - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
   - `PAIRING_SYMMETRY_LAW=...` (exact formula relating `2k-1` and `2k` and/or `s <-> p-s`!),
   - `COEFF_CLOSED_FORM=...` (exact formula for $c_j(s, p)$!),
   - `EXTENDED_UNIFORM_LIFTS=...` (is `(4, 7)` still unique?),
   - `Q21_EXACT_CANCELLATION_LAW=...` (exact identity explaining why `Q_21 >= 3r-4` holds despite single-step failure!),
   - `LEAN_THEOREM_CANDIDATE=...`.
