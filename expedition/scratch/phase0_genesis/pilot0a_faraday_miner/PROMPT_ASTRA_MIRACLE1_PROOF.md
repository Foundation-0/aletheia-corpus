# Phase-0 -> Phase-1 Promotion (`LPI-490`): Crack the Exact Theorem Behind Miracle 1 (Signed Split-Shift Nonlinear Flow)

Read:
- `./miracle_1.py` (49-line standalone reproducer)
- `./FARADAY_PILOT0A_ANOMALIES.md` (Section 1: Territory C — Signed-flow rotation law)
- `./NEON_GUILLOTINE_PILOT0A.md` (independent cross-family guillotine confirming `GENUINE_UNNAMED_DISCOVERY`, `0` failures across 2,078,984 grid + 525 irrational + 452 adversarial inputs, uncovering codim-$\ge 1$ attracting strata, $\Theta(1/\epsilon)$ siphon pump, exact speed-`-1` even-$d$ family hitting $k=\lfloor d/2 \rfloor$, and additive $k=k_1+k_2$ multi-base soliton reassembly).

## MISSION — CRACK THE EXACT MECHANISM & PROVE (OR FIND THE SHARP BOUNDARY OF) MIRACLE 1
1. **Extract the Exact Mathematical Structure:**
   - Write down the exact operator $T: \mathbb{R}^d \to \mathbb{R}^d$ cleanly ($T(x) = R^{-1}u(x) + R^{+1}v(x)$).
   - Discover the EXACT hidden invariant / monotone quantity / signed-mass transport law / tropical or piecewise-linear decomposition / Lyapunov functional that explains why EVERY tested $x \in \mathbb{R}^d$ locks onto a shifted periodic orbit $T^{p}(y) = R^{s}(y)$!
   - Specifically explain ALL FOUR empirical phenomena uncovered by the guillotine:
     (a) Universal convergence on all of $\mathbb{R}^d$ (despite non-monotonicity and non-commutation with thresholds),
     (b) The exact $\Theta(1/\epsilon)$ siphon pump ($d=7$ irrational transient $u=1848$ at $\epsilon=0.00769$) — can transient time be arbitrarily large as $\epsilon \to 0^+$, and does it remain FINITE for EVERY $x \in \mathbb{R}^d$, OR is there a measure-zero / irrational non-locking orbit?!
     (c) The codim-$\ge 1$ attracting strata & exact speed-`-1` even-$d$ family hitting $k = \lfloor d/2 \rfloor$,
     (d) The additive $k = k_1 + k_2$ multi-base soliton reassembly law (exact discrete soliton interaction rule!).
2. **Prove It (or Find Its Exact Boundary):**
   - Produce a rigorous, complete mathematical proof of the exact global theorem (valid for ALL $d \ge 2$ and ALL $x \in \mathbb{R}^d$, OR the exact sharp theorem characterizing which $x \in \mathbb{R}^d$ lock and which—if any—do not, plus the exact period/shift spectrum $(p, s)$ as a function of $d$!).
   - Test your theorem adversarially with an exact `fractions.Fraction` / compiled C verifier (`verify_miracle1_theorem.py`, `<15s` CPU) including extreme irrational / Diophantine / near-zero-$\epsilon$ / high-$d$ ($d \le 128$) edge cases!
3. **Honest Prior-Art & Continuous-Limit Positioning:**
   - Check honestly whether $T$ is a discrete analogue or new relative of known systems (tropical KdV / Takahashi–Satsuma box-ball / ultradiscrete Toda / piecewise-linear maps / discrete Burgers / signed chip-firing / Loewy-type maps) — state clearly what is genuinely novel vs connected!
   - Check what happens in the continuum / scaling limit ($d \to \infty$) and whether this defines a new integrable or quasi-integrable discrete transport operator!
4. Write a crisp, self-contained breakthrough manuscript to `./MIRACLE1_ANALYTIC_BREAKTHROUGH.md` (`<=240` lines) with:
   - Top-line Verdict (`PROVED_UNIVERSAL_THEOREM`, `PROVED_SHARP_BOUNDARY_WITH_COUNTEREXAMPLE`, or `REDUCED_TO_KNOWN_SYSTEM`),
   - Complete proof & exact closed-form formulas for invariants, period/shift spectrum, siphon pump scaling, and soliton addition,
   - Exact oracle verification receipts (`verify_miracle1_theorem.py`).
