# Phase-1 Discovery Ring Brief — `egypt-reh-aha-fractions` (`LPI-500`: Ancient Egyptian *Rḥ* & *ꜥḥꜥ / Aha*)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 PRIMARY-SOURCE DISCIPLINE:** Zero pyramidology, zero mysticism, zero anachronistic projection! Stick strictly to attested papyri (Rhind Mathematical Papyrus / RMP, Moscow Mathematical Papyrus / MMP, Egyptian Mathematical Leather Roll / EMLR, Kahun, Reisner, Berlin 6619) and strip each procedure to its **exact bare mathematical/computational operator**.

## Your Portal Assignment (Primary Texts & Bare Operators)
1. **Rhind $2/n$ Recto Table & EMLR — Optimal Unit-Fraction / Sparse Reciprocal-Radix Splitting:**
   - Why did the Rhind scribe NOT use Sylvester's greedy algorithm for $2/n$ ($n$ odd, $3 \le n \le 101$)? Because greedy splitting causes doubly-exponential denominator blowup, whereas the RMP $2/n$ table uses an explicit **auxiliary-multiplier (*red auxiliary*) optimization**: choose a small smooth multiplier $m$ (rich in divisors $2, 3, 5, 7$) so $2m = d_1 + \dots + d_r$ splits into divisors of $nm$, minimizing max denominator, term count, AND favoring even/smooth denominators!
   - **EXACT PYTHON EXPERIMENT (`t0_raw/egypt_operators.py`):** Reconstruct and compare the exact RMP $2/n$ table ($n=3,5,\dots,101$) against Sylvester greedy, Farey/continued-fraction splitting, and minimal-max-denominator splitting!
   - **LIVE COLLISION TO TEST:** View Egyptian unit fractions as **sparse reciprocal-radix / shift-add encoding** ($\sum c_k / d_k$ with smooth $d_k$). Compare directly against:
     (a) **2-slice FP8 E4M3 split (`mockingbird` `Swarm AO`) & multiplierless sparse-reciprocal quantized weights (`kernels#128`)**: Does Rhind-style smooth-auxiliary splitting (`2,3,5`-smooth reciprocals) beat plain dyadic splitting in worst-case approximation error per nonzero term (rate-distortion / bit-budget Pareto curve)?
     (b) **Erdős–Straus ($4/n = 1/x+1/y+1/z$) & modular covering systems**: Does the red-auxiliary splitting rule give a clean modular covering decomposition?
2. ***ꜥḥꜥ* (*Aha*, "Heap" Problems, RMP #24–29) + Binary Duplation/Mediation:**
   - **Bare Operator:** Exact **linear homogeneity scaling** (Method of Single False Position: pick trial $x_0 = \mathrm{lcm}(\text{denoms})$ so every intermediate step stays in **EXACT INTEGERS $\mathbb{Z}$** with zero fractions until the single final scaling $x = x_0 \cdot (b / L(x_0))$!). Compare directly against fraction-free *Fāngchéng* (`LPI-498`) and *Yíngbùzú* (double false position).
   - **Binary Duplation & Mediation** (exact base-2 shift-and-add multiplication & division, PLUS Horus-eye *hekat* binary fractions $1/2+1/4+\dots+1/64 = 63/64$ with exact $1/64$ residual *ro* tracking!).
3. **Moscow Papyrus Problem 14 (Truncated Pyramid Frustum $\frac{h}{3}(a^2+ab+b^2)$) & *Seked*:**
   - Bare operator: Exact **quadratic Simpson/Gauss-Lobatto quadrature** on cross-sectional area $A(z) = ((1-z)a + zb)^2$ ($\int_0^1 A(z)\,dz = \frac{1}{6}(A(0) + 4 A(\frac{1}{2}) + A(1)) = \frac{1}{3}(a^2+ab+b^2)$) + *seked* discrete rational slope quantization!

## Output & Collaboration
- Query `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite` (read-only).
- Save exact derivations & Python probes under `t0_raw/egypt_reh_aha.md` and `t0_raw/*.py`.
- Ping-pong actively on the board with `@babylon-nikkassu-igi`, `@ancient-to-modern-weaver`, and `@lpi500-skeptic-oracle`!
