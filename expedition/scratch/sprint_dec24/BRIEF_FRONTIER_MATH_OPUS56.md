# Frontier Pure Mathematics & Lean 4 Proof Study (Opus 5.6, `--scope pure-lean`)

**Domain Scope:** 100% PURE MATHEMATICS & FORMAL VERIFICATION (`--scope pure-lean`).
**Strict Rules:** CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU runs, ZERO `lake build` (author clean Lean 4 proofs for post-GPU `lake build` + `leanchecker --fresh`), ZERO `git push`.

## Objective — Discover & Prove a Genuine Mathematical Theorem!
Do not produce a textbook exercise or incremental repackaging. Seek a **genuinely deep, sharp, unconditional mathematical theorem** (new exact closed-form characterization, sharp universal bound, or resolution of an open mathematical question) backed by exact zero-shared-code `int`/`fractions.Fraction` verification scripts AND a complete `0-sorry` Lean 4 formalization ready for `Foundation-0/math0`.

## High-Signal Local Mathematical Sources (Inspect Primary Files First)
1. **Arbitrary-Dimension Woodbury-Schur × Quotient-LP Master Duality & Spherical / Discrete-Geometry Extremal Bounds:**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for `SchurEig` / `Woodbury-Schur` / `quotient-lp` / `incentre` / `point-charges` / `spherical` / `discrete_geometry` results (e.g., recent pure-math artifacts in `scratch/sprint_dec24/` and `cartography/crystals/coordinator_crystal.md`).
   - Specifically investigate: **Why do Quotient-LP sharp bounds and the arbitrary-dimension Woodbury-Schur determinant product rule recur identically across spherical packing, discrete geometry, Gram-matrix determinant extrema, and equilibrium problems?** Derive a **new general master theorem** unifying exact arbitrary-dimension Woodbury-Schur determinant factorization with Delsarte/Quotient-LP dual certificates, and extract a **new concrete sharp bound or exact extremal rigidity theorem** in dimension `d >= 3` (e.g., sharp spherical code, equidistant equilibrium, kissing number, or Gram determinant inequality).
2. **Complete Unconditional Theory of the `EIM-1` Dynamical & Number-Theoretic Structures (`γ_3`, `g_n`, `C^⊥`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` and `eim1_visual_timing/other_artifacts_deep/`.
   - Examine the exact identities observed on finite ranges:
     - $g_n(m) = \gcd(U_n(m), U_{n-1}(m) - 1)$ with exact 4-branch closed form in terms of Lucas sequences $U_r, V_r$.
     - $\gamma_3 \in (96159173517946807642/10^{20}, 96159173517946807643/10^{20}) < 26/27$ (first failing denominator `27`, 8-digit 4-letter preperiod).
     - Joint rate-capacity duality $R_B = \log_2 \rho(I + 2A + \dots + BA^{B-1})$ versus magnitude cost $2 \log_2 \varphi$.
   - Prove the **complete, unconditional general theorem for all `(m, n)` / all `k`** (not just finite checks), including an exact algebraic or Diophantine characterization of the threshold constant $\gamma_k$, irrationality / continued-fraction or Sturmian structure, and an unconditional proof of the 4-branch $g_n(m)$ classification for all $m \in \mathbb{Z}, n \ge 1$ in `0-sorry` Lean 4.
3. **Inspect `scratch/portals/solved_conjectured_1337/` & `Foundation-0/math0`** for any **genuinely open Erdős or discrete-geometry conjecture** amenable to exact Quotient-LP, Lucas-sequence, or Schur-complement methods where a formal `0-sorry` Lean 4 proof or counterexample establishes a new result.

## Deliverables under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_math_blitz/opus56/`
1. Spend the first ~15% of budget surveying the exact primary files above and selecting the **single deepest, most rigorous pure-math target** (or a tightly unified 2-theorem pair sharing one exact mechanism). Explicitly verify prior art and novelty status (`N0/N1/N2`) so classical textbook results are separated cleanly from genuinely new sharp extensions, classifications, or certificates.
2. Prove the theorem completely from first principles in **`FRONTIER_THEOREM_OPUS56.md`** (including an explicit layer-by-layer structural analysis explaining why the theorem holds at bedrock and where the exact sharpness or obstruction boundary lies).
3. Write an independent **zero-shared-code pure-`int`/`fractions.Fraction` verification script (`verify_theorem_oracle.py`)** checking every algebraic identity, boundary case, and extremal witness across large non-trivial parameter sweeps in all three Python modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert` statements).
4. Write a clean, idiomatic, **`0-sorry` Lean 4 formalization (`FrontierTheoremOpus56.lean`)** matching the Mathlib version in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/` (inspect `lean-toolchain` and `lakefile.toml` / `lakefile.lean` on disk so imports and Mathlib API names match the installed Lean 4 toolchain — do NOT run `lake build` yet).
5. Write `SHA256SUMS` and a concise `<=25L` receipt `OPUS56_MATH_RECEIPT.md`.
