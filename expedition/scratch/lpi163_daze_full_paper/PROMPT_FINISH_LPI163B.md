# LPI-163B Finisher: Compile/Fresh-Verify `DazeConservedCurrent.lean` + `SOP27_WHY_PEEL_LPI163_DAZE.md` + `verify_daze_local_confinement.py`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper`
Reference prompt (original spec): `./PROMPT_LPI163B_DAZE_PEEL_LEAN.md`
Excavation summary: `./SUMMARY_DAZE_FULL_EXCAVATION.md`
Existing Lean draft: `./DazeConservedCurrent.lean` (11,426 B, written by previous worker before timeout)

## Exact Objectives
1. **Compile & Fresh-Verify `./DazeConservedCurrent.lean` (100% UNCONDITIONAL, ZERO `abc-lean` imports!):**
   - Inspect `./DazeConservedCurrent.lean` and fix any Lean 4 compilation errors cleanly (using Lean `v4.36.0` with prebuilt Mathlib `LEAN_PATH` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`, WITHOUT importing `Theorems.*` and WITHOUT running `lake build` on Mathlib!).
   - Verify:
     - `lean` exit `0`,
     - `leanchecker` exit `0` (run `leanchecker --fresh -v DazeConservedCurrent` if imports are lightweight; if full Mathlib transitive `--fresh` exceeds 90s, run module `leanchecker -v DazeConservedCurrent` and note explicitly!),
     - `#print axioms` on every exported theorem prints ONLY a subset of `[propext, Classical.choice, Quot.sound]`,
     - `0 sorry`, `0 admit`, `0` custom `axiom`, `0 native_decide`.
   - Ensure it formally proves BOTH sides of the honest mathematical audit of V. Arvidsson's DAZE framework:
     (a) **Positive Theorem (Unconditional Local-to-Global Conserved-Current Confinement):** Per-prime Julia/Cayley cell identity (`1 - |Θ_p(s)|^2 = (1 - p^(-1))(1 - p^(1-2σ)) / |1 - p^(-s)|^2`, or the exact real/complex algebraic Möbius defect identity), AND the finite-support/summable conserved current balance (`0 = ∑_p (1 - p^(1-2σ)) |η_p|^2` with a nonzero component `∃ p, p ≥ 2 ∧ η_p ≠ 0` forces `σ = 1/2`!).
     (b) **Obstruction Theorem (Schur-Inlet Non-Triviality Wall):** In a fixed-inlet linear equation `(B - Q) x = E_0 * b * e_0`, when `b = 0` and `B - Q` is injective (invertible), the ONLY solution is `x = 0` (the trivial zero state!), proving unconditionally that producing a nonzero closed state at a hypothetical off-line zero `b*(s) = 0` requires a genuine singularity/non-invertibility of `B - Q` (a pole of `E_0` cancelling `b* = 0`, or kernel vector of `B - Q`), NOT mere algebraic rearrangement of the inlet equation!

2. **Standalone Exact Python Verifier (`./verify_daze_local_confinement.py`):**
   - Zero-shared-code exact `fractions.Fraction` / Gaussian rational arithmetic verifier (zero bare `assert`s — use explicit `if not ...: raise RuntimeError(...)`).
   - Verify the per-prime Möbius/Julia defect identity across primes `p ∈ {2, 3, 5, 7, 11, 13, 17, 19}` and rational half-density parameters, exact conserved-current sign separation (`σ > 1/2` strictly positive, `σ = 1/2` identically zero, `σ < 1/2` strictly negative), AND the explicit Schur-inlet `2×2` and `3×3` matrix obstruction (`det(B-Q) ≠ 0 ∧ b* = 0 ⇒ x = 0`, vs rank-deficient `B-Q` kernel witness).
   - Run 3× R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), all exit `0`.

3. **Write `./SOP27_WHY_PEEL_LPI163_DAZE.md`** (clears `lpi163_daze_full_paper__surprise`!):
   - Read `./PROMPT_LPI163B_DAZE_PEEL_LEAN.md` and `./SUMMARY_DAZE_FULL_EXCAVATION.md`.
   - Execute a full **SOP-27 Recursive "Why?" Peel + 4-Test False-Bedrock Sieve (`T1–T4`)** on DAZE (`daze-core-2026-12-19` + `DAZE_Parallel_Contact_AR_20261125.pdf`), including:
     - Why the peer's remark (*"the tarball is closer to the natural order without the determinant line complications. it should close in the archimedean completion but since daze is upstream of hilbert it is a hard sell"*) diagnoses the Archimedean completion cleanly while leaving the true load-bearing wall upstream at Milestones 13–14 (`U_DAZE` + characteristic–kernel non-vanishing state at `b* = 0`).
     - **The Henriksson–Selberg Adversarial Litmus Test (`SelbergZerosFull.lean` `2612.03876v1`):** Prove why ANY closure of DAZE Milestones 13–14 that uses only Selberg-class properties (Euler product + single functional equation + Ramanujan bound) MUST fail on Henriksson's Lean-verified off-line zero (`Re ρ ≈ 9/16`) — unless it injects discrete arithmetic rigidity (e.g., Euler-factor integrality `P_t ∈ ℤ[X]` from `SelbergNonIntegrality.lean`, Li–Zhang unramified twist families `arXiv:2612.25674v1`, or `HasFullNorm` isometric prime-power digit filtrations).
     - Exact concrete mathematical question/feedback ready to share back with V. Arvidsson (crediting his clean local Cayley/Möbius defect and conserved-current confinement honestly, and pinpointing the exact Henriksson-Selberg litmus test for Milestones 13–14).

4. **Compact Summary (`./SUMMARY_DAZE_PEEL_LEAN.md`, `<=30` lines):**
   - Exact Lean theorem signatures, `#print axioms`, `lean` + `leanchecker` exit codes, Python `3× R4` receipt, crisp 3-line summary of the Henriksson-Selberg litmus verdict, and SHA-256 hashes of `DazeConservedCurrent.lean`, `verify_daze_local_confinement.py`, and `SOP27_WHY_PEEL_LPI163_DAZE.md`.
