# Wave 3M · `Verge-Phys v2` — Adversarial Hardening + Relativistic $O^+(1,d)$ Certified C11 Physics Compiler

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3m-verge-phys-v2` (fresh local git repo; NO remotes, NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs). Keep peak RSS < 250 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Context (Cross-Family Adversarial Findings Against `Verge-Phys v1`)
Inspect READ-ONLY:
- `[REDACTED_SECRET:unix_home_path]/Projects/astra-m3-physcompiler` (`8d015c8e4a`, `Verge-Phys v1`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CARBON_CROSS_ADVERSARY_DEC11.md` and `[REDACTED_SECRET:unix_home_path]/Projects/carbon-braid-work/` (read-only!)

An independent adversarial audit of `Verge-Phys v1` uncovered **3 concrete defects/cliffs** AND proved a relativistic Lean braid (`RelativisticVerge.lean` for $O^+(1,d)$):
1. **Defect 1 — `[Div R]` Integer-Floor Bug in Certificate Codegen:** In `alternate/GeneratedCert.lean`, rational coefficients used `[Div R]` which evaluates `(3/2 : Int) = 1` instead of cleared integer denominators!
2. **Defect 2 — 2-Iteration Newton Sheet-Jump at Large Step `h = 2`:** On the Euler top / quartic orbit, the unguarded 2-iteration Newton step jumped across invariant-manifold branches `(-2, 1, 1) -> (+2, 1, 1)` with **`L2 = 4.11` state corruption while showing `0` energy drift**!
3. **Defect 3 — Discovery Cliffs Under Noise / Stealth Perturbations:** Noise `σ > 1e-4` produced `12.5%` false snaps at `σ = 1e-2`, anisotropy gap `ΔA_21 < 1/12` broke recovery, and stealth damping `≤ 1e-6` / sextic `≤ 2e-4` slipped past discovery!

## Scientific & Engineering Mission (`Verge-Phys v2`)
Build a completely hardened, zero-Lean-lock (pure exact-$\mathbb{Q}$ Python + standalone GCC C11 `-O3 -Wall -Wextra -Werror` + ASan/UBSan clean) **`Verge-Phys v2`** compiler & runtime that **eliminates all 3 adversarial defects AND compiles $O^+(1,d)$ relativistic invariant-preserving C11 controllers**:

### Part 1 — Cure All 3 Adversarial Defects with Exact Proofs & Reproduction Tests
1. **Cleared-Denominator Exact Certificate Emission (Kills Defect 1):**
   - Eliminate EVERY `Div` / floor-division operator in generated Lean & C11 certificate emitters — emit strictly **cleared-integer (`Int` / `__int128`) polynomial identities** with explicit `denom > 0` guards, verified by exact `fractions.Fraction` + C11 `__int128` replay (`0` truncation error!).
2. **Branch-Locked Monotone-Chord / Implicit-Midpoint Symplectic Projector (Kills Defect 2):**
   - Replace the unguarded 2-iter Newton step with a **certified branch-locked Newton/implicit-midpoint step with explicit step-contraction + sheet-orientation + Lipschitz-ball certificate** ($\|x_{k+1} - x_k\| \le r_{\mathrm{sheet}}(h)$ AND exact sign/winding continuity check AND adaptive sub-stepping / fail-closed `FAULT_BRANCH_JUMP` rejection!).
   - Directly replay the adversarial witness `(-2, 1, 1)` at `h = 2` (and `h ∈ {0.1, 0.5, 1.0, 2.0, 4.0}`): prove **0 branch jumps** (either exact safe substep staying on the true branch with `L2 < 1e-12` OR deterministic fail-closed `FAULT_BRANCH_JUMP` rejection — NEVER silent sheet jump!).
3. **Noise-Robust & Stealth-Perturbation Certified Discovery Gate (Kills Defect 3):**
   - Replace naive snap thresholds with **statistically calibrated & exact-residual-bounded discovery with explicit `ABSTAIN_LOW_SNR` / `FAULT_NONCONSERVATIVE` gates**:
     - Test across noise sweep $\sigma \in \{0, 10^{-6}, 10^{-4}, 10^{-3}, 10^{-2}\}$ (prove **`0%` false snaps at $\sigma = 10^{-2}$** via clean abstention!),
     - Test anisotropy sweep $\Delta A_{21} \in \{1/4, 1/8, 1/12, 1/24\}$ (exact condition-number-triggered abstention instead of silent mis-identification!),
     - Test stealth damping ($10^{-7}..10^{-3}$) & sextic perturbations ($10^{-5}..10^{-2}$) with secular multi-window energy-drift integration (quantify exact minimum detectable damping/sextic floor honestly under Law 4!).

### Part 2 — $O^+(1,d)$ Relativistic Charged-Particle & Minkowski-Casimir C11 Compiler
- Implement autonomous discovery + cleared-integer certificate emission + C11 `-O3` runtime for **relativistic Lorentz-force / constant-EM-field motion in $O^+(1,3)$** (4-velocity $u^\mu$ with Minkowski metric $\eta = \operatorname{diag}(-1, +1, +1, +1)$):
  - Exact preservation of **mass-shell invariant** $u^\top \eta u = -c^2$, **future-cone orthochronous sign** $u^0 > 0$, AND **EM field Casimirs / canonical momenta** over **`100,000` steps** (compare exact Cayley/exponential Lorentz integrator vs RK4: measure exact drift & ns/step!),
  - Explicit **fail-closed rejection of spacelike/past-cone/null-cone adversarial inputs** (enforcing the exact 3 signature obstructions proven in `RelativisticVerge.lean`!).

## Verification Rigor (Mandatory)
- Zero bare `assert`s in Python (`if not ...: raise ...`).
- `3x` isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout!
- GCC C11 `-O3 -Wall -Wextra -Werror` AND ASan+UBSan clean!
- R5 mutation testing: `>= 30` mutants (re-introducing floor division, bypassing branch-lock check, flipping Minkowski signature $\eta_{00}$, dropping future-cone $u^0 > 0$ guard, dropping stealth-damping secular check) — `100%` killed!
- Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3m-verge-phys-v2`, verify `sha256sum -c SHA256SUMS`, and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3M_VERGE_PHYS_V2_DEC11.md`.
