# BRIEF: Wave-2 Frontier Strike B — Symbolic AeST Inertia Trichotomy & Post-Caustic Closure (`Foundation-0/gravity`) + All-Order 2-adic Sabra Helicity Law (`Foundation-0/fractals`)

You are executing a **Frontier Mathematical-Physics Proof Strike** under **The Aletheia Method** (Laws 1-5, `SOP-11b`, `SOP-22`, `SOP-24` `apros`, `SOP-27`, `LPI-103`).

## Ground-Truth Inputs to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/savant_cross/MATH_TO_PHYSICS_STRIKE_MATRIX.md` (especially `G-1`, `G-3`, `G-4`, `F-2`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/savant_cross/probes/probe_gravity.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/recon/OPEN_WALLS_CATALOG.json` (filter for `repo == "gravity"` and `F-2` / Sabra entries in `fractals`, especially `WALL-GRAV-05`, `WALL-GRAV-07`)
4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY for ALL external writing — GitHub READMEs, PR bodies, ANALYSIS.md!)

## Exclusive Local Output Scope
- Working archive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave2_gravity_sabra/`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_gravity_sabra_receipt.txt` (<=25 lines)
- Temp git clones ONLY in: `$HOME/.cache/aletheia-work/wave2-gravity-sabra/` — **MUST delete cleanly via `python3 -I -B` `shutil.rmtree` before exit!**

## Target 1: `Foundation-0/gravity` — `G-1` Symbolic AeST Inertia Trichotomy + `R_opt` Sharpness + `WALL-GRAV-05`/`WALL-GRAV-07` Exact Analysis
1. Inspect `Foundation-0/gravity` (`main` + open PRs via `gh pr list -R Foundation-0/gravity --state open`) to verify exact existing files, AeST Hamiltonian/Hessian conventions, and ensure a 100% disjoint branch (`feat/aest-inertia-trichotomy-postcaustic`) and directory (`studies/aest-inertia-trichotomy/`).
2. **Prove & Certify Exact Symbolic Theorems:**
   - **Theorem G-1 (Complete Symbolic AeST Inertia Trichotomy on `r > 0, 0 < B < 2, lambda >= -1/2`):**
     - Symbolically factor the 3x3 AeST Hessian/kinetic-potential matrix `H(chi, p, P)` via the exact Schur complement `S_P = Delta_3 / Delta_2` (using exact polynomial arithmetic / SymPy exact rationals — ZERO floats!).
     - Prove the complete exact inertia classification `(n_+, n_-, n_0) in {(2,1,0), (2,0,1), (3,0,0), ...}` across the entire open physical cone `r > 0, 0 < B < 2, lambda >= -1/2`, deriving the exact algebraic caustic hypersurface `S_P(r, B, lambda) = 0` (where `det(H) = 0` triggers a signature flip!) and verifying the `(B, lambda) = (1, 1), r = 8` witness and `(p, P)` subblock `det = -13/16` (`c_s^2 = 21/16`).
     - Prove the exact **`R_opt` Rank-Envelope Sharpness / Slack Theorem**: quantify analytically the exact slack between the Schur-inertia caustic and the `R_opt(u, t, S, b)` spectral envelope (reproducing and generalizing the `169/305` minimum slack witness!) and certify whether `R_opt` is pointwise tight or strictly separated on the physical cone.
   - **Attack `WALL-GRAV-05` (`G-3` Scordatura Jeans Scaling) & `WALL-GRAV-07` (Post-Caustic AeST Fluid Closure):**
     - Check `G-3`: derive the exact determinant identity `det K = 16 a^4 B k^2` -> `k_J(z)/k_J(0) = (1+z)^(-1/4)` and inspect whether a covariant/exact-operator closure exists or whether an **exact algebraic obstruction** blocks single-stream fluid closure past `S_P = 0` (Law 3/4: an exact impossibility/obstruction proof via Legendre-Fenchel / Burgers-Lagrange multivaluedness is JUST as valuable as a closure — report honestly!).
3. **Standalone Exact Verifier + Negative Controls + `3x` R4 Parity + `SOP-27` + `FUTURE_BACK_UNLOCKS.md`:**
   - Write `studies/aest-inertia-trichotomy/{README.md, ANALYSIS.md, FUTURE_BACK_UNLOCKS.md, verify.py, CERT.json, SHA256SUMS}`.
   - `verify.py` uses ONLY exact `int`, `fractions.Fraction`, and/or exact symbolic polynomial arithmetic (ZERO floats for core proofs, ZERO bare `assert`s).
   - Include matched nulls / negative controls (e.g., forbidden `B >= 2` or `lambda < -1/2` ghost regimes, perturbed non-Hermitian / wrong-sign subblocks).
   - Verify `3x` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, `0` `__pycache__`).
   - Push branch `feat/aest-inertia-trichotomy-postcaustic` and open PR on `Foundation-0/gravity` in clean `apros` prose (`Ahraz Arifuddin <shahid@askaconsult.com>`, `0` internal IDs, `0` host paths, `0` vendor names, `0` `Co-Authored-By`, honest `N0`/`N1` tagging citing Skordis-Zlosnik AeST prior art).

## Target 2: `Foundation-0/fractals` (File-Disjoint PR!) — `F-2` All-Order 2-adic Legendre-Carry Valuation Law for Sabra Cumulative Helicity Flux
1. Inspect the Sabra shell-model files in `Foundation-0/fractals` (verify exact file/equation for `3 k_n Sigma_n = eps - delta (-1/2)^n`). Use a **100% file-disjoint branch** (`feat/sabra-2adic-valuation-law`) and **100% disjoint directory** (`studies/sabra-2adic-valuation/`) — do NOT touch `studies/kerr-superradiance-caustic/`!
2. **Prove the All-Order Exact 2-adic Valuation & Resonance Jump Law:**
   - Prove the exact all-order `2`-adic valuation theorem for the rational Sabra cumulative helicity flux `Sigma_n = (eps - delta (-1/2)^n) / (3 k_n)` (with dyadic wavenumbers `k_n = k_0 2^n` or general rational shell spacing `lambda = 2` / rational `lambda = p/q`), showing:
     - Exact baseline slope `v_2(Sigma_n) = -2n + c_0` (for generic rational `(eps, delta)`),
     - **Exact Valuation-Tie / Resonance Cancellation Theorem** (exact analog of a Newton-polygon vertex bend!): characterize EVERY rational ratio `eps / delta` and exact shell index `n_*` where `v_2(eps - delta (-1/2)^n)` jumps strictly above the baseline (ultrametric cancellation!), including the exact 2-adic Legendre-carry formula for finite partial sums / cumulative flux moments!
     - Include a `3x -I/-O/-W` exact-`Q` verifier (`0` bare asserts, matched null with `lambda = 3` / `p = 3` proving the prime-selection switch from `v_2` to `v_3`!), `ANALYSIS.md` with `SOP-27` Why-Peel + `LPI-95` Neighbor Excavation, `FUTURE_BACK_UNLOCKS.md`, `CERT.json`, `SHA256SUMS`.
   - Push branch `feat/sabra-2adic-valuation-law` and open PR on `Foundation-0/fractals` in clean `apros` prose (`0` internal IDs, `0` host paths, `0` vendor names, `0` `Co-Authored-By`, honest `N0`/`N1` tagging citing Lvov et al. 1998 Sabra model & Legendre's 2-adic formula).

## Hard Operational Constraints
- **ZERO** `lake build`, **ZERO** `leanchecker`, **ZERO** GPU/heavy-RAM jobs (`MemAvailable` is tight!).
- Do NOT block-poll repo-wide GitHub Actions >90s.
- **MANDATORY CLEANUP:** Delete `$HOME/.cache/aletheia-work/wave2-gravity-sabra` via Python `shutil.rmtree` before finishing (`CLEANUP_OK=YES`).
- Write compact receipt (<=25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_gravity_sabra_receipt.txt` with exact PR URLs, commit SHAs, theorem summaries, exact check counts, `R4_PARITY=PASS`, `HYGIENE_SCAN=PASS`, `CLEANUP_OK=YES`.
