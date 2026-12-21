# LPI-239 Stage-2 Dual-Model Ping-Pong Round 2 | Adversarial Critique, Exact Repairs & Final Stage-3 Architecture Lock (`Tidepool`)

You are **Round 2 (`vibe/mistral-5-0-flash --thinking high`)** of our dual-model frontier ping-pong design for **`LPI-239`**: our from-scratch, 100% pure C++20 + AVX-512 bare-metal spherical relaminarizing diffusion architecture (**Tidepool**) with language/modality conversion strictly outside the model.

Your mission is NOT to rubber-stamp Round 1 (`SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md`) and NOT to rewrite everything from scratch out of ego. Your mission is **surgical adversarial tomography (`Laws 2, 3, 4, 5` + `SOP-25 x SOP-27` `T1-T4` false-bedrock sieve)**: break every weak equation or hidden shortcut in Round 1, test your counterexamples with small exact Python scripts (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, zero bare `assert`s), propose exact drop-in mathematical & C++20 repairs, integrate the FOUR new dossiers that landed AFTER Round 1 started, and output a **Stage-3 build-ready locked specification**!

## Required Primary Inputs (Read ALL Five!)
1. **Round-1 Blueprint (`Tidepool`, `70,357 B`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md`
2. **Wave 2B `SOP-25 x SOP-27` Why-Peel (`60,383 B`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W21_WAVE2B_H128_AND_MASKS.md`
   - Contains exact rotation-distortion inequality for block rotation `B` vs group quantization size `g=32` AND the certified `T4` structural obstruction of irreversible discrete masking.
3. **`LPI-242` arXiv Excavation (`41,461 B`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI242_ARXIV_2612_PORTALS.md`
   - `arXiv:2612.21913v1` (Feng): **STRICT Law-4 ban** on unverified Thm 14.3 & number-theory claims (`abc`/`ERH`/`omega=9/4`), BUT evaluate verified self-contained operators (eq 12.4 correlation ceiling + App. A `4/d^2` falsifier, Prop 14.1 wall, two-error fixed-point SIMD wraparound bound `R/r >= (1-eps^2)(q-log2(1+eps))/(q+b)`, eq 19.6 tangent-gap identity).
   - `arXiv:2612.30931v1` (Perrone): arithmetic-rig Kleene-star fixed point `M* ~= delta + (M* o M)`, superharmonic lax module inequality `sum_y M(x,y) Q(y) <= Q(x)`, conjoint dichotomy (Thm 3.41) & lumpability chirality on the externalized codec boundary, and S4.2 intermediate-composition information-loss obstruction on looped scans.
4. **`LPI-241` Alpoge Shared-Root Excavation (`45,368 B`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI241_ALPOGE_DEFINITION_AND_JSP000546.md`
   - Section 3 (`Stage A -> Stage B`, `P1-P5`, `O1-O8`): specifically evaluate obstruction `O1` (non-associativity/non-cancellation of spherical variance-additive merge under negative signs -> sharpens Attack #1!) and `P2` (submodular `Suffix-KKT` guard).
5. **Staged Corpus Receipt (`3,440 B`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_DATA_STAGED.md`
   - Look closely at actual files on disk under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/`: `code_train.bin` (`8.39 MB`, `259` records), `code_val.bin` (`110,977 B`, only `7` records from `train-00250`), `vis2d_train.f32` (`4,096` continuous grayscale tiles of `16 x 8x8` patches) + `vis2d_val.f32` (`512` tiles) with balanced easy/hard tags!

## Your 8 Mandatory Tasks

### Task 1: Independent Audit of Astra's Math, Parameter Counts & Manual BPTT Adjoints
- Write a tiny verification script in `/tmp/lpi239_r2_verify.py` (delete `/tmp` scratch when done, or keep strictly outside `expedition/` except report!) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (zero bare `assert`s) that numerically checks:
  1. Exact parameter count parity (`98,688` FP32 scalars across `Tidepool`, Euclidean `AR`, and Euclidean `MDLM` — check EVERY single matrix and vector!).
  2. Exact analytical BPTT adjoint equations in Section 4 (`§4.1-4.3`), ESPECIALLY the pressure solve adjoint (`§4.3`, both occurrences of $U_c$ in $A = I_p + (\lambda/N) U_c \operatorname{diag}(w) U_c^\top$ and $A Y = U_c$) against central finite differences (`rel_err < 1e-5` in FP64)! If Astra has ANY sign error, transpose error, missing factor of `2` or `1/N`, or missing $w$-gradient term, CATCH IT AND GIVE THE EXACT CORRECTED EQUATION!
  3. Astra's `9x` activation max-to-RMS bound (`§3.5`) — verify whether the bound holds algebraically AND test whether it can still suffer rank/channel collapse (Attack #3).

### Task 2: Execute ALL FIVE Adversarial Attacks from Section 10 of Round 1 (with Concrete Counterexamples & Exact Repairs!)
For EACH of Astra's 5 attacks, build a concrete mathematical or numerical counterexample, run `SOP-27` `T1-T4` false-bedrock classification, and lock a concrete drop-in repair (if broken) or certified bound (if sound):
1. **Attack 1 ("Pressure can erase the evidence"):** Construct an explicit opposite-sign / phase-aliased context where $S = N^{-1} U_c \operatorname{diag}(w) U_c^\top$ is identical while the target byte differs! Does the local encoder + routing/braking recover it, OR should Tidepool include an explicit **first-moment / odd-parity signed transport term** (e.g., $O(Np)$ RoPE-rotated weighted mean field alongside the even-moment Thomson-Schur pressure solve, preserving exact `98,688` param parity)? Check also `LPI-241` `O1`!
2. **Attack 2 ("The controller can manufacture stillness"):** Construct an explicit failure mode where $c_i^{k+1} = q_i^k \delta_i^k$ causes premature contraction on a WRONG state! Test whether tying the halting certificate to an **external superharmonic / residual-energy Lyapunov functional** (from Perrone `arXiv:2612.30931v1` `P3` + `verge`/`hone` dual check: both step chord $\delta_i^k$ AND local-vs-global score consistency / non-degeneracy check) fixes Attack #2 without leaking test labels or breaking the finite-horizon guarantee!
3. **Attack 3 ("The activation floor can hide low rank"):** Verify whether `Tidepool` can satisfy `max/RMS <= 9` while collapsing into effective rank 1-3, and add a mandatory **effective rank (`erank` / spectral entropy) & Feng eq. 12.4 / App. A `4/d^2` non-collapse guard** to Gate `G3`!
4. **Attack 4 ("The comparison can reward leakage or a weak baseline"):** Inspect the ACTUAL staged corpus receipt (`REPORT_W21_LPI239_DATA_STAGED.md`)! Notice TWO concrete issues right now:
   - `code_val.bin` is only `110,977 B` (`7` records from `train-00250`), AND `fable-5` traces contain cumulative multi-turn prefix duplication across rows! Specify the exact Stage-3 pre-flight data hygiene patch (e.g., pulling `train-00240..00254` to reach `>= 1 MB` clean held-out val AND deduplicating trajectories by keeping only non-overlapping spans or final turns!).
   - Verify whether Astra's AR and MDLM baselines (`§6`) are genuinely strong, fair competitors (hyperparameters, LR schedule, weight decay, RoPE, SwiGLU) — NEVER let a weak baseline make Tidepool look artificially good!
5. **Attack 5 ("The memory and FLOP model can fail on silicon"):** Audit Astra's cache-residency (`66,048 B` core vs i9-11900H L1d=48KB / L2=512KB / L3=16MB), 32x32 Cholesky latency, AVX-512 frequency downclocking (Intel Rocket Lake / Tiger Lake i9-11900H has full AVX-512 with minimal/no heavy-turbo cliff on FP32 FMA vs Skylake-X, verify exact register tiling!), 8-thread OpenMP tape memory, and W4 G32 native quantization interaction with Wave 2B's exact rotation-distortion inequality (`SOP27_WHY_PEEL_W21_WAVE2B_H128_AND_MASKS.md`)!

### Task 3: External Codec Upgrade & Dual-Modality Alignment (`LPI-238` x `LPI-239` x `LPI-242`)
- Audit Astra's Reed-Solomon $\mathbb{F}_{16}$ byte codec (`§2.1`, zero learned params, exact MDS separation on $\mathbb{S}^{63}$) under Perrone's **conjoint dichotomy (`Thm 3.41`)** and **lumpability chirality** (`arXiv:2612.30931v1`). Does exact nearest-codebook decoding preserve byte identifiability under small spherical perturbations? What is the exact spherical decoding margin?
- Reconcile the 2D visual modality (`§2.2` binary sprites vs our ALREADY STAGED continuous grayscale `vis2d_train.f32` / `vis2d_val.f32` tiles of `16 x 8x8` float32 patches!). Design a clean **zero-learned-parameter continuous 2D visual codec** (e.g., `8x8` orthogonal 2D-DCT or Hadamard projection onto $\mathbb{S}^{63}$ with explicit norm channel / continuous reconstruction MSE + PSNR metric) OR cleanly specify how the exact same `N=64, S^{63}` core runs BOTH continuous `8x8` pixel-grid patches (`64` sites = one `8x8` continuous patch, or `16` patches = `64` sites at `4x4` subpatches) AND UTF-8 code bytes without changing a single weight in the core!

### Task 4: Final Build-Ready Stage-3 Contract & Verdict
Decide explicitly:
- **`LOCKED_FOR_STAGE3`** (all equations verified by finite differences, all 5 attacks resolved with exact drop-in fixes, ready to compile & train in pure C++20 immediately — no Round 3 needed!), OR
- **`NEEDS_ROUND3_ARBITRATION`** (list exact 1-3 narrow unresolved disputes for a 3-minute Astra Round-3 tie-break).

## Strict Output Rules
1. Write your complete critique, finite-difference verification receipts, exact drop-in mathematical/C++20 repairs, updated preregistered kill gates `G1-G6`, and Stage-3 build contract to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R2_MISTRAL_CRITIQUE_AND_LOCK.md`
2. Write a compact `<= 12`-line receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W21_LPI239_STAGE2_R2_MISTRAL.md`
3. **ZERO em dashes** anywhere in your files!
4. Clean up any temporary `/tmp` scripts/files before exiting.
5. Do NOT start Stage-3 C++ compilation or training yet — produce the exact locked mathematical & engineering contract cleanly!
