# Clean-Room ML/Quantization/SSM/RL Convergence Study (`ASTRA-85`, `LPI-446`) — Block-Scaled Quantization Zero-KL Stability (`NeMo-RL #5955` × `TransformerEngine #4213` RHT) & Rank-1 Delta-Rule / Orthogonal Re-Rotation Transport (`GatedDeltaNet-2` × `kvpress`)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/astra85_nvidia_quant_rl_ssm`
Execution mode: **Primary exact-arithmetic + deterministic CPU verification** (`PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`) + **ONE bounded GPU validation pass** wrapped strictly in `scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300` (RTX 3080 Laptop GPU 8 GiB `SM_86` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, peak `< 4 GiB`, post-run VRAM `< 50 MiB`!).
Clean-room rule: 100% original clean-room implementation. NEVER copy proprietary code; cite public NVIDIA GitHub issues/PRs accurately.

## Primary Local Context
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/LPI446_NVIDIA_PORTAL_MAP.md` (Section 2 & Section 3 Strikes 1, 2, 8, 9) for exact raw-`T^0` context on:
- `NVIDIA-NeMo/RL` issue `#5955` (MXFP8 zero-KL nightly failure: generation vs. training log-probs diverge) & PR `#5963` (`REINFORCE-K`: unclipped importance sampling + reverse-KL penalty)
- `NVIDIA/TransformerEngine` PR `#4213` (fused Random Hadamard Transform `RHT` for NVFP4 cast) & issue `#4207` (amax int32 indexing overflow at scale)
- `NVlabs/GatedDeltaNet-2` rank-1 state update $S_t = (I - k_t (b_t \odot k_t)^\top) D_t S_{t-1} + k_t (w_t \odot v_t)^\top$ & `NVlabs/kda` issue `#6` (SPD-inverse stability)
- `NVIDIA/kvpress` (`key_rerotation_press`) & `NVlabs/RocketKV` issue `#4` (final-prompt-token drop)

## Scientific Mission — Bare-Operator Synthesis with Exact Theory + Live GPU Falsification
Unify these four live NVIDIA production bottlenecks under ONE exact mathematical operator framework (**Block-Scaled Quantization Perturbation & Orthogonal Pre-Rotation / Rank-1 State Transport**) and test EVERY claim with BOTH exact `int`/`Fraction` theorems AND real GPU measurements (honest falsification if any hypothesis fails!):

### Pillar 1 — Exact Block-Scaled Quantization Log-Prob & Zero-KL Perturbation Theory (`NeMo-RL #5955` × `TransformerEngine #4213` RHT)
1. **Exact Perturbation Theorems (`int`/`Fraction` exact oracle):**
   - Formalize block-scaled MXFP8 (E4M3, block size 32) and NVFP4 (E2M1, block size 16) quantization error on inner products $z_i = \langle w_i, x \rangle$ with and without orthogonal Block-$H_4$ / Block-$H_{16}$ Hadamard pre-rotation ($x \mapsto Hx$, $w_i \mapsto H w_i$).
   - Prove sharp, exact-$\mathbb{Q}$ worst-case AND outlier-spiked bounds on:
     - Logit error $\|\Delta z\|_\infty$ and log-probability error $|\Delta \log p(y|x)|$
     - Forward & reverse KL divergence $D_{\mathrm{KL}}(p_{\mathrm{gen}} \| p_{\mathrm{train}})$ and importance-sampling ratio $\rho = p_{\mathrm{train}} / p_{\mathrm{gen}}$ variance (directly modeling `NeMo-RL #5955` zero-KL breakdown!).
     - Prove exact conditions under which Block-$H_{16}$ / Block-$H_4$ Hadamard pre-rotation strictly shrinks the block-scale crest factor $\max_j |x_j| / \|x\|_2$ by up to $\sqrt{B}$ (exact $4\times$ for $B=16$, $2\times$ for $B=4$) AND identify the exact adversarial counterexample class (Hadamard-aligned vectors!) where fixed $H$ *amplifies* crest factor unless randomized (`RHT`, signed diagonal $H D_\sigma$)!
     - Verify the exact `int32` amax-stride overflow threshold pattern (`TransformerEngine #4207`: exact smallest row/element count where signed 32-bit offset overflows $2^{31}-1$!).
2. **Bounded Live GPU Validation (`SM_86` 8 GiB, `host_resource_guard.py`, 1 pass, multi-seed + matched null!):**
   - Measure actual generation-vs-training log-prob divergence (`mean/max |Delta log p|`, `KL(p_gen || p_train)`, importance-ratio variance, and `REINFORCE-K` reverse-KL stability) across realistic heavy-tailed / outlier-spiked hidden states vs. Gaussian nulls under simulated exact-grid MXFP8 (block-32 E4M3) & NVFP4 (block-16 E2M1):
     - Arm A: Unrotated MXFP8 / NVFP4
     - Arm B: Fixed Block-$H_4$ / Block-$H_{16}$ Hadamard rotation
     - Arm C: Randomized Hadamard Transform (`RHT`, $H D_\sigma$)
   - **Kill gate:** Test whether our theoretical perturbation bound predicts the empirical log-prob / KL divergence cleanly (upper bound never violated, tight order of magnitude on spikes!) AND whether `RHT` beats unrotated MXFP8/NVFP4 on outlier spikes while failing honestly on RHT-inverse matched nulls (report exact numbers, PASS or FAIL!).

### Pillar 2 — Rank-1 Delta-Rule State Stability (`GatedDeltaNet-2` × `NVlabs/kda #6`) & Exact Orthogonal Key Re-Rotation (`kvpress`)
1. **Exact Operator Theory (`int`/`Fraction` exact oracle):**
   - Analyze the `GatedDeltaNet-2` transition operator $A_t = (I - k_t (b_t \odot k_t)^\top) D_t$:
     - Prove exact eigenvalues / determinant / spectral-radius stability bounds as a function of $b_t$, $k_t$, and diagonal decay $D_t$ (including the exact non-symmetric case when $b_t$ is non-uniform vs. the symmetric Householder-like case when $b_t = \beta \mathbf{1}$!).
     - Prove exact WY-chunkwise algebraic equivalence vs. step-by-step recurrence AND characterize the exact condition-number / SPD-inverse boundary (`kda #6`!).
     - Test exact commutation / equivariance under orthogonal key re-rotation $Q \in O(d)$ (`kvpress key_rerotation_press`): prove exact attention-logit invariance $\langle Q q, Q k \rangle = \langle q, k \rangle$, AND prove the **exact obstruction** for `GatedDeltaNet-2` — namely that non-uniform elementwise gating $(b_t \odot k_t)$ and non-scalar diagonal $D_t$ BREAK $O(d)$ equivariance unless $Q$ is a signed permutation (monomial matrix), whereas scalar-gated isotropic Delta-rule is fully $O(d)$-equivariant!
     - Verify exact worst-case attention distortion when dropping the final prompt token (`RocketKV #4` minimal exact counterexample!).
2. **Bounded Live GPU Validation (in the SAME single `host_resource_guard.py` GPU pass!):**
   - Compare step-by-step vs. WY-chunkwise `GatedDeltaNet-2` parity (`fp32` & `bf16`), measure orthogonal re-rotation exactness for standard attention (`kvpress` parity `< 1e-5`) vs. broken equivariance for non-uniform gated Delta-rule (confirming our exact obstruction empirically!), and benchmark quantized-state drift across long sequences (`L = 1024..8192`, `d = 64..128`).

## Mandatory R4 Clean-Room Verification Bundle
Inside `astra85_nvidia_quant_rl_ssm/`:
1. `MANUSCRIPT.md` — clean-room technical paper (ZERO internal IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em/en dashes, accurate `SM_86` 8 GiB GPU attribution, honest Law-4 novelty tags `N0`/`N1_prov`/`N2_prov` and honest falsification ledger).
2. `STUDY_REPORT.md` — concise summary, exact theorem & GPU benchmark tables, reproduction steps (same clean-room rules!).
3. `nvidia_convergence_certificates.json` — exact rational/integer theoretical witnesses + sealed GPU benchmark telemetry (with exact seeds, hardware `SM_86`, NVML / wall-clock timing, post-run VRAM `< 50 MiB`).
4. `verify_nvidia_convergence.py` — pure-CPU deterministic verifier (strictly zero-float `int`/`Fraction` for ALL mathematical theorems, exact rational witnesses, counterexamples, and text/number consistency checks against `MANUSCRIPT.md` & `STUDY_REPORT.md`; validates sealed GPU JSON schema/invariants/bounds strictly!).
5. `gpu_validate_nvidia_convergence.py` — standalone clean-room PyTorch GPU script (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, wrapped via `host_resource_guard.py`) that generates the empirical GPU results JSON cleanly (verifies `memory_allocated()==0` and post-run VRAM `< 50 MiB`).
6. `mutate_nvidia_convergence.py` — `>= 70` targeted adversarial mutants (`100%` killed, `0` survivors, `0` misattributions, `--jobs 2` support).
7. `run_r4.py` — deterministic CPU R4 runner (`--write --jobs 2` & `--check --jobs 2`) checking 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), 100% mutation kills, AST hygiene (0 bare `assert`s, 0 floats in exact theorem module), usage tests, clean-room scan, `R4_RECEIPT.json`, `SHA256SUMS.txt`, and `PYCACHE=0`.

## Final Verification Before Receipt
1. Run GPU validation ONCE via `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B gpu_validate_nvidia_convergence.py` and confirm GPU idle (`< 50 MiB`) afterward.
2. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2` and `--check --jobs 2`.
3. Run `sha256sum -c SHA256SUMS.txt` (`100% OK`) and confirm `PYCACHE=0`.
4. Delete any `/tmp` scratch files.
5. Write `ASTRA85_RECEIPT.md` AFTER final `--write` with verbatim `SHA256SUMS.txt`, exact `run_r4.py --check --jobs 2` line, GPU custody SHA, itemized theorems + empirical outcomes + honest refutations.
