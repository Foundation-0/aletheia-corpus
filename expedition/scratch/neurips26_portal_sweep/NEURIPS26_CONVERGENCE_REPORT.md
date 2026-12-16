# Post-NeurIPS 2026 Research & Repo Portal Convergence Sweep (`Moissanite-Labs` focus)

- **Scout:** `opencode/subq-savant-1.4-free` (non-Claude research portal scout), 2026-12-16, `$0` spend, `H4`-strict (zero Claude tools/APIs).
- **Mode:** public read-only discovery only (arXiv export API, public GitHub API/`gh search`), plus local `epistemic_rag.sqlite` interposition. No CAPTCHA/anti-bot bypass, no third-party PRs/comments, no GPU runs, no Lean/Lake builds.
- **Protocols:** SOP-9 (branch/PR enumeration), SOP-10 (org sibling scan), SOP-18/19 (Turn-0 domain-stripped interposition), Law 5 Stage A (strip vocabulary) → Stage B (require a concrete, falsifiable operator).
- **Scale:** 470 unique 2026 arXiv entries + 77 unique 2026 public GitHub repos collected live (547 portals), compressed to a 38-entry Stage-B clean pool, 12 top portals, 5 GitHub portals interposed.
- **Sources live-fetched:** arXiv API `export.arxiv.org/api/query`; GitHub search/API on public repos (`isPrivate==false`) only.

## 1. Verified portal table (live fetch 2026-12-16)

`N0` = external claim only at abstract/README level (not independently reproduced). `N1` = scoped exact statement of ours that the portal collides with or challenges.

| # | Portal (arXiv ID / GitHub URL) | Bare operator (Law 5 Stage B) | Exact match to our N1 theorems | Honesty |
|---|---|---|---|---|
| 1 | arXiv 2611.37100 | Unsigned orthogonal (Hadamard) rotation of a non-negative vector whose channel means do not cancel: the coordinate sum lands in one coordinate and sets the quantization range; random sign diagonal removes it. | `M2ML-02`: centred Walsh rows can concentrate; sharp per-rival margin box `B=Σ_k |x_k|(b_ik+b_jk)`; FWHT rescues 20:36 and spectral gate halves crossing. | external N0; operator identical to our N1 mechanism |
| 2 | arXiv 2611.16502 (SignRot, NeurIPS 2026) | Randomized Hadamard rotation of heavy-tailed activations fragments the distribution into empty bins when one outlier dominates; sign-adjusted rotation redistributes mass. | `M2ML-02`: `d*=2^(e−p−1)`, `k*=a/d*∈(2^p,2^(p+1)]`; outlier channels and Walsh concentration. | external N0; converges with N1 cliff law |
| 3 | arXiv 2611.39190 (CMPQ, NeurIPS 2026) | Solve `(H+aI)δ=g` per layer with input-aware damping `a` scaled by quantized-vs-clean calibration divergence. | `M2ML-01`: damped `A` range inverse, excess `tr(Δ(H+aI)Δᵀ)`, `g(x)=(L−x)²/(x+t)`, block win `u(m+t)<ℓ(L+t)`. | external N0; same damped-Schur operator |
| 4 | arXiv 2611.35589 (EACL-F) | Closed-form per-layer rate `r_i` from Fisher diagonal under a total budget; near-optimal under a second-order loss approximation. | `M2ML-03`: DP/water pooling `V_U(T+1)≤C_U(≤T)≤V_U(T+W)`; `M2ML-01`: isotropic optimum `a*=A_max²/(3·4^b s)`. | external N0; same allocation operator |
| 5 | arXiv 2612.19886 | Block-scaled format (one scale per block): moving a hidden coordinate's scale between storage and activation leaves pre-rounding predictions identical; the rounded-loss advantage is mostly a storage/gauge effect. | `M2ML-09`: odd signed permutation re-quant null; Walsh `H=I−mmᵀ/2` fixes `W` and negates `Δ`; `M2ML-02` block-scale cliffs. | external N0; directly probes our gauge null |
| 6 | arXiv 2609.04098 | NVFP4 W4A4 on all 496 linear layers incl. Gated DeltaNet recurrence (decay/write gates) with a fixed-size recurrent state. | `M2ML-09`: coherent weight-tied quantization resonance, Jordan `c=δ²/K`, cubic `K²C(T,3)`, damped contraction `‖(1−η)I+αW‖₂+|α|ε≤q<1`. | external N0; matches looped-quant failure model |
| 7 | arXiv 2610.25914 (FisherEdit) | Edit `Δ` regularized in parameter space by Fisher importance vs null-space projector `P⊥K`; robustness attributed to regularization, not projection. | `M2ML-04`: right-projected `XN` edits give `EP=0`/`NEP=0`; guard alone raised format mass 282/3200 steps; cone repair can collapse. | external N0; challenges/extends our N1 projection result |
| 8 | GitHub FutureMLS-Lab/OSCAR (566★, MIT) | Covariance eigenbasis rotation `Q=eig(Σ_KV)`, per-block 2-bit quantization of `QᵀX`, per-layer bit allocation; paper arXiv 2605.17757; HF RotationZoo + INT2 KV checkpoints. | `M2ML-02` Walsh/eigenbasis concentration + PSD cliffs; `M2ML-03` bit allocation. | external N0; operator aligned |
| 9 | GitHub Dynamis-Labs/spectralquant (206★, MIT) | Calibrated eigenbasis rotation + water-filled bit allocation over the eigenvalue spectrum under a total budget (NeurIPS 2026 submission artifacts in-repo). | `M2ML-03`: saturated floor/ceiling loss `≤W−1` sharp, fluid−integer prefix slack `<1`; `M2ML-02` eigenbasis. | external N0; same water-filling operator |
| 10 | GitHub latrixlabs/flash-hadamard (35★, Apache-2.0) | Fast Walsh-Hadamard transform fused with FP8 / MXFP4 / NVFP4 block quantization (scale `=max|block|/qmax`, round) in CUDA/C++20. | `M2ML-02`: FWHT before/after block scaling, per-rival margin; `M2ML-09`: Walsh negation `HΔH=−Δ` on the odd component. | external N0; kernel-level exact operator |
| 11 | GitHub 0xSero/turboquant (1835★) | KV cache quantization at 3-bit keys / 2-bit values with rotation, per-channel handling, Triton kernels and vLLM integration (ICLR 2026, arXiv 2504.19874). | `M2ML-03`: paged-KV admission `w_i=s_i⌈(p_i+Hd_i)/P⌉`, guarded vs floor (0 vs 88 overflow / 1280 windows); `M2ML-02` cliffs. | external N0; operator aligned |
| 12 | GitHub NUS-HPC-AI-Lab/loop-dropout (15★) | Weight-tied looped block + shared low-rank update; mask whole loop applications `m_t~Bern(p)` and rescale survivor by `1/p` (unbiased, variance `(1−p)/p`). | `M2ML-09`: tied/fresh RMS/alternating `e(T,√T,T mod 2)`; robust iff `‖(1−η)I+αW‖₂+|α|ε≤q<1`; `η_t=α_t(M+ε+γ)≤1`. | external N0; same loop-perturbation operator |

Additional Stage-B pool members verified real but not in the top 12: arXiv 2611.10649 (MACaQ block-Hadamard MXFP4), 2611.07217 (TileQuant tile allocation), 2612.20436 (MoE allocation scoring), 2608.28113 (H-Scale NVFP4), 2611.20384 (JointQ), 2610.32229 (MXFP4 MoE training), 2612.22714 (DEFECT), 2612.20134 (ScaleShift NVFP4 KV), 2611.26334 (temporal rotations 2-bit KV), 2611.23035 (Gemma 4 K=V paged), 2611.23445 (sub-4-bit CNN collapse), 2612.22000 (zero-gradient groups), 2612.20757 (MARPO margins), 2605.00380 (ResRL negative projection), 2602.15823 (CrispEdit), 2605.28649 (SAE vs subspace editing), 2612.15005 (LoopDAS), 2612.07005 (CED-Loop), 2610.25646 (spherical fixed-point halting), 2612.21403 (GRPO reward manipulation), 2611.38446 (RFPO); GitHub FutureMLS-Lab/FOSCAR, Hsu1023/DuQuant-v2, lordx64/phantom-kv, ValerioDolci/frontier-weight-edit, NUS-HPC-AI-Lab/POME, rikka4g/DiKE, kongtou20070406/FERN-Looped-LM, InferMatrixLab/vllm-rlt, kschwethelm/looped-lm-scaling, chi2liu/ABC-GRPO, HJCheng0602/nanoPD.

## 2. Interposition results (SOP-19, top 5 GitHub portals)

Command shape: `python3 -I -B tools/portal_ingest_interpose.py --title … --text "<bare operators>" --json`. All five returned `law5_guard=TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`, `rag_available=true`, 8 archive hits each.

| Portal | Pillars hit | Highest-signal archive collisions (Turn-0 candidates only) |
|---|---|---|
| FutureMLS-Lab/OSCAR | 3/7 (architecture_silicon, optimization_quantization, verification_swarm) | Astra "Two-bit KV cache certificates · 12 Dec 2026"; Track S223 `H_8_Had16_3`; Track S219 `2.0625 bpw` Sloane `Had.16.3*D*H_16`; Track S32 siliquant TPU bounds |
| Dynamis-Labs/spectralquant | 2/7 (architecture_silicon, verification_swarm) | Track S32 siliquant TPU/Pallas WCET; Track S84 `K_16` higher-order mesh; Track S259 wall-breaker continuum |
| latrixlabs/flash-hadamard | 2/7 (architecture_silicon, optimization_quantization) | Astra convergence; Track S164 `FWHT_256`/Monarch; Track S117 `FWHT_256 x bent4`; Track S156 structured non-diagonal FWHT; Astra Flash-KV certificates |
| 0xSero/turboquant | 3/7 (architecture_silicon, optimization_quantization, verification_swarm) | Track S182 Gemma-4-SiliQuant; S182d SiliQwen 3-way functor; S185b Silqing Stage-2; S232 Silqing-2.0 sm_86/AVX-512; S206 Qwen damped-Euler loop |
| NUS-HPC-AI-Lab/loop-dropout | 2/7 (architecture_silicon, optimization_quantization) | Track S230 hinged ANNA spectral floor; S116 HoloSphere megakernel; S108 tokenizer looping bridge; S104 Kronecker-factored embeddings |

### SOP-9 branch / open-PR enumeration (public, read-only)
- **FutureMLS-Lab/OSCAR:** branches `main`, `sglang-rebase`, `zhongzhu/llamacpp`, `donglinz/fix_token_leak`; 2 open PRs (#23 un-shard duplicate test classes, #13 INT2-KV PR).
- **Dynamis-Labs/spectralquant:** branches `main`, `v1`; 1 open PR (#2 Q=K ablation results).
- **latrixlabs/flash-hadamard:** branches `main`, `gh-pages`, `design/computation`; 0 open PRs.
- **0xSero/turboquant:** branch `main`; 4 open PRs (#20 TP-heads/eager fix, #19 restore missing audit_claims.py, #18 no_alloc ring-buffer decode zeros, #16 FlashInfer metadata classification).
- **NUS-HPC-AI-Lab/loop-dropout:** branch `main`; 0 open PRs.

### SOP-10 org sibling scan (public `isPrivate==false` only)
- **FutureMLS-Lab:** FOSCAR (quantized-KV paged decode kernels, CuTe DSL), FlashStates (hybrid state management for agentic inference), Taylor-Calibrate, CARE (covariance-aware rank-enhanced MLA), public `vllm` and `Mooncake` forks.
- **Dynamis-Labs:** spectralquant_package, hide-project ("The Geometry of Forgetting"), no-escape.
- **latrixlabs:** obs-splat.
- **NUS-HPC-AI-Lab:** LoopRes (loop residuals), **POME** (Post Optimization Model Edit via Muon-style projection), OrScale (orthogonalized updates), WiD (Wiener-informed decoding), SparseMeZO.
- **kongtou20070406:** proofline (zero-GPU roofline planner), FERN-Looped-LM.

## 3. Law 5 rejections (vocabulary-only lookalikes)

1. **arXiv 2603.04688** "Why the Brain Consolidates" — shares sleep/replay/consolidation/forgetting words; information-theoretic prose, no exact operator or falsifiable gate. REJECT.
2. **arXiv 2603.14517** "Learning to Forget: Sleep-Inspired Memory Consolidation" — shares sleep/consolidation vocabulary; an applied context manager for proactive interference, no Schur/replay-gate operator. REJECT.
3. **arXiv 2601.21938** BookNet — generic token matches only (attention, "paged"); pure vision rectification. REJECT.
4. **arXiv 2609.25498** WERR Map v3.0 — "Fractal Neural Synthesis"/"Orbital Error Dynamics" branding over a triage engine; no falsifiable operator. REJECT.
5. **arXiv 2611.02037** "Scalar Smoothness Is One Point on a Besov Spectrum" — shares Hessian/curvature words; no allocation or PSD operator. REJECT.
6. **arXiv 2612.19167** "Dissecting NVIDIA Blackwell: TMEM" — kernel benchmark; "replay" is hardware replay, not consolidation. REJECT.
7. **arXiv 2612.17862** "Where Does 4-Bit Quantization Break the Safety of VLMs?" — shares the "4-bit breaks X" phrasing; empirical safety benchmark with no PSD/margin law. REJECT.
8. **arXiv 2612.19218** "Synthetic Physics as Supervision" — GRPO appears only as a training flag, no group-relative operator. REJECT.

## 4. Top 5 concrete falsifiable Stage-1 experiments

All CPU-only, `< 500 MiB`, deterministic seeds, matched nulls, no external writes.

**E1 — Walsh concentration vs channel-mean cancellation** (target: `latrixlabs/flash-hadamard`; anchor `M2ML-02`)
- Operator: for `x=g(Wu)` with `g∈{GELU,ReLU}` (non-zero channel mean `μ`), quantize `Hx` vs `H(x−μ)` vs `H Dx` (random sign `D`) to FP4/INT4; measure `max_k|x̂_k|/mean_k|x̂_k|` and the sharp margin `B=Σ|x_k|(b_ik+b_jk)`.
- Matched null: random signed diagonal (`D`) and Haar orthogonal with the same seed set.
- Kill gate: centred rotation fails to reduce peak/mean and PD-loss count is not monotone in `B` over 20 seeds → kill "channel-sum concentration is the mechanism".
- Budget: `d≤256`, 20 seeds, exact float64, `< 64 MiB`.

**E2 — Integer water-filling prefix slack** (target: `Dynamis-Labs/spectralquant`; anchor `M2ML-03`)
- Operator: allocate `r_i` under `Σ w_i c_i(r_i)≤T` with `c_i(r_i)=4^-r_i`-type costs; compare fluid optimum, floor, nearest, DP; test `V_U(T+1)≤C_U(≤T)≤V_U(T+W)` and saturated loss `≤W−1`.
- Matched null: eigenvalue-shuffled spectrum (same marginal) and uniform allocation.
- Kill gate: DP-vs-water gap never exceeds one bundle cost on spectra with ≥3 distinct integer parts → the prefix-slack correction is not operational; kill.
- Budget: `≤ 32` layers, `< 16 MiB`.

**E3 — 2-bit eigenbasis rotation PSD guard** (target: `FutureMLS-Lab/OSCAR`; anchor `M2ML-02` + `M2ML-03`)
- Operator: `K'=QK` with `Q=eig(Σ_KV)`, per-block 2-bit round with `s=max|block|/qmax`; count PD loss of block Gram and test the `d*=2^(e−p−1)`, `k*∈(2^p,2^(p+1)]` cliff.
- Matched null: Haar random orthogonal and a permutation of coordinates at equal bit budget.
- Kill gate: eigenbasis never beats Haar on PD-loss count across 20 seeds → kill "spectral rotation is the mechanism" (vs generic incoherence).
- Budget: `d=64…128`, `< 128 MiB`.

**E4 — Guarded paged-KV admission vs floor** (target: `0xSero/turboquant`; anchor `M2ML-03`)
- Operator: `w_i=s_i⌈(p_i+H d_i)/P⌉` under budget `T`; compare nearest, unpaged floor, guarded admission; count overflow windows and utilisation on 1280 windows.
- Matched null: random token lengths with matched mean and uniform allocation.
- Kill gate: guarded admission is not 0-overflow while floor overflows on ≥1% of windows → kill the guard-band claim for this setting.
- Budget: `< 8 MiB`.

**E5 — Loop-dropout survival rescaling vs damped contraction** (target: `NUS-HPC-AI-Lab/loop-dropout`; anchor `M2ML-09`)
- Operator: `x_{t+1}=x_t+m_t Δ(x_t)/p`, `m_t~Bern(p)`; compare RMS error against tied-SR `e·T`, fresh-SR `e·√T`, alternating `e·(T mod 2)` and the damped bound `‖(1−η)I+αW‖₂+|α|ε≤q<1` with `T_max=min(τ_stab,τ_logit)−1`.
- Matched null: `p=1` deterministic iterate and variance-matched Gaussian noise.
- Kill gate: loop-dropout RMS falls outside the [fresh-SR, tied-SR] bracket on ≥3 of 20 seeds × `d∈{8,16}` → kill the bracketing prediction.
- Budget: `< 32 MiB`.

## 5. Third-party upstream contribution candidates (HOLD only — nothing opened)

All are `HOLD` pending PI sign-off; zero pull requests, issues or comments were created (`THIRD_PARTY_PRS=0`).

1. **0xSero/turboquant** (HOLD): open PR #18 reports no_alloc decode returning zeros for short ring history. Our `M2ML-03` paged-KV result (guarded 0 overflow vs floor 88/1280) suggests a guard-band regression test; content only, no action.
2. **NUS-HPC-AI-Lab/loop-dropout** (HOLD): inverse-survival rescaling `1/p` is unbiased but high-variance at small `p`; our `M2ML-09` bound `η_t=α_t(M+ε+γ)≤1` suggests a clamped variant worth a preregistered study.
3. **Dynamis-Labs/spectralquant** (HOLD): water-filled integer rounding may miss the `<1` prefix-slack correction implied by our saturated floor/ceiling bound `≤W−1`.
4. **latrixlabs/flash-hadamard** (HOLD): unsigned Hadamard on non-negative activations can concentrate channel sums (per 2611.37100 and our `M2ML-02`); a centred-rotation test path could be proposed.
5. **FutureMLS-Lab/OSCAR** (HOLD): 2-bit rotation without a PD guard may hit the binary16-style cliff our `M2ML-02` reports (40/40 PD lost undamped, 0/40 fixed & block); a damped-rotation guard is a candidate guard improvement.

## 6. Honesty / obstructions (N0 vs N1)

- Every external portal above is **N0**: claims come from abstracts/READMEs fetched live; none was independently reproduced in this sweep, and no external model was run.
- Our side is **N1** only for the five receipts re-read this sweep (`M2ML-01/05`, `M2ML-02`, `M2ML-03`, `M2ML-04`, `M2ML-09`). `M2ML-06..08` receipts were not in this sweep's input, so no match column cites them.
- `siliquant#196` is cited only as the public artifact surface for A1 format/allocation portals; its exact content was not re-verified here (N0 anchor). `transverse-interp#26/#27/#28` are the public surfaces of `M2ML-01/05`, `M2ML-04`, `M2ML-09` respectively.
- Interposition hits are Turn-0 candidates by contract, not promotions. Shared expedition ledgers (`cartography/*.md`, `verification/AUDIT_LOG.md`, `cartography/PI_INBOX.jsonl`, `crystals/*.md`) were not edited.
