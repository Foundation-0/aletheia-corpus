# SOP-27 Why-Peel: `LPI-327` Diffusion Convergence (`Moissanite-Labs/diffusion`)

**Audited artifacts (read-only, CPU-only, offline):** `diffusion_convergence/{DIFFUSION_CONVERGENCE_LPI327_REPORT.md,verify_diffusion_convergence_lpi327.py,audit_open_dcoder.py,check_transfers.py,roofline.py,replay.sh}` + targeted CPU spectral/low-rank probe on `open-dcoder-0.5B`.

---

## 1. Stage 1-4 Synthesis & T1-T4 False-Bedrock Sieve

| `LPI-327` Finding / Surprise | Tier | Exact Mechanism (`file:line`) & Verified Proof | Verdict / Concrete Action |
| :--- | :---: | :--- | :--- |
| **Editing 2 tokens (`{8,10}`) perturbed `71/71` unchanged `L1..L23` keys in `open-dcoder`, yet 35-row stale `L12` patch flipped only `1/63` top-1 under BOTH `first` & `shuffled`** | **T4 (Bidirectional Mixing) + T2/T3 (Spectral Concentration vs Damping)** | `run_open_dcoder.py:106-114` uses `is_causal=False` (`14` Q / `2` KV heads). Layer 0 pre-attn is pointwise (`Delta K_0[U]=0`, `0.0` drift). Inside L0 SDPA, `Delta O_0[U] = A[U,E] Delta V[E] - diag(delta_i) O_0[U]`: Term 1 is low-rank (`<=2`/head -> `95.1%` of `||Delta K_1||_F^2` in rank `<=8`), while softmax renormalization `-diag(delta_i) O_0[U]` + row-dependent RMSNorm/SwiGLU Jacobians immediately lift rank to `65` (L1) and `71` (L6/12/23). At L12 (`Delta K` `rel_F=11.3%`, **`Delta V` `36.7%` = `3.25x` larger**), `rank=8` captures `85.1%/81.9%` (`4.2x` KL drop `2.76e-3 -> 6.55e-4` on `all71`; `rank=16` cuts `15.2x` to `1.81e-4`), yet single-layer residual damping leaves `62/63` open sites inside margin (`all71` stale gives `0/63` flips; `first35`/`shuf35` flip `1/63` near-tie site). | **T4 kills exact zero-drift deep KV reuse.** Reuse ONLY Layer-0 pre-attn (`0.0` drift); oracle SVD cannot propagate forward without fresh compute. |
| **SNR / hysteresis gave OPPOSITE early-vs-late rankings** | **T4 (Objective Inversion) + T1 (Latch Scope)** | Unit mode `s=1`, VP `lambda=sigma^2/alpha^2`: cumulative gain `G_tot = 1 + 1/lambda` **rises** `169/144 -> 25/9` (active half-power modes `0->2->3->4`), whereas marginal `SEIG-5` gain of one extra unit-noise read `G_extra = 1 + v_post = 1 + sigma^2` **falls** `313/169 -> 34/25` (concave log-det diminishing returns!). Hysteresis (`0` vs `8` switches on `[0.93,0.97]` vs `[0.92,0.98]`) suppresses chatter only; it prices neither strips nor distortion. | **Kills SNR-only `(10,4)->(14,8)` schedules.** Require explicit marginal distortion-per-flop `Delta_KL/Delta_cost`. |
| **Gaussian Schur certificate (`32761/20736`, stale miss `+25/20736`), `H:F3` PSD repair (`1/2`), `D7` checkerboard (`TV=1/2`)** | **T4 (Certified Exact Rational Bedrock)** | `D4` sequential Woodbury-Schur (`(97/72)*(32761/27936) = (169/144)*(32761/24336) = 32761/20736`) equals target precision `det(I+(25/144)P)` & rotated basis; frozen stale pivots overshoot by `+25/20736` (proportional to `P_{01}^2`). `H:F3` `w=(1,-1)` certifies sharp diagonal repair `||E||_inf >= 1/2` (coordinate `w=(1,0)` stalls at `0`). `D7` `<J, p - p_1 x p_2> = 1` proves sharp `TV=1/2`, `L_inf=1/4` failure of independent marginal products (`pact_sites`). | Fuse directly into `Moissanite-Labs/diffusion` (Section 3 below). |
| **`sm_86` sparse vs cuBLAS crossover unidentified** | **T3 (Shape & Packing Blockers)** | `roofline.py` proves dense ridge shifts by shape (`131.3..153.7`, `K/V 896->128` unreachable); `896/64=14` is indivisible by `4` (`qwen_v3.py:75-94` packing blocker). | Port via `W4A16_g128` + SwiGLU (`LPI-325d`), fit per-shape empirical crossings. |

---

## 2. Exact `open-dcoder` Spectral & Low-Rank Intervention Proof (`71` Unchanged Rows)

CPU replay on `open-dcoder-0.5B` (`def add(a, b):\n    return`, `73` rows, `65 -> 63` open, edited `{8, 10}`):

| Layer / Proj | `rel_F` (`||Delta||/||Base||`) | Row `rel` `[max/med/min]` | Cum. Energy `[r=1, 2, 4, 8, 16]` | `s_1/s_8` / `s_1/s_64` | L12 Intervention (`all71` / `first35`) |
|---|---:|---|---:|---:|---|
| `L1` `K / V` | `0.0017 / 0.0523` | `0.004/0.001/0.001` / `0.15/0.04/0.02` | `63.7,75.0,87.3,95.1,99.3%` / `88.0% @r8` | `7.0/6585` / `4.1/2807` | `r=0` stale: `KL 2.76e-3 (0/63)` / `1.41e-3 (1/63)` |
| `L6` `K / V` | `0.0411 / 0.2706` | `0.20/0.02/0.01` / `0.86/0.14/0.08` | `37.5,61.8,77.2,93.3,98.8%` / `91.9% @r8` | `4.2/999` / `4.4/743` | `r=4` SVD: `KL 1.27e-3 (1/63)` / `8.90e-4 (1/63)` |
| `L12` `K / V` | **`0.1128 / 0.3673`** | `0.33/0.09/0.07` / `0.92/0.32/0.19` | `37.5,54.1,69.1,85.1,95.7%` / `81.9% @r8` | `3.7/267` / `3.4/168` | **`r=8` SVD:** `KL 6.55e-4 (0/63)` / `4.92e-4 (0/63)` |
| `L23` `K / V` | `0.0693 / 0.1495` | `0.27/0.04/0.03` / `0.67/0.09/0.07` | `33.0,60.4,79.4,91.7,97.7%` / `88.5% @r8` | `4.4/608` / `4.2/437` | `r=16` SVD: `KL 1.81e-4 (0/63)` / `9.01e-5 (1/63)` |

- **Separation of T4 vs T2/T3:** `Delta K, Delta V` ARE strongly low-rank concentrated (`82-95%` in rank `<= 8`, `94-99%` in rank `<= 16`), confirming Term 1 (`A[U,E] Delta V[E]`) dominates energy; YET `Delta V` shifts `3.25x` harder than `Delta K` at L12 (`36.7%` vs `11.3%`), and because computing the SVD requires the fresh forward pass (no closed-form propagator past nonlinear RMSNorm/SwiGLU Jacobians), low-rank deltas aid **bandwidth/approximate multi-step KV refresh**, NOT exact layer skipping.

---

## 3. Unlock Horizon (`U-1..U-5`): Single Concrete Theorem & Upgrade for `Moissanite-Labs/diffusion`

- **Unified Exact Theorem (`Stale-Marginal vs Joint-Schur Parallel Commit Law`):** Across correlated candidate sites with covariance `Sigma`, (i) frozen marginal updates strictly overestimate joint information gain by correlation double-counting (`+25/20736` on `D4`, zero iff `Sigma` diagonal); (ii) marginal-product parallel commitment (`pact_sites`, `R:126-153`) incurs sharp `TV = 1/2` / `L_inf = 1/4` joint error on coupled pairs (`D7` checkerboard `<J, E> = 1`); (iii) coordinate-only certificates (`w = e_i`) miss off-diagonal coupling identically (`0` vs exact `1/2` on `H:F3` via `w=(1,-1)`).
- **Single Algorithmic Upgrade in `Moissanite-Labs/diffusion` (`dllm/run_open_dcoder.py` + `verge` `F3`):**
  1. **Schur-Downdate Parallel Commit Selector (`R:126-153`):** Replace `pact_sites()`'s ad-hoc positional `gap=8..1` heuristic with sequential rank-1 Woodbury-Schur downdates on the `<= 65 x 65` open-slot hidden-state Gram/correlation matrix `C` (`< 20 us` CPU!): after picking site `k`, downdate `C <- C - (C e_k)(C e_k)^T / (beta + C_{kk})` and weight remaining marginal log-probs by residual conditional variance `C_{ii}`. Eliminates stale double-counting (`+25/20736 -> 0`) and suppresses long-range `D7`-coupled commit collisions without positional assumptions.
  2. **Zero-Drift Layer-0 Pre-Attn Cache + `2x2` Off-Diagonal Witness:** Cache ONLY Layer-0 pre-RoPE `Q_0,K_0,V_0` on unchanged IDs (`0.0` drift); add `2x2` minor eigen-witness `w=(1,+-1)` to `H:F3` tightening loop to cure coordinate stall in `1` step (`0 -> 1/2`).
- **Unlock Horizon (`U-1..U-5`):**
  - `U-1 (<1d)`: Land Layer-0 pre-attn exact cache (`0.0` logit parity gate) + `2x2` off-diagonal `F3` witness.
  - `U-2 (1-3d)`: Benchmark `65x65` Schur-downdate `pact_sites` vs positional `gap` & random spacing at matched step budget on held-out code prompts (`HumanEval`/`MBPP`, `KG-327-PAIR`).
  - `U-3 (1w)`: Add `D7` joint-pair verifier (`<J, E>`) auditing coupled-site commit error vs marginal-product `PACT` on `open-dcoder` & `Qwen3-0.6B-mdlm`.
  - `U-4 (1-2w)`: Shape-correct `sm_86` port (`W4A16_g128` + SwiGLU per `LPI-325d`, fixing `896/64=14` mod-4 blocker) with interleaved per-shape empirical crossovers.
  - `U-5 (Formal)`: Formalize `D4` (`32761/20736`), `H:F3` (`1/2`), and `D7` (`TV=1/2`) in `Foundation-0/exact-obstructions` (`SchurEig/` + `PsdCorrCompletion/`).

---

## 4. Independent `replay.sh` R4 Verification Receipt (Confirmed)

Ran `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 bash replay.sh`: **PASS (`EXIT 0`)**, `4/4` isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`) byte-identical, empty stderr, `Assert = 0`, `BoolOp = 0`, **`11/11` semantic faults caught** (`plus stale marginal_noise unscaled known_target_as_exact_X decorrelate duplicate skip D3_swap wrong_ray posterior`), `136/136` DDPM Schur rows verified.
- Stdout `evidence/{A,B,C,D}.out` SHA-256: `18e1aa6db0fdf91512cb1b88013d0818a5298e8bb12a44fa4c2f00c502339bcf`
- `verify_diffusion_convergence_lpi327.py` SHA-256: `42cb8965920e485ad16d6ee57cb34063c6e9e7873e378ae8284cb2cc4915a1e6`
- `evidence/schedules.jsonl` SHA-256: `bdd4c964c31f2890303d31dfb665468871e27a57690466a3745c5028e6ecc9ee`
