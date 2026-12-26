# Strike 6 Round 1 Findings: Hodge-Split Attention (HSA) & Kernel-Fused Reversible Attention (CPU-Only)

1. **Architectures (`KF-RevAttn` & `HSA`):** Directly transfer our zero-Mathlib Lean 4 `SimplexCurl` library (`Foundation-0/quotient-lp-bounds#21`, 129 theorems) to looped Transformers at bit-exact integer parameter parity (`16,388` attn params across all 4 arms; fewer MACs/step than `std_mha`). `KF-RevAttn` fuses symmetric PSD kernels pre-softmax via $A_{\text{pot}}=\operatorname{softmax}_j(\operatorname{LogSumExp}_h(\log w_h+S^{(h)}))=D_{\text{mix}}^{-1}\sum_h w_h B^{(h)}$ with PSD $M_{\text{pot}}\succeq 0$ (exact $D_{\text{mix}}$-reversibility, spectrum in $[0,1]$, monotone Lyapunov descent). `HSA` splits heads 50/50 into a reversible Potential Bank and a $D_{\text{mix}}^{1/2}$-whitened Skew-Curl Bank $K_{D,c}=\tilde{D}^{-1/2}(P_{\tilde{D}}\frac{\hat{A}_c-\hat{A}_c^\top}{2}P_{\tilde{D}})\tilde{D}^{1/2}$ with symmetric $M_{\text{curl},c}$ ($\langle X, K_D X M_{\text{curl}}\rangle_D=0$) gated by our exact non-commuting Lean 4 stability ceiling.
2. **Exact-Operator Theorems & SOP-27 Why-Peel Highlights:**
   - Single-head softmax log-Kolmogorov ratio equals logit triangle curl $\omega_Z(i,j,k)$; post-norm multi-head mixing breaks reversibility even for symmetric heads (`kernelP/Q`: `cycleGap=17/1120`, ratio `435/299`, irreparable Condorcet cycle `nextPref=(1/84,3/40,1/24)`), whereas pre-norm `KF-RevAttn` gives exact gap `0`, ratio `1`, and monotone Dirichlet descent.
   - **$N$-Site Parseval Curl Identity:** $\sum_{i,j,k=1}^N \omega_K(i,j,k)^2 = 12 N \|P_{T\Delta_N} K P_{T\Delta_N}\|_F^2$ (generalizing Lean 4's $1/12$ constant from $N=3$ to all $N\ge 3$).
   - **Non-Commuting Joint Contraction Theorem:** Bare uniform Lean 4 gating STILL blows up when potential $\mathcal{S}_0$ and curl $\mathcal{K}$ do not commute (exact witness: pot `1/4`, curl `89/100`, cross `+8/5` -> joint `169/100 > 1`); adding the exact factor $h w_{\text{spec}}^2 \le 12(2m-hm^2)(1-\frac{h\rho_{\text{pot}}}{2(1-hm)})$ guarantees contraction (witness: `sigma_max^2 = 81/100 < 1`).
   - **Directed-Cycle Obstruction:** Any $O(d)$-equivariant symmetric `KF-RevAttn` is bit-identical on $C_N^+$ vs $C_N^-$ (diff `0`); gated `HSA` separates them with exact rational margin and monotone fixed-point contraction.
3. **Exact-$\mathbb{Q}$ R4 Certificate (`verify_hodge_attn_exact_q.py`):** **46/46 checks PASS**, 0 bare asserts, 0 floats, 0 em/en dashes, 5/5 planted faults caught. All 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with **0 B stderr** and bit-identical stdout SHA-256: `0a74742462fbbbf310c22c963ffcff2a2864765ccbc4e6daf7c4b5d573053189`.
4. **CPU-Only Smoke Pilot (`CUDA_VISIBLE_DEVICES=""`, K-06 compliant, 1 seed, 30 ep, 44.4s; N2 open for 5-seed GPU):**
   - **Regime A (Undirected Harmonic Equilibrium, $T=6\to 48$, `17,862` params):** `std_mha` blows up (`0.00180 -> 4.86e6` MSE, `kolm=1.06e-3`); `kf_rev_attn` (`0.00255 -> 0.00256`, `kolm=7.3e-10`) and `hsa_gated` (`0.00190 -> 0.00197`, `res=2.39e-5`, `gate=0.40`, `w_curl=3.22`) contract monotonically (`2.47e9x` lower $T=48$ MSE than `std_mha`).
   - **Regime B (Directed Cyclic Tracking, $T=6\to 48$, `17,990` params):** `kf_rev_attn` is blind (`T24 dir_acc=57.8%`, `margin=-0.0035`); `std_mha` blows up (`T6=0.00525 -> T48=55,287`, `dir_acc` collapses `98.4% -> 57.8%`); `hsa_ungated` over-steers at `w_curl=5.82 > 3.22` (`T24 dir_acc=53.1%`, `T48 MSE=0.01315`); **`hsa_gated` wins Pareto frontier** (`T6/T24/T48 dir_acc = 96.9%/92.2%/93.8%`, lowest `T48 MSE = 0.00706`, `res=7.39e-5`, active gate `0.41-0.43`).
5. **Deliverables & SHA-256 (`strike6_hodge_attention/`):**
   - `HODGE_ATTENTION_THEORY_AND_WHY_PEEL.md`: `eec1ad48dfee2a061882df016724ee3e492277672b331496fb95ca6648ab018f`
   - `verify_hodge_attn_exact_q.py`: `e0bef0872bdc26c21d6901426561670df1a4daf6db5e12fc3097c344b5b62e14`
   - `gpu_bench_hodge_attention.py`: `b8c773ff1614096244ab6ae6b161fff245291a3f7c409152e96653447648a67d`
   - `run_guarded.sh`: `b21a6c7486679ad7509956851c4d6f558e21777f106c183b0d8cadb98f2569ef`
   - `receipts/r4_mode{1_IB,2_IOB,3_IBW}.{out,err}` + `receipts/CPU_SMOKE_VERDICT.json` (`d8a2dc8e546b440141be04e800cd5eb4bb9bae19e926000d044ad2a0b963b33b`)
6. **Round 2 Guarded RTX 3080 Command (when GPU is idle):**
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention
   ./run_guarded.sh --regime all --seeds 0,1,2,3,4
   ```
   Writes atomic `STAGE1_VERDICT.json`, NVML CSV traces, and checks `torch.cuda.memory_allocated()==0` & peak VRAM `< 6.5 GiB` at exit.
