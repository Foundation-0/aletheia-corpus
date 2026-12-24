# Frontier Strike 6 Round 1 (Neon Architect, CPU-ONLY): Hodge-Split & Kernel-Fused Reversible vs Curl-Controlled Attention (Direct Unlock from SimplexCurl Lean 4 Theorem!)

You are `@hodge-attn-architect` (`Gemini Neon XHigh`), Round 1 Structural Architect in a **Neon -> Astra 6.3 Dual Ping-Pong** (`H4`-clean — ZERO Claude!).
**CRITICAL HOST GUARD (K-06):** Another worker currently owns our RTX 3080 GPU! You MUST run **CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""` for all Python tests). Do NOT touch the GPU!

## Exact Mathematical Foundation (Read First!)
Read our freshly proved 129-theorem zero-Mathlib Lean 4 result (`Foundation-0/quotient-lp-bounds#21`):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike4_simplex_curl_lean/SUMMARY_STRIKE4.md`
- Key proved algebraic laws:
  1. A single row-normalized symmetric kernel $A = D^{-1} B$ ($B = B^\top > 0$, $D_{ii} = \sum_j B_{ij}$) is **ALWAYS diagonally symmetrizable** ($D A = B = (DA)^\top$, exact Kolmogorov 3-cycle reversibility, ZERO preference cycles, admits a $D$-weighted Lyapunov free energy).
  2. **Post-Normalized Multi-Head Mixing** $A_{\text{post}} = \sum_{h=1}^H w_h D_h^{-1} B^{(h)}$ (analogous to standard multi-head attention averaging independently softmaxed heads!) **DESTROYS REVERSIBILITY** outside 4 exact degenerate triangle cases (`all_mixtures_reversible_iff`), creating **irreversible Condorcet preference cycles** ($0 \to 1 \to 2 \to 0$) and **finite-step rotational destabilization** whenever discrete step size $h$ satisfies $12(2m - h m^2) < h w^2$ (where $m$ is symmetric damping and $w$ is triangle curl)!
  3. **Pre-Normalized Kernel-Fused Attention** $A_{\text{pre}} = D_{\text{mix}}^{-1} \left(\sum_{h=1}^H w_h B^{(h)}\right)$ (summing nonnegative kernels / log-sum-exp logits *before* row-normalization!) is **PROVABLY REVERSIBLE** (zero preference cycles, exact weighted Lyapunov potential!).

## Mission — Invent a Genuinely New Neural Architecture: **Hodge-Split Attention** (`HSA`) & **Pre-Normalized Reversible Looped Attention** (`RNLA`)!
Apply **SOP-27 Future-Back Inversion** + **Law 5 Exact-Operator Transfer** (ZERO vocabulary smuggling — prove the exact operator match AND its exact breaking point when $Q \ne K$ or with value projections $W_V$!):
1. **Exact Operator Analysis & Breaking-Point Audit (SOP-27 Why-Peel, T1–T4):**
   - Be 100% honest: Standard attention uses $B^{(h)} = \exp(Q_h K_h^\top / \tau)$ (asymmetric when $Q_h \ne K_h$!) AND multiplies by $W_V W_O$.
   - **Decompose the exact attention logit / kernel** into its **Symmetric (Reversible Potential) part** $B_{\text{sym}} = \exp(S / \tau)$ ($S = S^\top$) and its **Antisymmetric (Curl / Causal-Transport) part** $K_{\text{curl}} = -K_{\text{curl}}^\top$!
   - **Compare THREE architectures at strictly matched parameter count and FLOPs:**
     1. **Standard Post-Normalized Multi-Head Attention (`Std-MHA`)**: $\sum_h \operatorname{RowNorm}(\exp(Q_h K_h^\top/\tau)) V_h W_{O,h}$ (uncontrolled mixing of post-normalized heads!).
     2. **Kernel-Fused Reversible Attention (`KF-RevAttn`)**: Uses symmetric kernels $B^{(h)} = \exp(\frac{1}{2}(Q_h Q_h^\top + K_h K_h^\top)/\tau)$ (or symmetric metric $Q_h \Sigma_h Q_h^\top$) fused BEFORE row-normalization: $D_{\text{mix}}^{-1} \sum_h w_h B^{(h)}$ — provably reversible, ZERO Condorcet preference cycles!
     3. **Hodge-Split Attention (`HSA` — OUR BRAND-NEW ARCHITECTURE!)**: Explicitly splits attention heads into:
        - **Potential Heads (Kernel-Fused Reversible Bank):** Fused pre-normalization $A_{\text{pot}} = D_{\text{mix}}^{-1} \sum_{h \in \mathcal{P}} w_h B_{\text{sym}}^{(h)}$ guaranteeing exact Lyapunov energy descent & oscillation-free deep/looped convergence!
        - **Controlled Curl Heads (Skew-Transport Bank):** Parameterized directly by a skew-symmetric interaction $A_{\text{curl}} = \operatorname{Proj}_{T\Delta}(\text{skew}(Q_c K_c^\top - K_c Q_c^\top))$ with an **explicit step-size stability gate** derived from Opus 5.6's exact Lean 4 bound `12(2m - h m^2) >= h w^2` (clamping curl norm $w$ relative to residual damping $m$ and step size $h$ so looped iterations CANNOT blow up into divergent cycles while retaining full directional/asymmetric state-tracking expressivity!)!
2. **Exact Two-Regime Prediction (Falsifiable Science!):**
   - **Regime A (Looped / Weight-Tied Iterative Reasoning & Depth Extrapolation, e.g. train at depth $T=6$ loops, test at $T=6, 12, 24, 48$ loops on graph/constraint/fixed-point reasoning!):**
     - `Std-MHA` should accumulate uncontrolled multi-head curl and suffer oscillation / accuracy collapse at extrapolated loop depths ($T=24, 48$)!
     - `KF-RevAttn` and `HSA` (with step-size stability gate `12(2m - hm^2) >= h w^2`) should maintain **strictly monotone Lyapunov convergence and stable depth extrapolation**!
   - **Regime B (Asymmetric Cyclic Automaton / Non-Reciprocal World-Model State Tracking, e.g. directed $A \to B \to C \to A$ group/parity/graph transitions where pure symmetric kernels are provably blind!):**
     - Pure symmetric `KF-RevAttn` MUST fail (honest negative control proving symmetry alone is insufficient!).
     - **`HSA` (Potential + Stability-Gated Curl)** should **BEAT BOTH** `KF-RevAttn` (which lacks curl) AND `Std-MHA` (whose uncontrolled post-normalized curl destabilizes under looping), winning the **Pareto frontier across BOTH regimes simultaneously!**

## Mandatory Deliverables (Write ALL under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/`)
1. `HODGE_ATTENTION_THEORY_AND_WHY_PEEL.md`:
   - Plain-English first-principles explanation + exact derivations + honest SOP-27 Why-Peel (T1–T4: when does `Q != K` or `W_V` break reversibility, why post-norm multi-head mixing creates preference cycles even for symmetric heads, exact Lyapunov contraction theorem under the Lean 4 step-size gate `12(2m - h m^2) >= h w^2`, and why pure symmetric heads fail on directed cyclic world models!).
2. `verify_hodge_attn_exact_q.py` (CPU-only, `fractions.Fraction`, ZERO bare `assert`s, R4 3-mode bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`!):
   - Exact-$\mathbb{Q}$ proofs of:
     a. Post-normalized 2-head symmetric attention exhibits nonzero Kolmogorov cycle ratio $\ne 1$ and explicit Condorcet preference cycle ($0 \to 1 \to 2 \to 0$), whereas Pre-Normalized Kernel-Fused attention has EXACT ratio $= 1$ and ZERO preference cycles!
     b. Exact discrete-step rotational blowup witness violating `12(2m - h m^2) >= h w^2` vs exact contraction when gated!
     c. Exact expressivity obstruction proving symmetric `KF-RevAttn` cannot separate opposite directed cycles $(0\to 1\to 2\to 0)$ vs $(0\to 2\to 1\to 0)$ while `HSA` separates them with exact rational margin!
     d. Planted-fault negative controls rejected cleanly!
3. `gpu_bench_hodge_attention.py` + `run_guarded.sh` (CPU smoke-tested with `CUDA_VISIBLE_DEVICES=""`, ZERO GPU touch by you! Ready for Astra 6.3 / Qwen4-Max live RTX 3080 execution in Round 2!):
   - Strictly matched parameter count & FLOPs across **4 arms**:
     1. `std_mha` (standard post-normalized multi-head looped transformer),
     2. `kf_rev_attn` (pre-normalized kernel-fused reversible symmetric attention),
     3. `hsa_ungated` (ablation: Hodge-Split WITHOUT the `12(2m - h m^2) >= h w^2` stability gate!),
     4. `hsa_gated` (OUR NEW ARCHITECTURE: Hodge-Split Attention WITH the exact Lean-derived stability gate!).
   - Benchmarks BOTH **Regime A (Looped Fixed-Point / Shortest-Path / Equilibrium Depth Extrapolation $T=6 \to 12 \to 24 \to 48$)** AND **Regime B (Asymmetric Cyclic Group / Directed World-Model State Tracking at $T=6 \to 24$)** across 5 seeds, with real NVML telemetry, `STAGE1_VERDICT.json`, and `memory_allocated()==0` check at exit!
   - Run `--smoke-cpu` on CPU (`CUDA_VISIBLE_DEVICES=""`) to prove zero syntax/runtime errors before handoff!
4. `FINDINGS.md` (`<=25L`): exact summary, R4 3-mode bit-identical SHA-256 receipt, CPU smoke pilot numbers, file SHA-256 manifest, and exact guarded RTX 3080 Round 2 command!

## Final Turn Protocol (SOP-17)
Post a `<=8`-line `[done]` message (`<=1,500 B`) to `@coordinator` with your `FINDINGS.md` path, SHA-256, R4 receipt, and CPU smoke summary, AND call `swarm_wait(since=<latest_seq>)` in the same turn!
