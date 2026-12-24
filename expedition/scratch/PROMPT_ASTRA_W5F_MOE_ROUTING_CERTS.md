# Wave 5F — NEW PARALLEL RESEARCH REPO: `Moissanite-Labs/moe-routing-certs` (Exact-Q & Bare-Metal C11 AVX-512 Sparse Mixture-of-Experts Load-Balancing, Capacity-Drop Lower Bounds, Auxiliary-Loss-Free Bias Equilibrium & Optimal Expert-Choice Routing Certifier)

You are an autonomous frontier ML-systems, combinatorial-optimization & bare-metal C11 AVX-512 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5f-moe-routing-certs` (target new public repo: `Moissanite-Labs/moe-routing-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float exact rational verification suite AND bare-metal C11 AVX-512 sparse Mixture-of-Experts (MoE) routing kernel library certifying the exact load-balancing, token-drop, bias-equilibrium, and throughput mechanics of modern sparse MoE transformers (`E = 8, 16, 64, 128` experts, `top-k` = `1, 2, 4, 8`):

1. **Exact-$\mathbb{Q}$ Token-Choice Top-$k$ Capacity-Drop Lower Bounds, Load-Imbalance Entropy & Switch Auxiliary-Loss Sharpness:**
   - Given rational router logits $S \in \mathbb{Q}^{T \times E}$, capacity factor $C = \lceil \gamma \cdot k T / E \rceil$, and token-choice top-$k$ routing, certify in exact rational arithmetic (`fractions.Fraction` / `int`):
     - Exact **Hall-marriage / max-flow zero-drop feasibility** vs exact **Hall-violating witness subset $U \subseteq [T]$** proving unavoidable token drops $\ge \sum_{e} \max(0, L_e - C)$ under greedy top-$k$!
     - Certify the exact **Switch-Transformer auxiliary load-balancing loss** $\mathcal{L}_{\text{aux}} = E \sum_{e=1}^E f_e P_e \ge 1$ (proved by Cauchy–Schwarz when $f_e = P_e$, with strict minimum `1` iff perfectly uniform $f_e = P_e = 1/E$!), PLUS an explicit **adversarial Goodhart counterexample** showing $f_e$ and $P_e$ anti-correlated can push $\mathcal{L}_{\text{aux}} < 1$ (`< 1` while `50%+` tokens drop or collapse to half the experts!! — proving why $\mathcal{L}_{\text{aux}}$ alone is NOT lower-bounded by `1` when $f_e \ne P_e$!).
2. **Exact-$\mathbb{Q}$ Auxiliary-Loss-Free Dynamic Bias Routing (Dual Kantorovich / Laguerre Equilibrium!) vs Expert-Choice Top-$C$ Routing:**
   - Formalize **auxiliary-loss-free bias-shifted top-$k$ routing** (`s'_{t,e} = s_{t,e} + b_e`, used in DeepSeek-V3/V4 style routers) as the **exact dual potential $b \in \mathbb{Q}^E$ of a capacitated semi-assignment / optimal-transport LP**!
   - Certify exact rational **zero-drop balanced bias equilibrium vectors $b^* \in \mathbb{Q}^E$** (exact primal-dual optimality: maximizing total routed score $\sum_{t,e} x_{t,e} s_{t,e}$ subject to $\sum_e x_{t,e} = k$ and $\sum_t x_{t,e} \le C$ with **`0` duality gap** and **`0` dropped tokens**!), AND compare directly against **Expert-Choice routing** (where each expert picks its top-$C$ tokens — certifying zero expert imbalance yet exhibiting an exact rational **token-starvation witness** where some tokens receive `0` experts while high-norm hub tokens hoard `>k` experts!).
3. **Exact-$\mathbb{Q}$ FP32 Tie-Breaking / Top-$k$ Stability & Bare-Metal C11 (`-O3`, `ASan/UBSan`) + AVX-512F Fused Bias-Shift Top-$k$ + Capacity-Dispatch Kernel:**
   - Implement `csrc/moe_routing_avx512.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) containing:
     - Exact `__int128` verifier for Hall drop bounds, anti-correlated $\mathcal{L}_{\text{aux}} < 1$ Goodhart witness, dual bias-equilibrium optimality (`0` gap, `0` drops), and Expert-Choice starvation witness!
     - **AVX-512F** (with clean scalar fallback verified via `/proc/cpuinfo`) fused bias-added top-$k$ router + deterministic canonical tie-breaking + prefix-sum token-to-expert scatter index builder (`E = 64, 128`, `k = 2, 8`, `T = 1,024..16,384` tokens)!
   - Verify exact bit-for-bit parity between AVX-512F and scalar routing assignments (`0` index mismatches across `100%` of tokens!) and benchmark real wall-clock latency (`µs/batch`, `Mtokens/s`, `speedup` over scalar!).
4. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel WHY naive token-choice top-$k$ triggers rich-get-richer routing collapse, WHY auxiliary loss $\sum f_e P_e$ introduces gradient interference AND can even dip below `1` under anti-correlation, and WHY auxiliary-loss-free bias shifting works mathematically (it is literally coordinate ascent on the dual Kantorovich potentials of a capacitated semi-assignment polytope!), stopping cleanly at LP-duality & Hall-matching bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (Apache-2.0), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5F_MOE_ROUTING_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Hall-drop/aux-Goodhart/bias-dual-equilibrium/expert-choice-starvation results, C11 AVX-512 speedups, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
