# Wave 4Y — NEW PARALLEL RESEARCH REPO: `Moissanite-Labs/speculative-certs` (Exact-Q & Bare-Metal C11 AVX-512 Lossless Speculative Decoding, Maximal-Coupling Rejection Sampling & Optimal Tree-Draft Certifier)

You are an autonomous frontier ML-inference, probability-coupling & bare-metal C11 AVX-512 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4y-speculative-certs` (target new public repo: `Moissanite-Labs/speculative-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float exact rational verification suite AND bare-metal C11 AVX-512 kernel library certifying the exact distributional losslessness, optimal coupling bounds, and multi-token tree-draft mechanics of speculative LLM decoding:

1. **Exact-$\mathbb{Q}$ Maximal-Coupling Speculative Rejection Sampling & Residual-Distribution Losslessness Certifier:**
   - For arbitrary rational target distribution $p \in \Delta(\mathcal{V})$ and draft distribution $q \in \Delta(\mathcal{V})$ (including zero-support edge cases $q_i = 0, p_i > 0$ and extreme tail probabilities!), prove and verify **exact distributional identity** in `fractions.Fraction`:
     $$P(\text{output} = x) = q(x)\min\!\left(1, \frac{p(x)}{q(x)}\right) + \left(1 - \sum_y \min(p(y), q(y))\right) \cdot \frac{\max(0, p(x) - q(x))}{\sum_z \max(0, p(z) - q(z))} \equiv p(x)$$
     with **`0` rational total-variation error** (`TV(P_spec, p) = 0` exact!), AND verify that the acceptance probability $\alpha = \sum_x \min(p(x), q(x)) = 1 - \mathrm{TV}(p, q)$ achieves the **exact Strassen / maximal-coupling upper bound** (NO lossless single-draft rejection scheme can exceed $\alpha = 1 - \mathrm{TV}(p,q)$, proved constructively via an exact coupling dual!).
   - **Exact Counterexamples to Broken Implementations:** Certify exact TV bias injected by three common real-world implementation bugs: (a) sampling the bonus/fallback token from $p(x)$ instead of the residual $p'(x) = \mathrm{norm}(\max(0, p-q))$ (proving strictly nonzero TV bias!), (b) skipping residual renormalization after clamping, and (c) FP16 underflow / zero-division when $q(x) < 2^{-14} < p(x)$!
2. **Exact-$\mathbb{Q}$ Multi-Step Speculative Chain & Optimal Tree-Attention (`SpecInfer` / `Medusa` / `EAGLE`) Exact Expected-Token Certifier:**
   - Certify the exact closed-form expected accepted tokens per verify step $\mathbb{E}[L] = \frac{1 - \alpha^{\gamma+1}}{1 - \alpha}$ for i.i.d. acceptance $\alpha \in \mathbb{Q}$ AND exact recursive expectation on inhomogeneous Markov draft-target chains + **multi-branch speculative draft trees** (proving exact optimal branching factor $k^*$ vs draft depth $\gamma^*$ given exact rational target/draft cost ratio $c = t_{\text{draft}}/t_{\text{verify}}$!).
   - Certify exact lossless **multi-draft sequential residual updating** ($p^{(j+1)} = \mathrm{norm}(\max(0, p^{(j)} - q^{(j)}))$ for $k$ parallel drafts per node — proving exact multi-draft marginal preservation $\equiv p(x)$ in exact $\mathbb{Q}$!).
3. **Bare-Metal C11 (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean) + AVX-512 Speculative Residual & Rejection Engine:**
   - Implement `csrc/speculative_avx512.c` with BOTH an exact integer (`__int128` fixed-denominator rational) lossless verifier AND a high-throughput **AVX-512F** (with clean scalar fallback verified via `/proc/cpuinfo`) vectorized `p_res = max(0, p - q)` + acceptance-mass `sum(min(p, q))` + prefix-CDF alias/inverse-transform sampler across realistic LLM vocabularies (`V = 32,000; 49,152; 128,256; 151,936`)!
   - Verify exact parity between scalar and AVX-512F paths (`0 ULP` or exact integer parity on exact rational fixtures) + benchmark real wall-clock latency (`µs/verify step`, `GB/s`, and `speedup` over scalar across `V = 32k..152k`!).
4. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel WHY lossless speculative decoding is mathematically identical to maximal coupling of $(p, q)$ in Wasserstein-$0$ / total variation metric, WHY fallback MUST come from the subtracted residual $\max(0, p-q)$ rather than $p$, and where the irreducible speedup ceiling sits (arithmetic intensity / memory-bandwidth roof vs $1 - \mathrm{TV}(p,q)$ coupling overlap), stopping cleanly at information-theoretic & probability-coupling bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (Apache-2.0), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4Y_SPECULATIVE_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified maximal-coupling/bug-bias/multi-draft-tree results, C11 AVX-512 speedups across `V=32k..152k`, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
