# Wave 4Q — NEW PARALLEL RESEARCH REPO: `Moissanite-Labs/flash-kv-certs` (Exact-Q & Bare-Metal C11 AVX-512 Streaming Online-Softmax Error-Envelope, RoPE Frequency-Invariance & Hadamard KV-Cache Quantization Certifier)

You are an autonomous frontier ML-systems, numerical-analysis & AVX-512 C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4q-flash-kv-certs` (target new public repo: `Moissanite-Labs/flash-kv-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-dependency exact mathematical certification & bare-metal C11 AVX-512 kernel suite covering the three precision-critical primitives of long-context LLM inference:

1. **Exact-$\mathbb{Q}$ / Algebraic Streaming Online-Softmax (`FlashAttention` Safe-Max) Rescaling Invariance & Catastrophic-Cancellation Bounds:**
   - Prove and verify exact algebraic invariance of block-tiled online softmax (`m_new = max(m_old, m_blk)`, `l_new = l_old * exp(m_old - m_new) + l_blk * exp(m_blk - m_new)`) across arbitrary tile partitions (`B_c in {1, 4, 16, 64, uneven}`), including exact rational polynomial/Padé Taylor-enclosure bounds on `exp(x)` for $x \le 0$ so **rigorous interval/rational envelopes** certify exact output accuracy without trusting float64 as ground truth!
   - Construct adversarial long-context logit patterns (attention sinks + late-context spike logits $\Delta = 40..90$, alternating extreme blocks, underflow-inducing plateaus) that break naive unshifted or fp16-accumulated streaming softmax (`NaN` / `>1e-1` attention drift) while our certified tiled FP32-accumulated & rational-enclosure kernel holds tight proven bounds!
2. **Exact-$\mathbb{Q}$ Linear-RoPE `k_bias` Commutativity, Relative-Position Invariance & Exact-Rational Cayley/Pythagorean Rotation Audit:**
   - Certify exact rational $2\times 2$ orthogonal rotation invariants $R(\theta_m)^\top R(\theta_n) = R(\theta_{n-m})$ on exact Pythagorean-triple rational frequencies ($\cos\theta = \frac{a^2-b^2}{a^2+b^2}, \sin\theta = \frac{2ab}{a^2+b^2}$) AND exact $0$-bpw linear-RoPE key-bias commutativity $R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$ (zero drift across arbitrary sequence offsets $t$!).
   - Certify exact rational norm/dot-product distortion bounds when quantizing keys BEFORE vs AFTER RoPE (proving constructively why pre-RoPE vs post-RoPE quantization interacts differently with anisotropic outlier channels and why randomized Hadamard `HD` spreading collapses per-channel max-norm!).
3. **Exact-$\mathbb{Q}$ Hadamard-Spread (`HD`) & Sub-4-Bit KV-Cache Quantization Error-Envelope Certifier + Bare-Metal C11 AVX-512 Kernels:**
   - Certify exact rational infinity-norm / coherence reduction bounds under Walsh–Hadamard + diagonal Rademacher spreading $x \mapsto \frac{1}{\sqrt{d}} H D x$ (proving exact worst-case $1/\sqrt{d}$ peak collapse on 1-sparse attention-sink outliers AND showing the exact deterministic counterexample where unrandomized $H$ preserves a worst-case Walsh vector!).
   - Implement standalone zero-dependency **C11 (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean) + AVX-512 (with scalar fallback verified via `/proc/cpuinfo`)** kernels (`csrc/flash_kv_avx512.c`):
     - Tiled safe online-softmax + attention output accumulation (`B_c = 32, 64`),
     - In-place AVX-512 FWHT (`d = 64, 128`) + symmetric 2-bit/4-bit group-quantized KV dot-product kernel!
   - Verify exact parity against independent Python exact-$\mathbb{Q}$ / interval-enclosure oracle (zero shared code!) + benchmark real wall-clock throughput (`ms` / `GB/s` / `speedup` over scalar baseline on `seq_len = 1024..8192, head_dim = 64, 128`).
4. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel WHY streaming attention needs a running max-shift state, WHY RoPE commutes with additive bias yet breaks naive channel-wise quantizers on outlier keys, and WHY Hadamard-Rademacher spreading minimizes worst-case $\ell_\infty$ quantization error on low-coherence spaces — stopping cleanly at information-theoretic & geometric bedrock (monoid associativity of log-sum-exp, orthogonal group $SO(2)$ homomorphism, Kashin/incoherence uncertainty principle $\|x\|_2 / \sqrt{d} \le \|x\|_\infty \le \|x\|_2$). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (Apache-2.0), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4Q_FLASH_KV_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified online-softmax/RoPE/Hadamarized-KV error envelopes, C11 AVX-512 parity & speedups, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
