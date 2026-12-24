# Brand-New Public Repository Task: `Moissanite-Labs/kv-compression-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6i-kv-compression-certs`
(target GitHub repo: `Moissanite-Labs/kv-compression-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Multi-Head Latent Attention (MLA) algebraic weight absorption, exact Eckart–Young low-rank KV compression bounds, affine/rotated KV quantization error identities, and bit-exact absorbed-KV attention execution**:
1. **Exact-$\mathbb{Q}$ MLA Algebraic Weight-Absorption & Value-Output Fusion Certificates:**
   - Certify exact rational equivalence between expanded multi-head attention and compressed latent attention:
     1. Key absorption: $(h_q W_Q)(c_t W_{UK})^\top = h_q (W_Q W_{UK}^\top) c_t^\top$ with zero residual over $\mathbb{Q}$ across multi-head blocks and arbitrary latent rank $r \ll H d_h$,
     2. Value-output absorption: $(\sum_t \alpha_t (c_t W_{UV})) W_O = (\sum_t \alpha_t c_t) (W_{UV} W_O)$ with exact compression-ratio accounting ($r / (2 H d_h)$ cache footprint reduction!),
     3. Exact **Decoupled-RoPE Boundary Obstruction**: certify explicitly why naive absorption **breaks** when a position-dependent rotation $R_m$ sits between $W_Q$ and $W_{UK}^\top$ ($R_m W_{UK}^\top \neq W_{UK}^\top R_m$ for non-commuting $W_{UK}$), and certify how **decoupled RoPE** (splitting latent content head $c_t$ + small unabsorbed positional key $k_t^R$) restores exact equivalence!
2. **Exact-$\mathbb{Q}$ Low-Rank KV Cache Projection & Gram-Spectrum Compression Certificates:**
   - For exact rational factorizations $K = U \Sigma V^\top$ (with orthogonal rational $U, V$ via Pythagorean/Cayley constructions!), certify exact Eckart–Young Frobenius-norm truncation error $\|K - K_r\|_F^2 = \sum_{i > r} \sigma_i^2$, exact energy-capture ratio, and exact attention-logit perturbation bound $|\langle q, k_t - \hat{k}_t \rangle|^2 \le \|q\|_2^2 \|k_t - \hat{k}_t\|_2^2$ (Cauchy–Schwarz exact equality witness + strict inequality controls!).
   - Certify exact **grouped-query / per-channel outlier-stripped KV quantization** (quantizing $k_t - \mu_k$ after exact mean-channel centering reduces squared error strictly by $\| \mu_k \|_2^2$ orthogonality identity $\sum_t \|k_t - \hat{k}_t\|^2$ vs uncentered rounding!).
3. **Floating-Point Failure Contrasts (Absorption Associativity & Uncentered `bf16` KV Collapse):**
   - Construct explicit ill-conditioned projection / outlier-channel KV caches where `binary32`/`bf16` expanded vs absorbed attention diverges measurably (breaking rank-equivalence) or where uncentered `int4`/`bf16` KV quantization suffers massive relative logit error, contrasted against exact-$\mathbb{Q}$ absorbed & centered certificates.
4. **Bit-Exact C11/SIMD Fused Absorbed-MLA & Packed INT4/INT2 KV-Cache Score Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact integer (`int8`/`int4`-packed latent cache with `int32`/`int64` block-scaled accumulation) absorbed-MLA query-latent dot-product kernel $s_t = \langle \tilde{q}, c_t \rangle$ in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied sequence lengths (`L = 128..16,384`) and latent dimensions (including non-SIMD-multiple edge sizes), and benchmark throughput (`Mtokens/s`, `GB/s`, speedup vs Python & scalar C11) plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-commuting coupled-RoPE naive absorption failure, non-orthogonal fake SVD factor, Cauchy–Schwarz bound forgery, uncentered outlier-channel quantization failure).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, MLA-absorption/decoupled-RoPE/centering/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6I_KV_COMPRESSION_CERTS_DEC11.md`
