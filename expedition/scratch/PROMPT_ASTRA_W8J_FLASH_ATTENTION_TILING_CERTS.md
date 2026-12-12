# Build & Self-Publish `Moissanite-Labs/flash-attention-tiling-certs` (Exact Online Tiled Attention Equivalence, FlashDecoding Associativity, Striped Ring-Attention Balance & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/flash-attention-tiling-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/flash-attention-tiling-certs`.

## Mathematical & Inference Systems Core (Zero-Shared-Code Exact Rational Certificates + Tiling/Precision Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and formal obstructions for **FlashAttention, FlashDecoding split-KV reductions, and Ring-Attention causal scheduling**:
1. **Exact Dense-vs-Tiled Online-Softmax Equivalence (`fractions.Fraction`):**
   - Over exact positive rational exponential weights $w_{ij} = b^{s_{ij}}$ (exact integer/dyadic base $b \in \{2, 3/2, \dots\}$ with rational scores $s_{ij} \in \mathbb{Z}$ so every $\exp$-analog weight is exact in $\mathbb{Q}$!), certify **exact zero-residual equivalence** between:
     - Full materialized $N \times N$ attention $O_i = \frac{\sum_j w_{ij} V_j}{\sum_j w_{ij}}$,
     - Streamed online-softmax tiled FlashAttention across arbitrary $(B_r, B_c)$ tile partitions (`B_c = 1, 2, 3, 4, 8` including non-dividing tail blocks!),
     - **FlashDecoding split-KV parallel tree merge** across arbitrary binary/k-ary merge trees (left-to-right, right-to-left, balanced tree!) using exact log-sum-exp state merge $(m, \ell, u) = (m_1, \ell_1, u_1) \oplus (m_2, \ell_2, u_2)$!
   - Certify exact **logit shift invariance** ($s_{ij} \mapsto s_{ij} + c_i$ leaves attention output $O_i$ identically unchanged!) and exact **value-row affine convex-hull preservation** ($\min_j V_{jk} \le O_{ik} \le \max_j V_{jk}$!).
2. **Exact Causal Mask Block-Skipping & Striped Ring-Attention Load-Balance Theorem:**
   - Certify exact triangle-work counts for causal self-attention across $P$ distributed ranks:
     - Prove constructively that **naive contiguous sequence partitioning** gives rank $r \in \{0, \dots, P-1\}$ exact causal attention work $W_{\mathrm{contig}}(r) = \frac{L}{P}\left(r \frac{L}{P} + \frac{L/P + 1}{2}\right)$, creating a sharp peak-to-mean work imbalance ratio $\frac{2P - 1}{P} \to 2\times$ (and max/min ratio $\approx 2P - 1$)!
     - Certify **exact zero-imbalance striped/folded Ring-Attention partitioning** (pairing chunk $r$ with chunk $2P - 1 - r$): every single rank $r \in \{0, \dots, P-1\}$ executes the **exact same number of causal query-key pairs** ($W_{\mathrm{striped}}(r) \equiv \text{const}$, `0` load imbalance across all $P$!) and produces **exact `0`-residual output** identical to full causal attention!
3. **Exact Softmax Overflow, All-Masked-Row `0/0 -> NaN` & Binary16/BFloat16 Outlier Cancellation Obstructions:**
   - Construct exact IEEE-754 **binary16** (`exp(12) = inf`) and **bfloat16** (`exp(89) = inf`) unshifted-softmax overflow witnesses (`inf / inf = NaN`) cured by max-subtraction!
   - Construct exact **all-masked query row** (sliding-window / document-boundary mask with 0 unmasked keys) `0/0 -> NaN` witnesses and exact **binary16 online-rescaling underflow/cancellation witnesses** where a late large logit $s_{\text{late}} \gg s_{\text{early}}$ flushes earlier block statistics cleanly while adversarial alternating signed values cancel in fp16 vs exact $\mathbb{Q}$!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled tiled $Q K^\top$ block score accumulation + causal-mask block-triangle skipping (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` dyadic-base tiled online-softmax state merge & weighted $V$-accumulation across arbitrary $B_c$ tile splits (**zero differing bits** across scalar, AVX2, and AVX-512F, and exact agreement with dense reference!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/flash-attention-tiling-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/flash-attention-tiling-certs` (`gh repo create Moissanite-Labs/flash-attention-tiling-certs --public --description "Exact rational, online-softmax tiling, striped Ring-Attention, and AVX-512F certificates for FlashAttention"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8J_FLASH_ATTENTION_TILING_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
