# Build & Self-Publish `Moissanite-Labs/softmax-cross-entropy-loss-certs` (Exact Log-Sum-Exp Hessian PSD, Chunked Vocabulary Cut-Cross-Entropy, Microbatch Token-Mask Bias Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/softmax-cross-entropy-loss-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/softmax-cross-entropy-loss-certs`.

## Mathematical & ML Training Systems Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and formal obstructions for **softmax cross-entropy loss, chunked/fused vocabulary cross-entropy (Cut-Cross-Entropy / Liger-style), and masked token-loss reduction**:
1. **Exact Log-Sum-Exp Softmax Conservation, Hessian PSD & Shift-Invariance Certificates:**
   - Over exact positive rational exponential weights $w_i = b^{z_i} \in \mathbb{Q}_{>0}$ (dyadic/rational base $b \in \{2, 3/2, \dots\}$, integer logits $z_i \in \mathbb{Z}$) with exact probabilities $p_i = w_i / \sum_j w_j \in \mathbb{Q}$:
     - Certify exact **gradient sum-to-zero conservation** $\sum_i (p_i - y_i) = 0$ for any normalized target distribution $y$ ($\sum y_i = 1$, including one-hot and label-smoothed targets!),
     - Certify exact **logit-shift invariance** ($z \mapsto z + c\mathbf{1}$ leaves $p$, $p - y$, and exact base-$b$ loss identically unchanged with `0` rational residual!),
     - Certify exact **Fisher / Softmax Hessian** $H = \operatorname{diag}(p) - p p^\top$: prove exact symmetry, exact nullvector $H \mathbf{1} = 0$, exact **quadratic-form non-negativity** $v^\top H v = \sum_i p_i v_i^2 - (\sum_i p_i v_i)^2 = \sum_i p_i (v_i - \bar{v}_p)^2 \ge 0$ (strictly positive for every $v \notin \operatorname{span}(\mathbf{1})$ when $p > 0$, certifying exact rank $V - 1$ and convexity of log-sum-exp!),
     - Certify exact **Brier proper-scoring-rule strictness** ($\sum_i (q_i - y_i)^2 - \sum_i (p_i - y_i)^2$ expectation identity) and exact **label-smoothing irreducible gradient/loss bounds**!
2. **Exact Chunked / Tiled Vocabulary Cross-Entropy Equivalence (Cut-Cross-Entropy Exactness):**
   - Partition vocabulary $V$ into arbitrary unequal chunks $C_1 \sqcup \dots \sqcup C_M$ (including prime/non-power-of-two chunk sizes!):
     - Certify exact zero-residual equivalence between full materialized vocabulary softmax+gradient and two-pass streaming chunked log-sum-exp reduction (`max` + rescaled partition sum $Z$ + chunked gradient $(p_i - y_i)$ without ever materializing the full $B \times V$ probability matrix!), across arbitrary merge orders!
3. **Exact Masked Microbatch Gradient-Accumulation Bias & Binary16/BFloat16 Overflow Obstructions:**
   - **Token-Mask Averaging Bias Obstruction (Real-World LLM Training Bug!):** Construct explicit rational multi-microbatch datasets with unequal non-ignored (`ignore_index = -100`) token counts $(n_1, n_2, \dots, n_K)$ and prove constructively that **mean-of-microbatch-means** $\frac{1}{K} \sum_k \frac{1}{n_k} \sum_{t \in B_k} g_t$ differs strictly from the **true global token-weighted gradient** $\frac{1}{\sum_k n_k} \sum_k \sum_{t \in B_k} g_t$ (exact nonzero bias vector!), whereas exact global-token-count denominator scaling achieves `0` residual!
   - **All-Ignored Microbatch `0/0 -> NaN` & Binary16/BFloat16 Overflow/Underflow Obstructions:** Exhibit explicit binary16/bfloat16 unshifted `exp(z)` overflow (`inf/inf = NaN`), naive `log(0) = -inf` when `exp(z_target - max)` underflows to `0` in fp16/bf16 (cured by fused `max + log(sum exp) - z_target`!), and exact `0/0` NaN when all tokens in a microbatch are masked!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled chunked vocabulary max-logit extraction, dyadic-weight partition accumulation, and target-masked gradient accumulation (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched token-masked microbatch reduction verifying exact agreement between full-batch and multi-microbatch token-weighted accumulation (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/softmax-cross-entropy-loss-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/softmax-cross-entropy-loss-certs` (`gh repo create Moissanite-Labs/softmax-cross-entropy-loss-certs --public --description "Exact rational, chunked Cut-Cross-Entropy, microbatch mask-bias obstruction, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8N_SOFTMAX_CROSS_ENTROPY_LOSS_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
