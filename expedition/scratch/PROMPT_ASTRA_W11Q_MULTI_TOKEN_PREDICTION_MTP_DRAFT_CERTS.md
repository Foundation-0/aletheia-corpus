# Build & Self-Publish `Moissanite-Labs/multi-token-prediction-mtp-draft-certs` (Exact Multi-Token Prediction k-Step Self-Speculative Acceptance Algebra, Geometric Speedup & Overhead Crossover, Independence vs Markov Correlation Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/multi-token-prediction-mtp-draft-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/multi-token-prediction-mtp-draft-certs`.

## Mathematical & Inference-Systems Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` probabilistic-algebraic certificates and correlation/overhead obstructions for **Multi-Token Prediction (MTP) Training & Self-Speculative $k$-Step Verification Decoding**:
1. **Exact $k$-Step MTP Expected Accepted Tokens, Exact Rejection-Sampling Distribution Invariance & Depth Scaling:**
   - Given $k$ MTP draft heads producing exact rational step-acceptance probabilities $(\alpha_1, \dots, \alpha_k) \in (\mathbb{Q} \cap [0, 1])^k$ under a single target verification pass (which always emits at least `1` guaranteed bonus/corrected token even if draft `1` is rejected!):
     - Certify the **exact expected tokens emitted per verify step** for heterogeneous independent acceptance rates:
       $$\mathbb{E}[\tau] = 1 + \sum_{j=1}^{k} \prod_{i=1}^{j} \alpha_i$$
       AND for uniform rate $\alpha \in \mathbb{Q} \cap [0, 1)$: exact closed-form geometric identity
       $$\mathbb{E}[\tau] = \frac{1 - \alpha^{k+1}}{1 - \alpha} \quad (\text{and } \mathbb{E}[\tau] = k + 1 \text{ when } \alpha = 1!)$$
       with **`0` rational residual** between explicit prefix-probability expectation $\sum_{m=0}^{k} (m+1) P(\text{accept exactly } m)$ and the prefix-product survival sum across exhaustive rational grids!
     - Certify **exact lossless rejection-sampling marginal preservation**: for ANY draft distribution $q \in \Delta(\mathbb{Q}^V)$ and target distribution $p \in \Delta(\mathbb{Q}^V)$, accept token $x \sim q$ with probability $\min(1, p(x)/q(x))$ and upon rejection sample from the exact residual distribution $r(x) = \frac{\max(0, p(x) - q(x))}{\sum_y \max(0, p(y) - q(y))}$; prove identically in exact `Fraction` arithmetic that
       $$P_{\mathrm{out}}(x) = q(x)\min\!\left(1, \frac{p(x)}{q(x)}\right) + \left(1 - \sum_y \min(p(y), q(y))\right) r(x) = p(x)$$
       for **every** vocabulary token $x$ (`0` total-variation residual!) AND that exact acceptance rate equals $1 - \mathrm{TV}(p, q) = \sum_x \min(p(x), q(x))$!
2. **Exact MTP Memory-Bandwidth & Compute-Roofline Speedup vs Draft-Head Overhead Crossover:**
   - Model exact per-step latency $T_{\mathrm{verify}}(k) = T_0 (1 + c_{\mathrm{head}} k + c_{\mathrm{kv}} k)$ (where $c_{\mathrm{head}} \in \mathbb{Q}_{>0}$ is exact MTP head weight-read / compute overhead fraction and $c_{\mathrm{kv}}$ is extra KV-verify fraction):
     - Certify exact net throughput speedup $S(k, \alpha) = \frac{\mathbb{E}[\tau(k, \alpha)]}{1 + (c_{\mathrm{head}} + c_{\mathrm{kv}}) k} \in \mathbb{Q}$!
     - Certify the **exact discrete optimal draft depth $k^*(\alpha, c)$** via exact forward-difference marginal inequality $\Delta S(k) > 0 \iff \alpha^{k+1}(1 + c k) > c \, \frac{1 - \alpha^{k+1}}{1 - \alpha}$: prove constructively that adding an extra MTP head $k \to k+1$ **strictly degrades throughput** once marginal acceptance $\alpha^{k+1}$ falls below the exact rational overhead break-even threshold!
     - Certify exact **MTP training memory peak reduction** (sequential head-by-head cross-entropy gradient accumulation vs materializing $k$ simultaneous `B × S × V` logit tensors: exact $k\times$ peak logit-VRAM reduction with `0` mathematical gradient difference!).
3. **Exact Independent-Acceptance Bias Obstruction (Markov / Correlated Chain), Greedy-Argmax Distribution-Shift Obstruction & Binary32 Residual-Sum Drift:**
   - **Markov Correlated-Acceptance Obstruction:** Construct exact two-state Markov chains of draft/target agreement where marginal acceptance at step 1 and step 2 equal $\alpha_1, \alpha_2$, yet joint survival $P(A_1 \cap A_2) \ne \alpha_1 \alpha_2$ (positively correlated easy spans vs negatively correlated drift!): certify exact rational bias $\mathbb{E}[\tau_{\mathrm{true}}] - \mathbb{E}[\tau_{\mathrm{indep}}] = \operatorname{Cov}(\mathbf{1}_{A_1}, \mathbf{1}_{A_2}) \ne 0$, falsifying naive i.i.d. geometric speedup formulas on structured text!
   - **Naive Uncorrected Rejection-Resampling Obstruction:** Prove constructively that resampling from $p$ directly upon rejection (instead of the exact residual $\mathrm{norm}(\max(0, p - q))$) strictly distorts the output marginal away from $p$ whenever $p \ne q$ (`TV > 0` exact witness!), violating lossless speculative equivalence!
   - Exhibit explicit **binary32 residual-normalization witnesses** where $p(x) - q(x) \approx 10^{-8}$ cancels to `0.0f` or goes slightly negative in `float32`, causing `0/0 = NaN` or negative rejection probabilities in naive implementations while exact rational arithmetic stays strictly valid in $[0, 1]$!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact integer/cross-multiplied batched MTP expected-token survival sums, exact optimal depth $k^*$ break-even inequalities, and rejection-sampling exact marginal preservation $\sum \min(p_i, q_i) + \sum \max(0, p_i - q_i) == D$ (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Markov-vs-independent covariance bias checks and net throughput speedup comparisons (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/multi-token-prediction-mtp-draft-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/multi-token-prediction-mtp-draft-certs` (`gh repo create Moissanite-Labs/multi-token-prediction-mtp-draft-certs --public --description "Exact rational Multi-Token Prediction k-step self-speculative acceptance algebra, lossless rejection-sampling invariance, optimal draft depth, Markov bias obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W11Q_MULTI_TOKEN_PREDICTION_MTP_DRAFT_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
