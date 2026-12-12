# Build & Self-Publish `Moissanite-Labs/grpo-dpo-preference-certs` (Exact DPO Log-Odds Partition Cancellation, Dr.GRPO vs GRPO Bias/NaN Obstructions, PPO Clip & Schulman $k_3$ KL + AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/grpo-dpo-preference-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/grpo-dpo-preference-certs`.

## Mathematical & Post-Training Systems Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and formal obstructions for **LLM post-training objectives (DPO, GRPO, Dr.GRPO, PPO, and KL estimators)**:
1. **Exact DPO Partition-Function Cancellation & Gradient Invariance Certificates:**
   - Given rational log-probabilities (or exact dyadic-base likelihood ratios) $\ell_\theta(y|x), \ell_{\mathrm{ref}}(y|x)$ and arbitrary prompt-dependent partition shifts $c(x) \in \mathbb{Q}$, certify exact cancellation of $c(x)$ in the implicit reward margin:
     $$\Delta r(x, y_w, y_l) = \beta \left[(\ell_\theta(y_w|x) - \ell_{\mathrm{ref}}(y_w|x)) - (\ell_\theta(y_l|x) - \ell_{\mathrm{ref}}(y_l|x))\right]$$
     and exact **reference-policy tie identity** ($\pi_\theta = \pi_{\mathrm{ref}} \implies \Delta r = 0$, symmetric gradient weight `1/2`!) plus exact **margin-swap antisymmetry** ($\Delta r(y_l, y_w) = -\Delta r(y_w, y_l)$!).
2. **Exact GRPO vs Dr.GRPO Advantage Conservation, Zero-Std Collapse & Length-Bias Obstructions:**
   - For completion groups of size $G \ge 2$ with rational rewards $r_1, \dots, r_G \in \mathbb{Q}$ and token lengths $L_1, \dots, L_G \in \mathbb{Z}_{>0}$:
     - Certify exact **mean-centered Dr.GRPO advantage zero-sum conservation** $\sum_{i=1}^G (r_i - \bar{r}) = 0$ and exact **squared-norm energy identity** $\sum_i (r_i - \bar{r})^2 = \sum_i r_i^2 - G \bar{r}^2 \ge 0$ (zero iff all $r_i$ are equal!).
     - **Zero-Std Collapse Obstruction (Standard GRPO):** Certify exact unanimous-group witnesses ($r_1 = \dots = r_G$, e.g. all pass or all fail) where standard GRPO's $\frac{r_i - \bar{r}}{\operatorname{std}(r)}$ hits exact `0/0 -> NaN` (and near-unanimous groups amplify tiny reward jitter $\delta$ into $O(1)$ gradient spikes!), whereas Dr.GRPO yields exact `0` gradient with zero denominator singularity!
     - **Length-Bias Obstruction (Standard GRPO `1/L_i` vs Dr.GRPO constant `1/L_max`):** Construct explicit rational group witnesses with unequal completion lengths $(L_1 < L_2)$ and symmetric rewards $(+1, -1)$ proving that per-response `1/L_i` averaging weights shorter wrong/correct tokens strictly higher than longer tokens (creating exact asymmetric total token gradient magnitude when $L_{\mathrm{wrong}} \neq L_{\mathrm{right}}$), whereas constant-denominator Dr.GRPO gives exact equal per-token weight across all completions!
3. **Exact PPO Clipped-Surrogate Bounds & Schulman $k_3$ Non-Negative KL Estimator Certificates:**
   - For exact rational importance ratios $r = \pi_\theta / \pi_{\mathrm{old}} \in \mathbb{Q}_{>0}$, clip radius $\varepsilon \in (0, 1) \cap \mathbb{Q}$, and advantage $A \in \mathbb{Q}$:
     - Certify exact pessimistic lower-bound property $L^{\mathrm{CLIP}}(r, A) = \min(r A, \operatorname{clip}(r, 1-\varepsilon, 1+\varepsilon) A) \le r A$ everywhere, exact active-clip regions ($A > 0 \land r > 1+\varepsilon$ or $A < 0 \land r < 1-\varepsilon$ yield exact `0` gradient w.r.t. $r$!), and exact **one-sided unclipped behavior** when $A > 0, r < 1-\varepsilon$ (moving *away* from the bad direction is NOT clipped!).
   - Certify exact rational **Schulman $k_3$ KL estimator** bounds using exact Padé/rational logarithm brackets (or exact dyadic-base $b=2$ / Padé rational upper/lower bounds): construct explicit witnesses proving naive **$k_1 = -\log r$ goes strictly negative** for $r > 1$ (causing negative sample-level KL penalties!), whereas **$k_3(r) = (r - 1) - \log r \ge 0$** strictly for all $r > 0$ (equality iff $r = 1$) via exact rational inequality $\log r \le r - 1$!
   - Exhibit explicit **binary32 / bfloat16 log-ratio overflow & `std(r) + eps` precision-drift obstructions**!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched Dr.GRPO group-centered advantage computation (`G * r_i - sum(r)`) & exact zero-sum invariant verification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` integer-scaled batched PPO clipped-surrogate objective & clip-indicator mask evaluation (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/grpo-dpo-preference-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/grpo-dpo-preference-certs` (`gh repo create Moissanite-Labs/grpo-dpo-preference-certs --public --description "Exact rational, Dr.GRPO/GRPO bias-obstruction, DPO invariance, PPO-clip, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8Q_GRPO_DPO_PREFERENCE_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
