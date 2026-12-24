# Build & Self-Publish `Moissanite-Labs/kv-cache-eviction-h2o-certs` (Exact Attention-Sink Necessity, Heavy-Hitter $L_\infty$ Eviction Error Bound, Sliding-Window vs H2O Optimality Gap & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/kv-cache-eviction-h2o-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/kv-cache-eviction-h2o-certs`.

## Mathematical & Inference Systems Core (Zero-Shared-Code Exact Rational Certificates + Eviction Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and formal obstructions for **KV-cache eviction algorithms (StreamingLLM attention sinks, H2O Heavy-Hitter Oracle, and sliding-window eviction)**:
1. **Exact Renormalized KV-Eviction $L_\infty$ Output Error Envelope:**
   - Given exact rational attention probabilities $p_1, \dots, p_T \ge 0$ ($\sum_{j=1}^T p_j = 1$) and value vectors $V_j \in \mathbb{Q}^d$, let $S \subset \{1, \dots, T\}$ be any retained KV subset with retained mass $\alpha_S = \sum_{j \in S} p_j > 0$ and evicted mass $\delta_S = 1 - \alpha_S$, and renormalized output $O_S = \frac{1}{\alpha_S} \sum_{j \in S} p_j V_j$.
   - Certify the exact **algebraic eviction-error decomposition**:
     $$O_S - O_{\mathrm{full}} = \delta_S \left(O_S - O_{\bar{S}}\right)$$
     where $O_{\bar{S}} = \frac{1}{\delta_S} \sum_{j \notin S} p_j V_j$ is the evicted-set centroid, yielding the **exact tight $L_\infty$ / $L_2$ error envelope**:
     $$\|O_S - O_{\mathrm{full}}\|_\infty \le \delta_S \cdot \operatorname{diam}_\infty(V) \le 2 \delta_S \|V\|_\infty$$
     with **exact tightness witnesses** achieving exact equality (`0` gap!) on antipodal values $V_j \in \{-M, +M\}$!
2. **Exact Attention-Sink Necessity & Sliding-Window Collapse Obstruction (StreamingLLM Theorem):**
   - Construct exact multi-step causal attention sequences where token $0$ acts as an **attention sink** ($\alpha_0 > 1/2$ across queries $t \gg W$):
     - Certify constructively that pure **sliding-window eviction** (keeping only the latest $W$ tokens $\{t-W+1, \dots, t\}$ and evicting token $0$) loses $> 50\%$ of probability mass, causing exact massive $O(1)$ output shift $\|O_{\mathrm{window}} - O_{\mathrm{full}}\|_\infty$,
     - Certify that **StreamingLLM (sink + recent window: $\{0\} \cup \{t-W+2, \dots, t\}$)** restores retained mass $\ge 1 - \varepsilon$ and cuts exact $L_\infty$ error by $>100\times$ at the **exact same KV budget $W$**!
3. **Exact Heavy-Hitter (H2O) Cumulative-Score Optimality vs Adversarial Non-Stationary Eviction Obstruction:**
   - Certify that on stationary heavy-hitter queries, retaining the top-$B$ tokens by exact cumulative attention score maximizes total retained mass across the trajectory (`0` optimality gap against exhaustive subset search!).
   - Construct an **explicit adversarial non-stationary needle-in-a-haystack obstruction**: a dormant early token with tiny early attention mass is evicted by greedy cumulative-H2O at step $t_1$, yet receives `> 90%` attention mass at a later retrieval query $t_2$ — proving greedy cumulative eviction has an irreducible worst-case retrieval error of `2 \|V\|_\infty` unless needle protection / full-budget pinning is used!
   - Exhibit explicit **binary16 / bfloat16 cumulative-score saturation & tie-break drift witnesses** where float16 sum of attention weights saturates or drops tiny tail weights (`1.0 + 2^-12 == 1.0`), altering the evicted KV index compared to exact $\mathbb{Q}$!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched cumulative Heavy-Hitter score accumulation + deterministic canonical tie-broken eviction victim selection (preserving pinned sink slots!) (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched kept-vs-evicted attention mass & cleared-denominator output residual evaluation (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/kv-cache-eviction-h2o-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/kv-cache-eviction-h2o-certs` (`gh repo create Moissanite-Labs/kv-cache-eviction-h2o-certs --public --description "Exact rational, attention-sink necessity, H2O eviction error-envelope, and AVX-512F KV-cache eviction certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9B_KV_CACHE_EVICTION_H2O_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
