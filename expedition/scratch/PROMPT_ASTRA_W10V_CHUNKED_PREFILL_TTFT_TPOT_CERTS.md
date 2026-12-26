# Build & Self-Publish `Moissanite-Labs/chunked-prefill-ttft-tpot-certs` (Exact Sarathi/vLLM Chunked-Prefill Token-Budget Scheduling, TTFT vs TPOT Pareto Tradeoff, Decode Head-of-Line Blocking Obstruction, KV-Bandwidth Overhead & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/chunked-prefill-ttft-tpot-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/chunked-prefill-ttft-tpot-certs`.

## Mathematical & LLM-Serving Scheduling Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and serving-scheduler obstructions for **Chunked Prefill & Continuous Batching (Sarathi-Serve / vLLM / SGLang)**:
1. **Exact Chunked-Prefill Token-Budget, Linear-FLOP Piggybacking & Attention-KV Re-Read Overhead Certificates:**
   - Model a serving engine processing a long prefill prompt of length $P$ split into $C = \lceil P / B \rceil$ chunks of token budget $B$ (piggybacked with $D$ active decode requests per iteration, each generating $1$ token, total iteration token count $T = D + b_c \le B_{\max}$):
     - Certify **exact linear-projection FLOP & weight-read amortization**:
       - Total linear-layer tokens across all $C$ chunks $= \sum_{c=1}^C b_c = P$ (exact conservation of linear FLOPs: `0` linear-compute waste from chunking!),
       - Certify **exact arithmetic-intensity piggybacking lift**: unbatched decode ($D$ tokens alone) runs at memory-bound intensity $I_{\text{dec}} = D / b_w$, whereas chunked piggybacking raises linear-layer intensity to $I_{\text{piggy}} = (D + b_c) / b_w$ — eliminating decode stalls whenever $D + b_c \ge B_{\text{ridge}}$ (exact hardware compute-ridge budget)!
     - Certify **exact chunked-prefill KV-cache re-read overhead identity** (the fundamental algebraic cost of chunking!):
       - Chunk $c \in \{1, \dots, C\}$ (with equal chunk size $B$ so $P = C B$) attends over all prior prefix KV blocks $0 \dots cB - 1$, reading $(c - 1) B$ cached KV tokens from HBM!
       - Certify the exact **total quadratic KV re-read sum**:
         $$\text{KVReReadTokens}(P, B) = \sum_{c=1}^{C} (c - 1) B = \frac{C(C - 1)}{2} B = \frac{P(C - 1)}{2}$$
         (and exact general non-dividing formula $\sum_{c=1}^{C} b_c \sum_{j<c} b_j$ — verifying exact `0` residual vs unchunked $C = 1 \implies \text{KVReRead} = 0$, proving constructively that **over-chunking with tiny $B$ drives quadratic HBM KV re-reads $\Theta(P^2 / B)$!**).
2. **Exact Stall-Free Scheduling, TTFT vs TPOT Exact Closed Forms & Pareto Frontier Certificates:**
   - Under an exact rational Roofline iteration-time model $t_{\text{iter}}(T, K_{\text{read}}) = \max(T / F_{\text{tok}}, (W_{\text{bytes}} + K_{\text{read}} \cdot s_{\text{kv}}) / B_{\text{mem}})$:
     - Certify **exact unchunked prefill-prioritizing vs decode-prioritizing vs chunked-prefill schedules** on multi-request arrival traces:
       - Exact **Time-To-First-Token (TTFT)** for arriving prompts and **exact worst-case Time-Per-Output-Token (TPOT / ITL P100)** for co-running decode streams (`0` residual against independent event-by-event schedule replay!).
       - Certify **exact chunk-size Pareto dominance**: construct explicit workloads where choosing $B \approx B_{\text{ridge}}$ strictly slashes worst-case decode TPOT by **`>= 4×–16×`** compared to unchunked prefill (`B = P`) while incurring `< 15%` TTFT overhead and exact zero linear-layer idle waste!
3. **Exact Decode Head-of-Line Blocking Obstruction, Tiny-Chunk KV-Thrashing Obstruction & SLO Feasibility Bounds + Binary32 Drift:**
   - **Unchunked Prefill Decode-Stall (Head-of-Line Blocking) Obstruction:** For a single incoming long prompt of length $P$ arriving alongside active decode requests with strict inter-token latency SLO $\text{TPOT}_{\max}$, prove constructively in exact $\mathbb{Q}$ that ANY unchunked prefill scheduler ($B = P$) with $P / F_{\text{tok}} > \text{TPOT}_{\max}$ **provably violates the decode SLO** on every co-running decode stream (exact generation-stall duration $= t_{\text{prefill}}(P) > \text{TPOT}_{\max}$!), whereas chunked prefill with $B \le \lfloor F_{\text{tok}} \cdot \text{TPOT}_{\max} \rfloor - D$ satisfies the decode SLO with **exact `0` violations**!
   - **Over-Chunking KV-Re-Read Thrashing Obstruction:** Prove constructively in exact $\mathbb{Q}$ that shrinking chunk budget $B$ below the KV-re-read crossover threshold $B_{\min}$ causes total KV re-read latency $\frac{P(P/B - 1)}{2} \frac{s_{\text{kv}}}{B_{\text{mem}}}$ to exceed the full prefill compute time, strictly **worsening BOTH TTFT and total cluster throughput**!
   - **Impossible Dual-SLO Obstruction (Infeasible TTFT + TPOT Pair):** Certify exact simultaneous lower bounds on $(\text{TTFT}, \text{TPOT})$ via exact capacity conservation proving constructively that no chunk size $B \in [1, P]$ can simultaneously satisfy an over-tight $(\text{TTFT}_{\max}, \text{TPOT}_{\max})$ pair!
   - Exhibit explicit **binary32 cumulative-timestamp / SLO-boundary drift witnesses** (where float32 summation of small iteration times `t_iter` misses an exact SLO deadline boundary by rounding while exact $\mathbb{Q}$ classifies feasibility cleanly!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched chunked-prefill linear-token conservation, KV re-read sum $\sum_{c=1}^C (c-1)B = C(C-1)B/2$, and Roofline iteration latency `max(compute, memory)` evaluation (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched TTFT / worst-case TPOT SLO compliance & dual-SLO infeasibility checking across workload grids (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/chunked-prefill-ttft-tpot-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/chunked-prefill-ttft-tpot-certs` (`gh repo create Moissanite-Labs/chunked-prefill-ttft-tpot-certs --public --description "Exact rational chunked-prefill token-budget scheduling, KV re-read overhead, TTFT vs TPOT Pareto frontier, decode head-of-line blocking obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10V_CHUNKED_PREFILL_TTFT_TPOT_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
