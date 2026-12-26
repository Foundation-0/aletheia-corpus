# Build & Self-Publish `Moissanite-Labs/beam-search-decoding-certs` (Exact Autoregressive Decoding, Top-k/Top-p Nucleus Truncation, Length-Penalty Rank Inversions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/beam-search-decoding-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/beam-search-decoding-certs`.

## Mathematical & Inference Systems Core (Zero-Shared-Code Exact Rational Certificates + Decoding Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and formal obstructions for **LLM decoding algorithms (greedy, beam search, top-$k$, top-$p$ nucleus, min-$p$, temperature, and repetition penalties)**:
1. **Exact Beam Search Suboptimality & Length-Penalty Rank-Inversion Certificates:**
   - Certify exact rational prefix-log-probability accumulation (using exact integer-scaled rational log-probabilities / exact product probabilities in $\mathbb{Q}$!) proving:
     - **Exact greedy-vs-beam non-optimality witnesses**: minimal vocabulary/depth trees where beam width $B = 1$ (greedy) misses the global MAP sequence while $B = 2$ finds it, and where $B = 2$ misses the global MAP sequence found by $B = 3$!
     - **Exact non-monotonicity obstruction of Google-NMT length normalization** $S(y) = \frac{\log P(y)}{((5 + |y|)/6)^\alpha}$ ($\alpha > 0$): prove with exact rational witnesses that pruning by length-normalized score mid-search violates Bellman optimal substructure and causes **beam-width degradation** (increasing $B$ can strictly *lower* the returned final score unless raw log-prob pruning is separated from completed-hypothesis scoring!).
     - **Exact early-stopping admissibility theorem**: certify exact sufficient condition under which the best finished beam cannot be beaten by any open prefix (since every step adds $\log p \le 0$!).
2. **Exact Top-$k$, Top-$p$ (Nucleus) & Min-$p$ Truncation Conservation & Tie-Breaking Obstructions:**
   - Over exact rational probability distributions $p \in \mathbb{Q}^V_{\ge 0}, \sum p_i = 1$:
     - Certify exact support selection, mass conservation ($\sum_{i \in S} \tilde{p}_i = 1$), exact **total-variation truncation error identity** $\mathrm{TV}(p, \tilde{p}) = 1 - \sum_{i \in S} p_i$, and exact **min-$p$ scale-invariance** ($\{i : p_i \ge \tau \max_j p_j\}$ is strictly invariant under arbitrary uniform logit shifts and positive mass renormalization!).
     - Construct exact **permutation / sort-stability tie-breaking obstructions**: when tied logits sit on the top-$k$ or top-$p$ boundary, unstable vs stable sorting changes the retained support and total mass — proving exact canonical index-order tie-breaking is required for bit-deterministic inference across hardware backends!
     - Construct exact **order-of-operations non-commutativity witnesses**: prove $\mathrm{TopK} \circ \mathrm{TopP} \neq \mathrm{TopP} \circ \mathrm{TopK}$ and $\mathrm{Temp}(\tau) \circ \mathrm{TopP} \neq \mathrm{TopP} \circ \mathrm{Temp}(\tau)$ with exact rational probability-divergence witnesses!
3. **Exact Repetition-Penalty Sign-Flip & Binary32 Cumulative-Sum Truncation Obstructions:**
   - Certify the exact **negative-logit repetition-penalty bug** (dividing by $\theta > 1$ when $z_i > 0$ vs *multiplying* by $\theta$ when $z_i < 0$): prove with exact rational witnesses that naive division $z_i / \theta$ on negative logits *increases* probability of repeated tokens instead of suppressing them!
   - Construct explicit **binary32 / bfloat16 cumulative-sum (`cumsum`) boundary-flip witnesses** where top-$p$ nucleus filtering includes or drops the wrong tail token because float32/bf16 rounding crosses $p$ while exact $\mathbb{Q}$ lies strictly on the opposite side!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched logit masking, canonical sign-aware repetition-penalty application, min-$p$ threshold filtering, and prefix-sum boundary scanning (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched beam-expansion score matrix (`beam_scores[b] + token_logprobs[b, v]`) + exact canonical deterministic top-$k$ selection (**zero differing bits** across scalar, AVX2, and AVX-512F!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/beam-search-decoding-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/beam-search-decoding-certs` (`gh repo create Moissanite-Labs/beam-search-decoding-certs --public --description "Exact rational and AVX-512F certificates for beam search, top-k/top-p nucleus truncation, and deterministic LLM decoding"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8F_BEAM_SEARCH_DECODING_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
