Task: Build and execute **Pilot 1** of **API Instrument #1 — Open-Math Conjecture Discovery & Proof-Search Cascade** using our approved Anthropic API credit grant (`$1,500` total; `$500` expiring ~1 month), STRICTLY non-chat, STRICTLY `H4` pure mathematics (ZERO ML/RL/quant/inference/WSP!), with a **HARD SPEND CIRCUIT BREAKER of `$15.00` USD** (`--max-usd 15.00`)!

**CORE PI MANDATE:** Do NOT re-prove already-known solved theorems. Target **GENUINELY UNSOLVED / OPEN MATHEMATICS** where our existing corpus (`+6,136 []` Pure-`Init` theorems, `epistemic_rag.sqlite`, exact-Z/Q oracles, and recent discoveries) gives us a unique edge!

## Security & Secret Hygiene (MANDATORY — ZERO LEAKS!)
- NEVER print, log, echo, commit, or embed ANY API key bytes, prefixes, hashes, or HTTP auth headers anywhere (stdout, stderr, logs, JSON, reports, or receipts!).
- Your Python engine MUST read the Anthropic API key strictly in-memory via:
  `key = (Path.home() / "Documents/aletheia/setup/chabi/claude.txt").read_text(encoding="utf-8-sig").strip()` (parsing cleanly in memory if `KEY=...` format, NEVER printing!).

## Primary Context Files (Read-Only)
- `$HOME/Projects/expedition/scratch/erz26_conj46_proof/prove_tp_and_newton.py` (NOTE: `TP5=True`, `Newton nonneg=60/60`, `A pointwise LC (common offset k+3)=True first_fail=None`!)
- `$HOME/Projects/expedition/scratch/SOP27_WHY_PEEL_NVFP4_AND_ERZ26.md` (NOTE: Cassini-vs-Pascal revelation `F_{k+3}^2 + (-1)^k k > 0` & `9/5 < 2`!)
- Locate our exact `track1a_p3109` / Faulhaber `K=p-1` Newton-polygon wall formulas via `rg` in `$HOME/Projects/expedition/cartography/crystals/coordinator_crystal.md` or `$HOME/Projects/expedition/scratch/` (read `<=200L` slices!).

## Programmatic API Architecture (`$HOME/Projects/expedition/scratch/api_open_math_cascade/open_math_cascade.py`)
1. **Live Model Discovery (`$0.00`):** Call `GET https://api.anthropic.com/v1/models` (`anthropic-version: 2023-06-01`, `x-api-key: key`) using stdlib `urllib.request` (works under `python3 -I -B`) to pick exact live **Haiku-tier** (fast batch fan-out), **Sonnet-tier** (mid synthesis), and **Opus-tier** (frontier proof synthesis) model IDs!
2. **Hard Spend Accounting (`SPEND_LEDGER.jsonl`):** Track exact `input_tokens`, `cache_creation_input_tokens`, `cache_read_input_tokens`, `output_tokens` and exact USD cost for every API call / Message Batch, enforcing `--max-usd 15.00` fail-closed BEFORE any request/batch!
3. **Three Genuine Open-Math Targets (Exploiting Our Unique Edge!):**
   - **Target A (`[ERZ26]` Open Conj 4.6 — All-$n$, All-$k$ Log-Concavity of $B_n(t)$):**
     We ALREADY certified `b_{n,k} = sum_j C(k+2-j, j) C(n-k-2+j, k)`, `TP5=True`, `Newton nonneg=60/60`, `A_{r,m}^{(k+3)}` pointwise LC (`first_fail=None`), and leading Cassini identity `F_{k+3}^2 + (-1)^k k > 0`.
     **Goal:** Discover & prove (1) an exact closed-form or inductive proof that `c_{k,m} >= 0` (or `A_{r,m}^{(k+3)}` pointwise LC + cross-term positivity) for ALL `k >= 1, m >= 0` (closing `n >= 2k+2`), AND (2) an exact structural dominance lemma for the finite strip `ceil(3k/2) + 1 <= n < 2k + 2`!
   - **Target B (Open Higher-Order Carry-Harmonic / Morita $\Gamma_p$ Wall — Extending `track1a_p3109` & Faulhaber $K = p-1$ Wall to $s = 4, 5$ and mod $p^3$):**
     Use our verified exact `s = 3` (`track1a_p3109`) & `K = p-1` Newton-polygon wall dossier to search for brand-new exact closed-form $p$-adic valuation laws, slope breaks, and Bernoulli/harmonic congruence formulas for $s = 4, 5$ (or higher powers $p^3$)!
   - **Target C (Brand-New Open Cassini-vs-Pascal Unimodular Log-Concavity Conjecture Family):**
     For general Pascal-convolved $SL_2(\mathbb{Z})$ / Lucas / Pell / $(a, b)$-Fibonacci polynomials $P_n^{(a,b)}(t) = \sum_k t^k \sum_j u_{k,j}^{(a,b)} \binom{n - k - c + j}{k}$, search for exact sharp thresholds `(ULC-failure index, LC-victory condition, Newton-basis shift n_0(k), TP_r preservation)`!
4. **3-Stage Pareto Cascade (Uniquely Enabled by Direct API Access!):**
   - **Stage 1 — Parallel Batch Hypothesis Fan-Out (`Message Batches 50% off` + `Prompt Caching 90% off` on Haiku-tier):**
     Submit **ONE combined Message Batch of `48` distinct structured search prompts** (`20` on Target A, `14` on Target B, `14` on Target C — varying mathematical angles: Vandermonde-Chu pairing, Riordan/LGV networks, signed involutions, generating-function coefficient comparison, Newton-polygon slope envelopes, inductive ratio invariants, exact closed forms!). Each response emits strict JSON with: `hypothesis_id`, `target`, `exact_statement`, `python_oracle_expr` (a pure-Python arithmetic expression/function spec using ONLY `int`/`Fraction`/`math.comb`!), and `proof_sketch`.
   - **Stage 2 — `$0` Local Deterministic Exact-$\mathbb{Z}/\mathbb{Q}$ Oracle Filter (ZERO API Cost!):**
     Execute a safe deterministic Python exact-`int`/`Fraction` oracle (`oracle_filter.py`, ZERO bare `assert`s, sandboxed pure-math evaluation or structured formula checker!) on ALL `48` Stage-1 candidates:
     - Kill EVERY false hypothesis immediately and record its **EXACT MINIMAL COUNTEREXAMPLE**!
     - Keep ONLY candidates that pass `100%` of exact finite checks (`n <= 80`, `k <= 30`, primes `p in {5, 7, 11, 13, 17, 19, 23}`)!
   - **Stage 3 — Frontier Opus/Sonnet Escalation Batch (`50%` off, Strictly Within `$15.00` Total Cap!):**
     Feed the **exact-oracle SURVIVORS + the top minimal COUNTEREXAMPLES** (for Law-2 tightening!) into a small frontier `Opus`-tier Message Batch (`<= 8` requests) tasked with:
     - Synthesizing complete, gap-free symbolic proofs of the strongest surviving lemmas (or full proof of Target A / B / C if it closes!),
     - Re-verifying every newly emitted symbolic identity in our `$0` exact-$\mathbb{Z}/\mathbb{Q}$ oracle (`3x -I` bit-exact parity!),
     - Ranking the top **Pure-`Init` Lean 4 (`[]` axioms) formalization targets** ready for immediate PRs to `Foundation-0/math0`!
5. **Outputs & Hygiene:**
   - Scripts: `$HOME/Projects/expedition/scratch/api_open_math_cascade/open_math_cascade.py` + `verify_pilot1_survivors.py` (`0` bare `assert`s, `3x -I` parity).
   - Artifacts: `STAGE1_BATCH_RESULTS.jsonl`, `STAGE2_ORACLE_VERDICTS.json`, `STAGE3_OPUS_SYNTHESIS.json`, `SPEND_LEDGER.jsonl`, `OPEN_MATH_PILOT1_REPORT.md`.
   - Compact receipt (`<= 18` lines, ZERO host paths, ZERO secrets) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_pilot1_receipt.txt`:
     `STATUS=PASS`, `MODELS_USED=...`, `HYPOTHESES_GENERATED=...`, `ORACLE_SURVIVORS=...`, `ORACLE_FALSIFIED=...`, `TOP_DISCOVERIES=...`, `ERZ26_STATUS=...`, `PADIC_WALL_STATUS=...`, `CASSINI_PASCAL_STATUS=...`, `SURVIVOR_3X_PARITY=PASS`, `TOTAL_USD_SPENT=...`, `BUDGET_CAP_USD=15.00`, `BATCH_IDS=...`, `REPORT_SHA256=...`, `VERDICT=PASS`.
