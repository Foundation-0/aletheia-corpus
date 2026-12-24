# Frontier Strike 15 (Astra 6.3 Exact-Q + Live 5-Seed RTX 3080 GPU Discovery & PR Ship): Alpha-Equivalence / De Bruijn Recency-Indexed Layer-2 Tokenization (`T o Alpha_LRU o T`)

You are the Frontier Adversarial ML & Systems Verification Architect (`codex/gpt-6.3-astra --thinking high`, H4-clean — ZERO Claude!).

## The Two-Step Scientific Mystery We Just Exposed (`weft#518` -> `weft#523` -> THIS STRIKE!)
1. **Why Layer 1 (`Bytes -> Tokens`) works:** Bijective (`0` fiber bits) + high intra-word path determinism.
2. **Why naive Layer 2 (`T o T`, `Moissanite-Labs/weft#518`) failed:** Bijective (`0` fiber bits), but distinct identifiers shatter template frequency by `1 / K^2`, trapping CPython Layer-2 compression at **`0.9259`**.
3. **Why anonymous spatial quotient Layer 2 (`T o S_eps o T`, `Moissanite-Labs/weft#523`) failed on CPython:** Grouping tokens into anonymous syntactic classes shattered the compression wall (**`0.9259 -> 0.2710`**, `3.69x` compression, `0.6278` macro BPB!), **BUT** replacing `self`, `node`, `ctx` with anonymous `<VAR>` destroyed long-range co-reference identity, forcing the local fiber head to pay **`2.3723 BPB`** (`0.6278 + 2.3723 = 3.0001` vs Layer-1 `2.4393 BPB`)!

## The Brand-New Exact Operator: **Alpha-Equivalence / De Bruijn Recency-Indexed Bijective Quotient (`T o Alpha_LRU(K) o T`)**
Instead of mapping identifiers/open-class tokens to an *anonymous* class `<VAR>`, apply a **causal, 100% invertible (bijective!) Move-To-Front / LRU Recency-Indexing Transform `Alpha_LRU(K)`** to open-class tokens (tokens outside the top-`F` closed-class structural/keyword/punctuation tokens, e.g. `F = 64` or `128`, or syntax-role-typed caches!) BEFORE applying Layer-2 BPE temporal contraction (`T_2`):
- Maintain a causal LRU recency cache of the last `K` distinct open-class tokens seen so far (`K = 16`, `32`, or `64`, initialized empty at each document/chunk boundary):
  - **Cache HIT at recency rank `r in {0, ..., K-1}`:** Emit the closed-vocabulary pointer token **`<REC_r>`** and move that token to front (`rank 0`). **EXACT FIBER COST = `0` BITS!!** (The decoder deterministically recovers the exact original token from its causal LRU table!)
  - **Cache MISS (first introduction or evicted token):** Emit **`<MISS>`** into the canonical macro stream (moving the literal token to front of the LRU table), and emit the exact literal token identity into the **sparse miss-only fiber stream**!
- **Why this mathematically cures BOTH walls simultaneously:**
  1. **Zero fiber bits on every in-scope co-reference:** `def f(x): return x + 1` and `def g(y): return y + 1` BOTH become the **IDENTICAL** canonical macro stream `def <MISS>(<MISS>): return <REC_0> + 1` (paying literal fiber bits ONLY on the two `<MISS>` bindings, and **`0` fiber bits** on `<REC_0>`!).
  2. **Unlocks Layer-2 Temporal Contraction (`T_2`) WITHOUT losing identity:** Now Layer-2 BPE (`T_2`) merges recurring alpha-equivalent idioms (`def <MISS>(<MISS>):`, `return <REC_0>`, `if <REC_0> is None:`, `self.<REC_0> = <REC_1>`) across the ENTIRE codebase while remaining **100% LOSSLESSLY INVERTIBLE**!!

## Phase 1 — Exact-Q / Pure-Integer Theory & Round-Trip Bijection Verifier (`verify_alpha_lru_exact_q.py`)
Write a pure stdlib `fractions.Fraction` + `int` verifier (0 bare asserts, 0 floats, R4 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical SHA-256 + `>= 5` planted faults caught) proving:
1. **Exact Bijection / Zero-Bit Round-Trip Identity:** `decode(encode(seq)) == seq` on arbitrary token sequences, with exact bit conservation: total lossless bits = `macro_bits + sum_{t in MISS} fiber_bits(t)` (zero hidden bits, zero uncounted cache state!).
2. **Exact Alpha-Invariance Separation Theorem (exact `Fraction`):** On an exact `K`-identifier matched-scope grammar where every function binds `2` fresh identifiers out of `K` and reuses them `R` times:
   - Compute exact asymptotic bits/symbol and compression ratio for: (a) raw `L1` (`T`), (b) naive `T o T` (hits `1 - O(1/K^2)` compression wall), (c) anonymous spatial quotient `T o S o T` (pays `log2(K)` fiber bits on EVERY single reuse -> `+R log2(K)` penalty!), and (d) **`T o Alpha_LRU o T`** (pays `log2(K)` ONLY on the `2` bindings, **`0` fiber bits** on all `R` reuses, AND collapses all `K*(K-1)` alpha-equivalent templates into `1` exact Layer-2 super-symbol!).
3. **Exact Cache-Thrashing Phase Transition:** Prove the exact working-set threshold `W <= K` vs `W > K` (when active working set `W` exceeds LRU size `K`, hit rate drops and miss-fiber entropy resurges — giving an honest, sharp boundary of validity!).

## Phase 2 — Guarded Live 5-Seed RTX 3080 GPU Verification on REAL CPython + Alpha-Scope Grammar (STRICT K-06 HOST GUARD!)
Reuse the EXACT CPython corpus, splits, parameter budgets (`171k` and `1.51M` params), and 5 seeds (`17, 29, 43, 71, 101`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike14_deep_coarse_graining/round2_astra_gpu/` (`weft#523`) so results are 100% directly comparable!
Wrap GPU runs in `host_resource_guard.py --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 900` (`< 6.5 GiB` VRAM, real NVML telemetry, `torch.cuda.memory_allocated() == 0` at exit, post-run `nvidia-smi < 50 MiB`).

### Two Corpora (5 Seeds Each, Both `171k` and `1.51M` Parameter Budgets)
1. **Corpus 1 (Co-Referential Alpha-Scope Grammar):** Synthetic Python-like scoped grammar with `K = 64` identifiers, function/block bindings, and realistic multi-token variable reuse (`R = 3..6` reuses per binding).
2. **Corpus 2 (Real Held-Out CPython Source Code):** Identical corpus & split discipline as `weft#518` and `weft#523`!

### Six Mandatory Arms (Matched Total Parameter Budget & 100% Exact Lossless Total BPB Accounting!)
1. `l1_baseline`: Standard Layer-1 token Transformer (direct baseline).
2. `l2_supersymbol`: Naive `T o T` Layer-2 BPE (`weft#518`).
3. `l2_entropy_spike`: Entropy-spike Layer-2 baseline (`weft#518` / `weft#523` strongest L2 baseline: `2.3678 BPB` at 1.51M!).
4. `lhsq_anon_spatial`: Anonymous spatial quotient `T o S o T` (`weft#523` — confirms co-reference fiber explosion!).
5. `alpha_lru_only` (`Alpha_LRU(K)` WITHOUT Layer-2 BPE — isolates recency-pointer gain alone from Layer-2 super-symbol compression!).
6. **`alpha_lru_l2` (`T o Alpha_LRU(K) o T`):** Causal LRU recency transform (`F` closed-class fixed tokens + `K` recency pointers + `<MISS>` literal fiber head conditioned ONLY on causal context at `<MISS>` positions) + Layer-2 BPE on the canonicalized macro stream!
   - **CRITICAL FAIRNESS & LOSSLESSNESS AUDIT:**
     - Tune `(F, K)` ONLY on the training/validation calibration split (NEVER on the held-out test split!).
     - Verify **`decode(encode(test_bytes)) == test_bytes` BIT-FOR-BIT** before training!
     - Count EVERY SINGLE BIT: `total_lossless_BPB = (macro_nats + miss_fiber_nats + header_bits) / (original_test_bytes * ln(2))`!
     - Also include a **`recency_shuffled_null`** sanity check (or report cache hit-rate, miss-rate, and Layer-2 compression ratio `Z_macro / L1` transparently!).

### Preregistered Kill Gates (Report Strictly & Honestly — Zero Post-Hoc Tuning!)
- **Gate A (Compression + Co-Reference Hit Rate):** On CPython, `alpha_lru_l2` achieves Layer-2 macro compression `Z_macro / L1 <= 0.72` (breaking `weft#518`'s `0.9259` wall!) AND open-class LRU cache hit rate `>= 50%` (eliminating `>= 50%` of fiber emissions!).
- **Gate B (Total Lossless BPB Win — 5-Seed Paired Test `p < 0.01`):**
  - On **Corpus 1 (Alpha-Scope Grammar):** `alpha_lru_l2` beats `l1_baseline`, `l2_supersymbol`, `l2_entropy_spike`, AND `lhsq_anon_spatial` by `>= 0.05 BPB`!
  - On **Corpus 2 (Real CPython):** `alpha_lru_l2` beats `l1_baseline` (`2.7328` / `2.4393`) AND `l2_supersymbol` AND `lhsq_anon_spatial` — AND honestly report head-to-head vs `l2_entropy_spike` (`2.6840` / `2.3678`) and vs `alpha_lru_only` (whether Layer-2 BPE adds real lossless BPB on top of `Alpha_LRU` alone, OR whether `Alpha_LRU` alone gets the win while `T_2` dilutes the vocab!).
- **Honest Falsification Discipline:** Whether `alpha_lru_l2` SHATTERS `l1_baseline` & `l2_entropy_spike` on CPython OR only wins on Alpha-Scope Grammar / `alpha_lru_only`, report the exact numbers honestly with zero cherry-picking!

## Phase 3 — Ship Clean Verified PR to `Moissanite-Labs/weft` (AND Update `Moissanite-Labs/quant#140`!)
- Clone `Moissanite-Labs/weft` cleanly into `/tmp/wt_strike15_alpha_lru_gpu` off `origin/main` (branch `feat/alpha-lru-layer2-tokenization`, folder **`tools/alpha-lru-layer2/`** — NOT `experiments/`, so all 4 required `weft` CI checks pass!).
- Include plain-English first-principles `README.md`, `verify_alpha_lru_exact_q.py` (R4 3-mode verified), GPU benchmark script, `STAGE1_VERDICT.json`, NVML telemetry, and `SHA256SUMS` (`sha256sum -c` PASS!).
- Strict `apros` hygiene: ZERO em dashes (`—`), ZERO internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Strike *`, `Round *`, `DCG-*`, `Neon`, `Astra`, `Opus`), ZERO `/home/<user>` paths, ZERO secrets, `WEIGHTS=0`.
- Open PR on `Moissanite-Labs/weft` (verify `OPEN` + `MERGEABLE` + 4/4 CI checks), post update on `Moissanite-Labs/quant#140`, delete `/tmp/wt_strike15_alpha_lru_gpu`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike15_alpha_lru/SUMMARY_STRIKE15_GPU.md` (`<= 30` lines: Gate A/B honest verdicts, exact 5-seed mean±sd table for all 6 arms at both parameter budgets, cache hit rate & compression ratio, NVML receipt, PR URL, commit SHA).
