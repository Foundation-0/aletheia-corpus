# SOP-27 Why-Peel & Four-Test False-Bedrock Sieve: The Three-Axis Phase Diagram of Layer-2 Discrete Tokenization (`weft#518`, `weft#523`, `weft#524`)

## Trigger
Unexpected divergence in `strike15_alpha_lru/SUMMARY_STRIKE15_GPU.md` (`Moissanite-Labs/weft#524`, 4/4 CI PASS): `alpha_lru_l2` (`T o Alpha_LRU(K) o T`) crushed every baseline on Co-Referential Scoped Grammar (`0.3104` vs `0.3958` L1 and `0.3932` entropy-spike at 171k; `0.3145` vs `0.3788` L1 and `0.3542` entropy-spike at 1.51M, `p = 2.64e-6`, `5.95x` compression, `81.90%` cache hits), yet failed on real CPython (`3.0579` vs `2.4393` L1 and `2.3678` entropy-spike at 1.51M) despite `0.4400` macro compression and `-0.0602 BPB` improvement from Layer-2 merging over `alpha_lru_only`.

## Four-Test False-Bedrock Sieve (`T1`–`T4`)

### Layer 1 -> T1 (Prototype / Capacity / Bug Split)
- **Observation:** On CPython, training-only calibration selected `F = 16` fixed closed-class tokens and `K = 16` LRU recency slots. That forced structural tokens (indentation, punctuation, common keywords, subword pieces) into a 16-slot LRU cache alongside identifiers, causing severe **cache thrashing** (`35,519 / 154,384 = 23.01%` hit rate; `118,865` misses).
- **Split-head context loss:** Every cache miss was routed to a separate miss-recovery head paying `1.5423 BPB` at 1.51M (`1.7530 BPB` at 171k), whereas the macro stream alone cost `1.5156 BPB` (`1.5375` at 171k).
- **Verdict on T1:** Partially prototype-limited (`F=16, K=16` is far below real Python's working set of ~64–128 syntax tokens + ~64–256 active identifiers per file), NOT purely a mathematical impossibility on CPython — **HOWEVER**, even with larger `(F, K)`, any discrete hard-miss split still faces a fundamental information-theoretic trade-off (analyzed in T2–T4).

### Layer 2 -> T2 (Basis / Metric / Representation Swap)
Comparing ALL THREE empirical PRs (360+ guarded RTX 3080 fits across identical splits and matched parameter budgets `171k` and `1.51M`):
1. **Bijective Pure Temporal `T o T` (`weft#518`):** Zero fiber cost, but distinct open-class tokens shatter pair frequencies by `1/K^2`, trapping CPython compression at `0.9259` (`l2_supersymbol`: `2.4747` vs L1 `2.4393` at 1.51M).
2. **Non-Bijective Anonymous Spatial `T o S_eps o T` (`weft#523`):** Shatters compression (`0.2710`, `3.69x`, macro `0.6278 BPB`), and beats L1 on i.i.d.-within-class grammar (`1.0416` vs `1.0669`), **but** anonymous `<VAR>` erases long-range co-reference identity, exploding local fiber cost to `2.3723 BPB` (`3.0001` total).
3. **Bijective Recency-Indexed `T o Alpha_LRU(K) o T` (`weft#524`):** Preserves co-reference (`0` fiber bits on hits) and wins massively whenever active working set `W <= K` (Grammar: `81.90%` hits, `0.1680` compression, **`0.3104` vs `0.3958` L1**). When `W > K` (CPython at `F=16, K=16`: `23.01%` hits), cache thrashing restores `1.5423 BPB` miss-recovery overhead.
4. **In-Place Chunk Routing without Quotient Splitting (`l2_entropy_spike`):** Achieves **`2.3678 BPB` vs `2.4393` L1 (`-0.0715 BPB`)** at 1.51M on CPython because it never strips token identity out of the Transformer's residual stream.

### Layer 3 -> T3 (Dual / Quotient / Inversion Flip)
- **Inversion:** Why did Layer-1 tokenization (`Bytes -> Tokens`) beat raw bytes by `7–10x` compute while EVERY hard Layer-2 discrete re-symbolization (`T o T`, `T o S o T`, small-cache `T o Alpha_LRU o T`) struggled on real CPython?
- **Exact Structural Distinction:** Layer 1 is a **zero-fiber-entropy bijective temporal contraction** operating on an alphabet (`256`) where intra-word paths are near-deterministic (`H_intra ~ 0`) and working set is tiny. Above Layer 1, information splits into two non-separable streams: (a) **low-entropy syntactic template structure** (`~0.63 BPB`, compressible `3.7x`), and (b) **high-entropy long-range lexical/co-referential bindings** (`~1.54–2.37 BPB`). Any *external* hard discrete split between macro and fiber forces a non-zero cross-stream conditioning penalty (`I(fiber ; macro_history | local_ctx) > 0`) UNLESS either:
  1. `W <= K` with syntax-aware `(F >= 128, K >= 64..256)` so misses occur strictly at rare true first-bindings (nearly zero cross-stream coupling), OR
  2. The coarse-graining operates **inside** a unified latent/residual stream with exact lossless sub-token decoding (like dynamic patching / byte-latent routing, where macro context conditions micro tokens with zero information drop).

### Layer 4 -> T4 (True Bedrock Certificate & Open Boundary)
- **Certified Bedrock (`EXACT`, machine-verified):**
  1. `DCG-1..DCG-4` (`627/627` exact-Q checks): Exact `1 - B/(2 l_2 K^2)` `T o T` ceiling, exact signed Hodge-Trace Law `tr(E_2) = ||A||^2 - ||B||^2`, exact 4-way `T o S_1 o T` separation on exact finite-state Markov grammars.
  2. `verify_alpha_lru_exact_q.py` (8 planted faults caught): Exact lossless bijection `decode(encode(x)) == x`, exact `W <= K` vs `W > K` cache-thrashing phase transition, and empirical confirmation (`weft#524` Grammar `0.3104` vs `0.3958` when `W <= K`; CPython `23.01%` hit rate when `F=16, K=16 < W`).
- **Honest Open Boundary (NOT false bedrock):** Whether a **syntax-typed, large-window `Alpha_LRU` (`F >= 256` closed-class + `K >= 128..256` identifier-only LRU + macro-conditioned miss head)** beats `l2_entropy_spike` (`2.3678 BPB`) on CPython remains an **OPEN** empirical question (explicitly flagged as next-wave unlock rather than claiming universal impossibility of `Alpha_LRU` on code).
