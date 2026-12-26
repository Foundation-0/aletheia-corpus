## What the decoder knows

Suppose a function first uses `a`, then `b`, then `a` twice. It sends `MISS MISS REC_1 REC_0` and the two literals `a b`. Reading the first pointer brings `a` to the front. Renaming both variables consistently leaves the event sequence unchanged. Byte pair encoding (BPE) can now learn one pattern across many names.

Closed tokens have their own codes. For an open token the encoder stores the last K distinct open tokens, most recent first. The decoder starts with the same empty list. Assume the two lists agree through a prefix. A closed code recovers its token directly. A rank selects the same list entry on both sides. A miss consumes the next literal. Both sides then apply the same move to the front and eviction rule.

This proves recovery by induction for every finite input. A reset follows a public position or a decoded closed marker. No cache snapshot is sent. The inverse rejects invalid ranks, redundant misses and leftover literals. The range consists of valid encodings.

For an injective renaming that preserves the open and closed sets and fixes closed symbols, the cache lists correspond entry by entry. Ranks and misses therefore agree.

Each BPE code expands to a fixed sequence of earlier codes. The decoder expands it, reads a literal only at each miss and stops at the declared original byte count. A hit costs zero extra identity bits. Predicting its rank still costs bits in the main stream. This tracks recent token identity. It cannot resolve lexical shadowing or tell whether two byte pairs are parts of the same identifier.

## An exact example

Fix the syntax and count only variable slots. In each scope choose a uniform ordered pair of distinct names from K = 2^q possibilities per name. Bind x then y and alternate them for R more slots in total, with R even. Reset at every scope. Write n = R + 2 and P = K(K-1). The following rates use shared codebooks and a known scope count, or a count whose cost per slot vanishes in the limit.

| Code | Main symbols per slot | Bits per original slot |
|:--|--:|--:|
| Direct q-bit names | 1 | q |
| One raw pair rule with q+1 bits per code | a = 1 - (n-1)/(nP) | (q+1)a |
| One anonymous template and independent q-bit literals | 1/n | q |
| One recency template and q-bit literals | 1/n | 2q/n |

The raw rule joins one ordered pair. It saves n/2 positions in one orientation and n/2 - 1 in the reverse orientation. All other pairs save nothing. Even B raw pair rules can affect at most 2B/P of scopes, since the first merge must join two original names. For fixed B and n the saving is of order 1/K². This argument depends on the alternating grammar. Common punctuation can change the result.

With capacity at least two, all P choices produce two misses then R copies of rank one. The canonical template and the anonymous template each collapse to one symbol with at most n-1 pair rules within a scope. A single possible template takes zero bits when the number of scopes is known. The anonymous code sends an extra Rq bits. At K = 64 and R = 8 the two rates are 6 and 6/5 bits per slot.

These are exact lengths for specified codes. The ideal joint entropy of the pair is log2(P), slightly below 2q because the second name must differ. A predictor that knows the reuse rule could recover those repeats even from anonymous slots. The extra cost belongs to the independent literal model. The GPU experiment learns probabilities and varies both reuse order and syntax.

### When the cache misses

A repeat hits exactly when fewer than K distinct other open tokens intervened since its previous use in the same chunk. Each new intervening identity moves it one rank back. For C passes over W distinct tokens in fixed cyclic order, the first pass misses W times. Later passes hit everywhere for W ≤ K and nowhere for W > K. The hit fractions are (C-1)/C and zero.

With a fixed q-bit literal the miss cost per access is q/C or q. A deterministic cycle can still have zero asymptotic entropy given its period. Under independent uniform draws from W names, a warm cache holds min(W,K) of them. When W > K a miss then leaves W-K equiprobable identities, with log2(W-K) bits of conditional entropy. A skewed stream can hit often even with W > K.

## What the benchmark counts

The four controls reuse the implementations from [the earlier study](https://github.com/Moissanite-Labs/weft/pull/523). Layer 1 predicts the original tokens. Raw merging uses 31 frequent pairs or triples and falls back to byte singles for some tokens. Entropy routing pools two of three inputs in the middle layers according to surprise. It still predicts every original token.

Anonymous grouping clusters tokens by their left and right neighbours. Its second head specifies the original token within each group. The two recency methods share one miss predictor. It sees the previous two original tokens. The decoder excludes closed tokens, resident names and the reserved start code. Each head learns from independent samples. The two recency arms use the same miss samples for each seed.

All methods use a 64-bit byte count. CPython maps bytes at or above 127 to a marker. Four such bytes require 32 more bits in the test set. The report folds this overhead into the fiber column. With natural log losses M for the main stream and L for the local choices, the total is `((M + L) / ln(2) + 64 + 8 * escapes) / original_bytes`.

These are ideal model code lengths with shared trained weights, dictionaries and fixed settings. They exclude the cost of distributing a model and any finite precision coder overhead. The byte round trips exercise token encoding and decoding. The exact verifier also serialises an explicit end code and a two-bit literal per miss on a four-token alphabet.

The CPython split has 4,749,597 training bytes and 376,726 held-out bytes. Its 127 frequent byte pairs come from training only. The synthetic lexer treats each name as one token. CPython uses byte fragments, so an open token can be punctuation or part of a word. The 96-position model context and the 4,096-token source cache reset on different clocks. The two-token local history can cross a cache reset.

Each fit uses 320 updates. Counting dense matrix products and their gradients gives 2,138,088,407,040 operations at width 64 and 8,774,316,195,840 at width 208. The program checks each batch shape and perturbs future inputs to test causality. Equal matrix work can expose different amounts of original text per step. No weights are saved.
