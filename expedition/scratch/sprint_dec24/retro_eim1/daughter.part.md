## Daughter · The distribution, the tensor file and the running sampler

These are three different sources of information. RAW 1302–1326 gives aggregate themes from 1,689 passages in 1,275 posts and from $2^{20}$ conversations, begun with “hi” and observed for up to three turns. The recovered HTML contains four script slots, a model and example controls. The saved Node reference has three sampled continuations of lengths 32, 145 and 24. No per-passage theme sequence or complete rollout paths appear there. Treating the saved continuations as the rollout corpus would create spurious transition counts.

### Exactly how far apart are the two tables?

For aligned counts $a_i,b_i$ with totals $n=1689,m=1048576$, let $d_i=nb_i-ma_i$. The two extra rollout categories have training count zero. The oracle parses the **counts** in the raw lines, bypassing the rounded percentages.

| Theme | Passages | Conversations | $d_i$ |
|---|---:|---:|---:|
| Time and memory |419|300169|67632097|
| Nature and seasons |300|115076|−120209436|
| Song and sound |250|135613|−33093643|
| Speech and thought |179|94324|−28381868|
| Love and feelings |164|116558|24899998|
| Coming and going |154|93969|−2767063|
| Objects and appearance |94|36697|−36584911|
| You and me |32|21028|1961860|
| Dreams and sleep |27|5491|−19037253|
| Numbers and amounts |20|23551|18806119|
| Gifts and trade |20|6136|−10607816|
| Presence and staying |16|10563|1063691|
| Names and family |14|18311|16247215|
| Blank |0|63174|106700886|
| Function words and punctuation |0|7916|13370124|

The positive set is the unique maximizing oriented cut since no $d_i=0$. In a coupling on the common grid of $nm$ atoms, at most $\min(ma_i,nb_i)$ can stay on the diagonal at $i$. Put exactly those there and route the remaining mass greedily between deficits and surpluses. They have disjoint supports, so this attains the lower bound. Coprimality makes $nm$ the least common replication size of the two uniform lists. Thus
$$
\inf_{\rm couplings}\Pr(X\ne Y)=\frac{\sum d_i^+}{nm}
=\frac{250681990}{1689\cdot1048576}
=\frac{125340995}{885522432}\simeq0.1415.
$$
Condition on the 13 shared themes and renormalize the 977,486 retained conversations. TV becomes $62022209/550324618$. Removing the two categories also changes the denominator, so simply subtracting their mass would give the wrong answer.

**Matched finite-population comparison.** Randomly split the pooled labels into groups of these same sizes. For a fixed subset of themes, let $p$ be its pooled proportion, $\hat p$ its small-group proportion. For $u>0$, the moment of $\exp(u n\hat p)$ is the mean of products of $n$ distinct population values in $\{1,e^u\}$. It is bounded by $(1-p+pe^u)^n$. Indeed replacing any two nonnegative entries by their common average keeps the terms containing just one unchanged in sum and increases those containing both. Repeatedly averaging the extremes converges to the constant vector by the decrease in squared deviation. The centered log of the one-draw bound vanishes with its derivative at zero, and its second derivative is a Bernoulli variance $\le1/4$. Markov's inequality optimized at $u=4a$ bounds the one-sided deviation by $e^{-2na^2}$. A TV of at least $v$ forces some subset to have $\hat p-p\ge mv/(m+n)$, by taking complements if necessary. Therefore
$$
\Pr(\mathrm{TV}\ge v)\le 2^{15}\exp\{-2n(mv/(m+n))^2\}<2^{-80}
$$
at the observed $v$, since the exponent magnitude exceeds 67 and $(27/10)^{67}>2^{95}$ with $e>27/10$. All 32,768 cuts were allowed. None of 999 fixed-margin draws reached the observation. The largest simulated numerator was 107,912,080. This rejects **exchangeable labels** under that reference law. Repeated posts, different prompts, turn lengths and theme coding prevent a causal interpretation. Even an exact marginal $p$ leaves transitions undetermined. For example $P_{ij}=p_j$ and the identity kernel both preserve $p$ but make different predictions for collecting all themes. A coupon-collector time or conversation entropy rate is unidentified from these two tables.

### A primitive histogram and three exact descriptor collisions

The input manifest covers all 21 files under `daughter_forensics`. The oracle checks the capture's checksum list and compares the four raw HTML script bodies byte for byte to the extracted scripts. It decodes the actual packed bytes in `script_1.js`, checks all 638,976 entries for finite binary32 format, and parses `node_ref.json` as rationals. It never runs downloaded scripts. `mt/translator.js` segments on line/poem breaks and verifies the decompressed translation assets against `mt/assets.js`. Those are file-integrity checks in the translation path. The translation assets themselves are external to this snapshot. There is no basis here for inferring a covert checksum of the poems.

**What the bias uniquely determines.** For stored row $B$ require integer counts $c_w>0$ with $\sum c_w=N$ and $|B_w-\log(384c_w/N)|<10^{-6}$ for every token. All 128 rows are byte-identical. Under this explicit tolerance the **least** possible $N$ is 57,714, with exactly one vector at that size. This sharpens the interpretation of DF §1.2. The model alone cannot distinguish this histogram from a positive integer multiple. Its first six counts in UI order are 1690, 1865, 8730, 3568, 2696, 1559. In particular the count of the boundary token exceeds 1,689 by one. A boundary convention could explain it, but more than one arrangement has that count.

Here is the finite proof. Interpret each stored entry as an exact dyadic. For $0\le x\le6$ sum $e^x$ through degree 36. The omitted tail is at most the degree-36 term times $x/(37-x)$ by geometric domination. Invert positive endpoints for negative arguments. For $\epsilon=10^{-6}$ and certified enclosures $l_w\le e^{B_w}\le h_w$, necessary intervals for the counts are
$$
\left[Nl_w(1-\epsilon)/384,\ Nh_w/(384(1-\epsilon))\right].
$$
At $N=57714$ each contains just one integer. The oracle verifies the sum and the stronger sufficient inequalities $l_w(1+\epsilon)>384c_w/N$ and $h_w<(1+\epsilon)384c_w/N$. The smallest upper endpoint falls below one at $N-1$ and hence at every smaller positive size. The stored partition sum is strictly between 384.000002 and 384.000004. Exactly 384 belongs to the ideal logarithmic model, so the equality in E72 needs that qualifier.

**Rank and fibers.** Read the signs of the first 96 rows as an incidence matrix. Its binary rank is 96. Independently the full $128\times384$ stored descriptor matrix $D$ has rational rank 128. Multiply by $2^{149}$, then eliminate modulo 101. The 128 pivots certify a nonzero integer minor. Both are maximal by the row counts. To verify that signs are consistent with E74, the oracle bounds $2/\sqrt{k}$ between consecutive multiples of $10^{-14}$ using integer square root, centers each row, and checks absolute error below $8.381\cdot10^{-8}$ throughout. Only `＊` has no positive semantic tag.

Equality of the first and last row blocks partitions the vocabulary into 325 and 308 classes respectively. Their common refinement has 378 classes, 375 of them singletons. The only nonsingletons are

* the tilde, Chinese full stop, newline, Chinese question mark and Chinese exclamation mark,
* the Chinese comma and ordinary space,
* `裏` and `裡`.

There are $10+1+1=12$ equal unordered pairs. A matched permutation of the phonetic columns preserves each block's collision histogram. Ignoring the control tokens, the unconditional random mean is $101\cdot110/\binom{384}2$ by pair symmetry. There were 0 of 999 draws with 12 or more pairs. **Fixing the eight punctuation/control tokens** already forces eleven shared pairs and leaves disjoint ordinary blocks with 90 and 82 within-block pairs. The mean is then $11+90\cdot82/\binom{376}2$ and 108 of 999 draws reached twelve. This removes the case for calling the last collision a hidden signature.

Both stored direct word tables have 384 distinct columns. Inside a descriptor class the embedding difference is exactly the direct word difference in the real-arithmetic formula. Conversely, from a folded embedding $E=A+BD$, all parameterizations arise by
$$
(A,B)\longmapsto(A-UD,B+U),\quad U\in\mathbb R^{128\times128}.
$$
Subtract any two representations to see necessity, and substitute to see sufficiency. Thus each side has a 16,384-dimensional ambiguity, even though $D$ has full row rank. With $A$ fixed, full row rank instead forces $B$ uniquely. This is an equivalence of exact linear maps. Reassociating rounded arithmetic can change outputs.

### A 64-phase graph hidden in the context loop

Use `script_0.js` lines 36–63, 159–215 and `script_1.js` lines 100–108, 131–144. At a full context of $2h=128$ tokens the worker recomputes on the last $h=64$ and appends one. It appends the tilde normally even though the UI calls it a new poem. Only the unknown token is masked from sampling. The three saved output strings contain 2, 7 and 0 tildes. The browser's “Continue” action also keeps at most 256 prompt characters, may change the prefix flag, and starts a fresh worker request. Restoring text alone need not restore the generator state.

After $n>h$ token writes the sufficient text state is the suffix of length
$$
L(n)=h+1+((n-h-1)\bmod h).
$$
For $n\le h$ use the whole input. Induction follows from the reset rule. All derived keys and values are recomputed on each reset, so fixed weights and a deterministic evaluation order make this a sufficient state for logits. If the present length is $h+r$ with $1\le r\le h$, the next rebuild is in $h+1-r$ writes. It keeps at least one old token. The second rebuild in **$2h+1-r$** writes is the first guaranteed to remove all old tokens, with sharpness witnessed by two distinct constant histories and identical continuations. Two different phases never have equal suffix lengths after equally many new tokens. For example after more than 256 tokens truncation to 256 leaves phase unchanged exactly when the old token count is a multiple of 64, assuming the same tokenization and no reintroduced prefix. This is a memory statement, with no claim that every different memory gives different logits.

**Exact adjacency spectrum.** Model ideal real softmax with finite logits, positive temperature and independent draws. Once initial prompt tokens are gone there are $q=383$ possible next symbols. Vertices are every string of length $h+1,\ldots,2h$ on this alphabet, with $q$ append-and-possibly-rebuild edges each. For $S=\sum_{j=h+1}^{2h}q^j$ the unweighted adjacency matrix satisfies
$$
\det(xI-A)=x^{S-h}(x^h-q^h).
$$
The graph is strongly connected since one can choose a sufficiently long continuation with any specified phase and suffix. Every closed walk has length divisible by $h$. At length $k>0$ divisible by $h$, each starting phase and each length-$k$ word determines exactly one closed walk. Repeat that word backwards periodically to supply the initial suffix. It closes by construction and any other fixed point would agree after enough repeats to discard all initial tokens. Thus $\mathrm{tr}(A^k)=h q^k$ on multiples and zero otherwise. These are precisely the power sums for the displayed polynomial, which determine it by Newton identities. The graph has period $h$ since walks of length $h$ exist. The independent oracle checks return counts on smaller graphs and determinants by exact elimination and interpolation. This is **the support graph**, not the weighted spectrum of the trained model.

The implementation draws from a seeded 32-bit state whose increment `0x6D2B79F5` is odd, so the additive state traverses every residue before repeating. A fixed input, runtime and settings yield at most $2^{32}$ distinct continuations of any fixed length as seeds vary. The entropy of a continuation is at most 32 bits under that source of randomness alone, by grouping the seed masses. This does not bound the entropy of ideal independent draws by 32 bits. No identification of the portal's $2^{20}$ evaluation protocol with browser seeds is warranted.
