# SOP-27 Future-Back Inversion & Recursive Why-Peel: Act 5 (`Moissanite-Labs/weft#527`) Horizon Decomposition & Act 6 Operator

**Source audited:** `weft#527` (`f4bd16755b7a433f4aa4a75f03166f56ee7c1b84`), `quant#140`, `strike20_horizon_audit_gpu/audit/STAGE1_VERDICT.json`, `codec.py`, `decisions.py`, `audit/README.md`.
**Overall `weft#527` verdict:** `FAIL` on strict chunk-reset static comparisons (`ChunkReset_MTF_L2` loses `-0.2530 BPB` on English 256 and `-0.1288 BPB` on CPython 256 against `Static_8192`), `PASS` on exact byte recovery (`720` articles + `174` files, `960` prefix mutations, `36` faults caught), `PASS` on English L2 merges, `PASS` on horizon measurement.
**`breakthrough_autopeel_check.py --scan` status:** Scan ran cleanly (`candidates=102, breakthroughs=3, peeled=23, unpeeled=2`, zero unpeeled entries in `strike20_horizon_audit_gpu/`). Writing this document closes the formal SOP-27 peel for Act 5 (`weft#527`) and pins the Stage-B operator and falsification kill gates for Act 6.

---

## 1. Exact 3-Term Decomposition & Raw-Stream Accounting Audit

All 136 fits match `1,509,760` parameters (`d = 128`, 4 layers, tied input/output embeddings) and identical dense matrix FLOPs per context length (`921,600` padded positions over `300` updates). Every arm starts each fixed byte block (`160` bytes at `L = 256`, `320` bytes at `L = 512`) with an empty attention KV cache; ONLY `DocScope` carries its Move-To-Front (MTF) recency list across blocks within each document.

### 1.1 Exact BPB Decomposition (`Static_2048 -> ChunkReset_NoL2 -> ChunkReset_L2 -> DocScope_L2`)

| Setting | `Static_2048` | `Static_8192` | `Delta_symbolic` | `Delta_L2` | `Delta_horizon` | Total Gain | Horizon Share (`p`) | `DocScope_L2` vs `Static_8192` | `ChunkReset_L2` vs `Static_8192` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| English 256 (`160B`) | `3.015195` | `2.723618` | `-0.083607` | `+0.122169` (`1.27e-7`) | `+0.503514` | `+0.542075` | `92.89%` (`3.45e-13`) | `+0.250499` (`3.09e-13`) | `-0.253015` (`5.74e-10`) |
| CPython 256 (`160B`) | `2.703303` | `2.456540` | `+0.179856` | `-0.061853` (`1.37e-2`) | `+0.499954` | `+0.617957` | `80.90%` (`5.84e-6`) | `+0.371194` (`1.06e-7`) | `-0.128760` (`5.17e-4`) |
| English 512 (`320B`) | `3.001404` | `2.695893` | `-0.023952` | `+0.149684` (`2.97e-2`) | `+0.434810` | `+0.560543` | `77.57%` (`2.70e-3`) | `+0.255032` (`1.15e-3`) | `-0.179778` (`7.68e-3`) |

*(Doc-scope `L2` contrast `DocScope_NoL2 - DocScope_L2` confirms the exact same sign flip: `+0.076020` (`p = 8.61e-7`) on English 256, `+0.091202` (`p = 2.18e-2`) on English 512, vs `-0.034146` (`p = 3.51e-6`) on CPython 256.)*

### 1.2 Exact Stream Mechanics Extracted from `STAGE1_VERDICT.json` & `codec.py`

| Corpus (`test bytes / blocks`) | Scope | `closed` | `new` (miss) | `hot` (`0..7`) | `warm` (`8..255`) | `far` (`>=256`) | Open Hit Rate | `NoL2` Tokens (`B/tok`) | `L2` Tokens (`B/tok`) | `Static_8192` Tokens (`B/tok`) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| English 256 (`1,287,656 / 8,077`) | Reset | `387,198` | `109,586` | `3,984` | `789` | `0` | `4.17%` | `1,055,828` (`1.220`) | `838,767` (`1.535`) | `301,618` (`4.269`) |
| English 256 (`1,287,656 / 8,077`) | Doc | `387,198` | `56,924` | `5,890` | `35,521` | `16,024` | `50.22%` | `860,219` (`1.497`) | `641,624` (`2.007`) | `301,618` (`4.269`) |
| English 512 (`1,287,656 / 4,051`) | Reset | `387,249` | `102,392` | `5,249` | `4,205` | `0` | `8.45%` | `1,028,657` (`1.252`) | `808,988` (`1.592`) | `296,895` (`4.337`) |
| English 512 (`1,287,656 / 4,051`) | Doc | `387,249` | `54,385` | `6,173` | `35,991` | `15,297` | `51.38%` | `848,627` (`1.517`) | `628,217` (`2.050`) | `296,895` (`4.337`) |
| CPython 256 (`376,707 / 2,364`) | Reset | `110,890` | `19,918` | `3,470` | `64` | `0` | `15.07%` | `229,210` (`1.644`) | `181,147` (`2.080`) | `79,698` (`4.727`) |
| CPython 256 (`376,707 / 2,364`) | Doc | `110,890` | `7,971` | `6,086` | `8,209` | `1,186` | `66.01%` | `183,170` (`2.057`) | `134,209` (`2.807`) | `79,698` (`4.727`) |

**Parameter allocation (`1,509,760` total, `d = 128`):**
- `Static_8192` (`L = 256`): embeddings `1,048,704` (`69.46%`), FFN `163,840` (`10.85%`, `f = 160`; at `L = 512`, `f = 128`, `8.68%`), attention `262,144` (`17.36%`).
- `Static_2048` (`L = 256`): embeddings `262,272` (`17.37%`), FFN `950,272` (`62.94%`, `f = 928`), attention `262,144` (`17.36%`).
- `MTF_1024` (`L = 256`): embeddings `131,200` (`8.69%`), FFN `1,081,344` (`71.62%`, `f = 1,056`), attention `262,144` (`17.36%`).

---

## 2. Recursive "Why?" Peeling of the 4 Core Surprises (With Explicit T1-T4 Sieve)

### Surprise A: `77.6%-92.9%` Horizon Dominance (`Delta_horizon = +0.435` to `+0.504 BPB`)

- **L0 (Surface observation):** Carrying the zero-parameter MTF list across blocks accounts for `92.89%` (English 256), `80.90%` (CPython 256), and `77.57%` (English 512) of total BPB savings over `Static_2048`.
- **L1 (Stream event accounting):** Why does carrying the list save `~0.50 BPB`? On English 256, `DocScope` lifts the open-class cache hit rate `12.0x` (`4.17% -> 50.22%`), converting `52,662` cold-start `NEW` spellings (each averaging `6.05` tokens: `NEW` + `4.05` 512-BPE subwords + `END`) into compact recency pointers (`1` token `HOT`, `2` tokens `WARM`, `~2.3` tokens `FAR`), eliminating `195,609` tokens (`3.71` tokens and `~12.31` bits saved per converted hit!). On CPython 256, `11,947` newly-converted hits (`15.07% -> 66.01%`) save `~15.76` bits/hit (longer identifiers!). Crucially, **`96.38%` (`50,756/52,662`, English 256), `98.08%` (`47,083/48,007`, English 512), and `78.10%` (`9,331/11,947`, CPython 256) of those newly-converted hits land in `WARM` (`rank 8..255`) and `FAR` (`rank >= 256`)**, NOT in `HOT` (`rank 0..7`).
- **L2 (Statistical-process operator: Pitman-Yor / Zipf-Heaps burstiness):** Why do `50%-66%` of open-class tokens recur at recency ranks `8..1000+` across earlier blocks (`~10-100 KB` documents)? Natural language and source code are NOT i.i.d. draws from a stationary Zipf law; they are **non-stationary, hierarchical Pitman-Yor / Chinese Restaurant Processes `PY(d, theta)`** (Wood et al. 2009, Teh 2006) exhibiting extreme **document-level lexical burstiness** (Church & Gale 1995): once a rare proper noun or Python class/helper name appears once in a document, its conditional probability jumps by `10^2-10^4x` over its global corpus prior `P_0(w)` for the remainder of the document!
- **L3 -> Bedrock (Causal Gauge-Transport Information Inequality):**
  Let `X_b` be the raw byte block `b` and `X_{<b}` all preceding blocks of the same document. MTF defines a **causal deterministic bijection** `pi_{b-1} : V_open -> N` measurable with respect to `X_{<b}`.
  1. For an **unbounded-context Bayes-optimal predictor** seeing all of `X_{<b}`, `H(pi_{b-1}(X_b) | X_{<b}) = H(X_b | X_{<b})` identically: MTF creates **zero** new information.
  2. For a **block-truncated Transformer `P_theta`** whose attention cache resets at every block (`X_{<b}` erased!), `Static_8192` and `ChunkReset` are information-theoretically lower-bounded by the single-block marginal entropy `H(X_b)` (`I(X_b ; X_{<b})` is inaccessible!). `DocScope_MTF` **smuggles `I(X_b ; pi_{b-1}(X_{<b}))` across the hard block-reset boundary at `O(1)` compute and `0` neural parameters**:
     $$\Delta_{\mathrm{horizon}} \;=\; H_\theta(Y_b^{\mathrm{reset}}) - H_\theta(Y_b^{\mathrm{doc}}) \;\le\; I\big(X_b \,;\, \pi_{b-1}(X_{<b})\big) \;\le\; I(X_b \,;\, X_{<b}).$$
  3. **Exact Cache-Posterior Bit Gain:** Replacing a corpus-prior miss cost `-\log_2 P_0(w)` (`~15-20` bits for rare topic nouns/identifiers) by an MTF rank code `-\log_2 q_{\mathrm{MTF}}(\mathrm{rank}(w))` (`~5-9` bits across `WARM`/`FAR` ranks, bounded by `O(\log(\mathrm{rank}+1))` via Zipf-recency power law!) yields `~12-16` bits per recurring entity with **zero neural memory cost**, while a `256`-token attention Transformer with an `8,192` static table can NEVER store document-specific out-of-vocabulary entities beyond its truncated window!

**T1-T4 Sieve Check on Surprise A:**
- *T1 (Vocabulary relabeling reject):* Not "MTF has better inductive bias"; specifically, `pi_{b-1}` injects an exact `O(N_doc^d)` non-parametric document state carrying `I(X_b ; pi_{b-1}(X_{<b}))` across a hard block-reset boundary.
- *T2 (Control / Confound caught!):* **CRITICAL PROTOCOL CONFOUND EXPOSED:** In `weft#527`, blocks are fixed at `160` bytes (`L = 256`) so `ChunkReset_MTF_NoL2` (`130.72` tok/blk, max `203`) fits inside `256` tokens. Consequently, `Static_8192` uses ONLY **`37.34 / 256 = 14.59%`** of its attention window (`85.41%` padding!!). If `Static_8192` used a sliding window filling its actual `256`-token attention capacity (`~1,093` bytes = `6.8x` longer history at the EXACT SAME attention FLOPs!), the `160 -> 1,093`-byte portion of `Delta_horizon` would move inside `Static_8192`'s attention window; ONLY the `> 1,093`-byte document tail is a genuine infinite-horizon separation!
- *T3 (Dual/Quotient check):* Doubling block bytes `160 -> 320` (`English 256 -> 512`) shrinks `Delta_horizon` from `+0.503514` (`92.89%`) to `+0.434810` (`77.57%`) because `4,681` of the `52,662` hits move inside the block (`reset` hits `4,773 -> 9,454`), directly confirming the monotonic transfer of `I(X_b ; X_{<b})` into the window as block size grows.
- *T4 (Scope boundary):* `Delta_horizon` proves the power of an **`O(1)` infinite-horizon Pitman-Yor lexical cache** beyond any finite attention window, NOT that block-reset MTF is superior to static BPE within a shared short horizon.

---

### Surprise B: The `Static_8192` Embedding-Table Trap vs. Chunk-Reset Loss

- **L0 (Surface observation):** `Static_8192` burns `69.46%` (`1,048,704/1,509,760`) of its parameters in embeddings, starving its 4-layer FFN to `f = 160` (`10.85%` of weights vs `MTF`'s `f = 1,056`, `71.62%`). Yet on strictly matched `160`-byte horizons (`ChunkReset`), `Static_8192` CRUSHES `ChunkReset_MTF_L2` by `+0.2530 BPB` (English 256, `p = 5.74e-10`) and `+0.1288 BPB` (CPython 256, `p = 5.17e-4`), while LOSING to `DocScope_MTF_L2` by `-0.2505` / `-0.3712 BPB`!
- **L1 (Compression-factor vs. Parameter-allocation trade-off):** Why does starving the FFN by `6.6x` (`1,081,344 -> 163,840`) STILL win by `+0.253 BPB` at chunk-reset? Because `Static_8192`'s `7,168` extra vocabulary slots (`1,024 -> 8,192`) are NOT wasted bloat; they are a **pre-compiled, globally amortized `O(1)` lookup table for the Zipf body (`ranks 257..8,192`) of the corpus prior `P_0(w)`**, compressing `160` bytes into `37.34` tokens (`4.269 B/tok`) vs `ChunkReset_MTF_L2`'s `103.85` tokens (`1.535 B/tok`, `2.78x` longer!).
- **L2 (Two-term Pitman-Yor Bayesian decomposition):** Every adaptive language model implicitly computes the **Pitman-Yor predictive posterior**:
  $$P_{\mathrm{PY}}(w_t = w \mid w_{<t}) \;=\; \underbrace{\frac{c_w(t) - d}{\theta + t}}_{\text{Online Recency Posterior (Document Cache)}} \;+\; \underbrace{\frac{\theta + d K(t)}{\theta + t} \, P_0(w)}_{\text{Global Corpus Prior (Zipf Body)}}.$$
  - `Static_8192` buys a **high-resolution global prior `P_0(w)`** (`8,192` static atoms, `1`-token cost for Zipf ranks `257..8,192`) at the price of `69.46%` dense table bloat and ZERO cross-block cache (`c_w(t) = 0` outside the block).
  - `weft#527`'s MTF codec buys the **online recency posterior** (`HOT/WARM/FAR`) **at the unnecessary self-inflicted price of destroying `P_0(w)` above rank `256` (`CLOSED = 256`)**! Every Zipf-body word (ranks `257..8,192`, e.g., `"government"`, `"between"`, `"function"`) that occurs once in a cold-start block pays a brutal `NEW + 512-BPE spelling + END` penalty (`6.05` tokens/word, `~15-18` bits instead of `~10` bits in 1 token!).
- **L3 -> Bedrock (Amortized Prior vs. Online Empirical-Bayes Posterior Trade-off):**
  Let `h(H)` be the open-class cache hit rate at horizon `H`, `c_{\mathrm{body}} > 0` be the global-prior miss tax of `512`-BPE spelling relative to `Static_8192` (`~4.5` bits/miss on Zipf-body words), and `s_{\mathrm{rec}} > 0` be the recency-hit saving relative to `Static_8192` (`~10-14` bits/hit on rare/OOV document entities). Then:
  $$\mathrm{BPB}(\mathrm{Static\_8192}) - \mathrm{BPB}(\mathrm{MTF}(H)) \;\approx\; \rho_{\mathrm{open}} \Big[ h(H)\, s_{\mathrm{rec}} - \big(1 - h(H)\big)\, c_{\mathrm{body}} \Big] + \Delta_{\mathrm{FFN-vs-seq}}.$$
  - At `H = 160B` (`ChunkReset`): `h(160B) = 0.0417` (English) / `0.1507` (CPython) -> the `(1 - h) c_body` cold-start Zipf-body tax dominates completely (`-0.2530` / `-0.1288 BPB`!).
  - At `H = DocScope`: `h(\mathrm{doc}) = 0.5022` (English) / `0.6601` (CPython) -> `h s_rec` overwhelms `(1 - h) c_body`, flipping the sign by `+0.5035` / `+0.5000 BPB` to net `+0.2505` / `+0.3712 BPB`!
  - **Crucial insight:** The loss at `ChunkReset` is NOT an inherent law of recency caches; it is an artifact of setting `CLOSED = 256` and spelling misses with `BASE = 512`!

**T1-T4 Sieve Check on Surprise B:**
- *T1-T2:* Check `Static_8192` vs `Static_2048` (`+0.2916` English 256, `+0.2468` CPython 256, `+0.3055` English 512): even with `f` cut `5.8x` (`928 -> 160`), adding `6,144` static Zipf-body entries STILL gains `~0.29 BPB`, proving `c_body` (global prior resolution) is worth far more than extra dense FFN width at `1.5M` params.
- *T3-T4:* Notice `Static_8192` pays `O(V d)` parameters ONLY because the embedding matrix is **unfactorized** (`8192 x 128`); low-rank factorization (`8192 x 32` + `32 x 128`) or a dual-head mixture recovers `P_0(w)` at `1/4` the parameter cost.

---

### Surprise C: Exact Opposite Sign Flip of `Delta_symbolic` and `Delta_L2` Between English and CPython

- **L0 (Surface observation):**
  - `Delta_symbolic` (`Static_2048 -> ChunkReset_NoL2`): **negative** on English (`-0.083607` at 256, shrinking to `-0.023952` at 512), **strongly positive** on CPython (`+0.179856` at 256).
  - `Delta_L2` (`NoL2 -> L2`): **strongly positive** on English (`+0.122169` at 256, `+0.149684` at 512; doc-scope `+0.076020` / `+0.091202`), **consistently negative** on CPython (`-0.061853`, `p = 0.0137` at reset; `-0.034146`, `p = 3.51e-6` at doc-scope!), EVEN THOUGH `L2` reduces CPython token count by `-20.97%` (reset) / `-26.73%` (doc-scope), MORE than English (`-20.56%` / `-25.41%`)!
- **L1 (Code-level audit of `units(raw)` and `learn(events)` in `codec.py`):**
  1. Why `Delta_symbolic` flips sign: `units(raw)` in `codec.py:30-42` groups **identical whitespace** (`"    "`, `"        "`) into single atomic closed-class tokens and groups entire `isalnum()` identifiers cleanly. On CPython `160B`, within-block open-class reuse is **`3.61x` higher than English (`15.07%` vs `4.17%`)**, and **`98.19%` (`3,470/3,534`) of those CPython hits are 1-token `HOT` hits (`rank < 8`)**! Combined with Python indentation alignment and longer identifiers (`15.8` bits/hit), `h_within * s_hit + Delta_lex+FFN` clears `(1 - h_within) * c_spell` by `+0.1799 BPB`. On English `160B`, `units(raw)` splits every space `" "` into a separate token (`387,198` closed tokens, mostly `" "`!) and `95.83%` of open words miss (`2.55x` sequence blowup: `51.26 -> 130.72` tok/blk), giving `-0.0836 BPB`; doubling the block to `320B` doubles `h_within` (`4.17% -> 8.45%`), cutting the deficit by `71%` to `-0.0240 BPB`!
  2. Why `Delta_L2` flips sign (and HURTS CPython despite `-26.73%` fewer tokens!): Look at `learn(events)` in `codec.py:78-97`: `L2` runs greedy frequency BPE over the union **`closed (256) U HOT (8)`** (`244` merges, IDs `780..1023`), treating `NEW/END/WARM/FAR` as barriers.
     - **On English:** `units(raw)` artificially separated every word from its preceding `" "` space. Contiguous `closed U HOT` runs are dominated by `" " + function_word` (`" the"`, `" of"`, `", "`, `" " + HOT_0`). `L2` merges simply **re-attach the split whitespace** (eliminating `~21%-25%` of dead separator tokens without fracturing grammar), recovering `+0.122 -> +0.150 BPB` (confirmed against shuffled-rule control: `+0.1199`, `p = 7.22e-8`).
     - **On CPython:** The `ChunkReset_MTF_Shuffled` control (`2.523265`) matches `NoL2` (`2.523447`, difference `0.00018 BPB`) because shuffled rules almost never fire (`228,596` vs `229,210` tokens!). Thus the `-0.0619 / -0.0341 BPB` damage is caused SPECIFICALLY by **firing the learned `L2` merges on CPython**!
- **L2 -> L3 -> Bedrock (Direct Empirical Manifestation of Strike 14 `DCG-2` Matched-Bracket Anti-Optimality + Dynamic-Gauge Instability!):**
  Three exact structural laws explain why greedy frequency-BPE over `closed U HOT` increases entropy on CPython while decreasing it on English:
  1. **Strike 14 `DCG-2` Matched-Bracket Anti-Optimality (`+1/3 bit/tok` excess theorem):** In Python syntax, delimiters `(`, `)`, `[`, `]`, `.`, `:`, `,`, `=` carry bilateral structural dependencies (`(` matches `)`, `.` precedes an attribute). Greedy left-to-right frequency-BPE merges frequent cross-delimiter bigrams (`"(" + HOT_0`, `HOT_0 + "."`, `"," + " "` + `HOT_1`), splitting a single clean grammatical slot (`HOT_0`) into dozens of incompatible fused L2 atoms (`(_HOT0`, `._HOT0`, `=_HOT0`, `,_HOT0`). Just as proved in Strike 14 (`DCG-2`, 12-state `(var)/[var]` chain: frequency-BPE spikes conditional entropy from `1` to `4/3` bit/tok!), greedy frequency-BPE **destroys syntactic factoring and injects prefix-branching entropy**.
  2. **Gauge-Rank Non-Stationarity Under Merging (`HOT_k` is a Dynamic Pointer, Not a Lexeme!):** Because `HOT_0..HOT_7` are **mutable permutation indices** (`pi_t`), fusing a static syntactic delimiter (`"("`, `"."`) with a dynamic rank (`HOT_k`) couples two orthogonal coordinate systems: the static grammar of Python vs. the fluctuating arity/recency permutation of local variables across functions. On CPython (`154` train files, `376 KB` test), `HOT` accounts for **`2.99%`** of tokens at reset and **`4.53%`** at doc-scope (`~4.5x` higher `HOT` density than English's `0.68%` at doc-scope!!). Thus CPython learns far more **hybrid `delimiter + HOT_k` merges**, which overfit training function arities and break cross-file generalization!
  3. **Exact Structural Criterion for `Delta_L2 > 0`:** Greedy pair-merging on a gauge-transformed stream helps iff **redundant deterministic separator entropy saved (`I(a_t ; a_{t+1})` on static-static pairs like `" " + "the"`) exceeds the sum of (a) bracket/syntax factoring loss (Strike 14 `DCG-2` excess) and (b) dynamic-gauge coupling variance on `static + HOT_k` hybrid merges**:
     $$\Delta_{L2} > 0 \iff \Delta H_{\mathrm{static-sep}} \;>\; \Delta H_{\mathrm{bracket-split}} + \Delta H_{\mathrm{gauge-coupling}}(\rho_{\mathrm{HOT}}).$$

**T1-T4 Sieve Check on Surprise C:**
- *T1-T2:* Shuffled-rule controls (`Reset vs shuffled = +0.1199` English, `-0.0620` CPython) rule out vocabulary-size/capacity artifacts (`1024` vocab is identical; only firing the learned merges causes the `-0.0620` drop!).
- *T3-T4:* Falsifiable test of Bedrock Mechanism (2): restrict `L2` rules on CPython to **purely static-static whitespace/keyword pairs** (forbidding ALL merges touching `HOT_0..HOT_7` or bracket/dot delimiters `()[]{}.:`). Prediction: CPython `Delta_L2` immediately flips from `-0.0619 / -0.0341` to `>= 0` (eliminating the regression completely!).

---

## 3. Surprise D: Future-Back Inversion -> The Act 6 Stage-B Operator

### 3.1 Standing in the Solved Future (Future-Back Inversion)
In the solved future, we do NOT bolt an external preprocessing MTF hack onto a blind short-context Transformer, nor do we burn `69.46%` of model weights memorizing `8,192` static rows while erasing all history beyond 160 bytes. Instead, **global corpus prior (`P_0`), local syntactic/semantic attention (`h_t`), and unbounded `O(1)` document-scope entity memory (`C_{<t}`)** are ONE unified predictive operator implementing the exact Pitman-Yor posterior without blinding the neural backbone to lexical identity!

### 3.2 Exact Stage-B Operator for Act 6: *Dual-Address Pitman-Yor Gauge-Mixture Layer (`PY-Gauge`)*
Let a compact Transformer backbone (`V_base = 2,048` static BPE, `17.37%` embedding share, OR `V_prior = 8,192` low-rank factorized `E = A B` with rank `r = 32` using `17.6%` params) process raw subwords `x_1, ..., x_t`, preserving full lexical semantics inside `h_t in R^d`. Maintain in parallel an **`O(1)`-per-step, zero-parameter, unbounded-horizon Document Span-Recency Cache `C_{<t}`** storing multi-token open-class lexical units `u` (alphanumeric words/identifiers from `units(raw)`) in MTF recency order `r = 0, 1, ..., |C_{<t}| - 1`.

At every lexical-unit boundary `t`, predict the next unit `w_t` via the **exact Differentiable Pitman-Yor Dual-Address Mixture**:
$$P_\theta(w_t = w \mid h_t, \mathcal{C}_{<t}) \;=\; \big(1 - g_\theta(h_t)\big)\, P_{\mathrm{base}}(w \mid h_t) \;+\; g_\theta(h_t)\, \sum_{r = 0}^{|\mathcal{C}_{<t}| - 1} \alpha_\theta(r \mid h_t)\, \mathbf{1}\!\big[w = \mathcal{C}_{<t}[r]\big],$$
where:
1. **Global prior head `P_base(w | h_t)`:** Exact autoregressive product of `V_base = 2,048` (or factorized `8,192`) subwords, providing `100%` of `Static_8192`'s cold-start Zipf-body prior at `<= 18%` embedding cost (killing the `-0.2530 / -0.1288` chunk-reset deficit!).
2. **Recency-gauge pointer head `\alpha_\theta(r | h_t)`:** Exact hybrid distribution over arbitrary document cache depth `|\mathcal{C}_{<t}|`:
   - Learned logits `z_r(h_t)` for `r in {0..7}` (`HOT`),
   - Log-binned power-law Pitman-Yor decay `z_{\mathrm{bin}(r)}(h_t) - \gamma(h_t)\log(r + 1)` over `WARM` (`8..255`) and `FAR` (`>= 256`), optionally modulated by a lightweight bilinear semantic key match `q_\theta(h_t)^T k(\mathcal{C}_{<t}[r])` (where `k(u)` is the cached mean embedding of `u`'s first appearance!).
3. **Dual input representation (No Lexical Blindness!):** When unit `w_t` is fed back into the Transformer at step `t+1`, the model receives its **normal subword tokens PLUS a 1-vector additive recency-rank tag** `e_{\mathrm{rank}}(\mathrm{bin}(r_t))`, preserving full lexical identity AND gauge-relative recency without any `L2` BPE merging across `HOT` pointers or delimiters!
4. **Pure-Codec Ablation Baseline (`Act 6-Codec`, zero architecture change):** As a fast intermediate diagnostic on the exact `weft#527` harness, raise `CLOSED: 256 -> 1,024` (or `BASE: 512 -> 1,024`) and enforce **Gauge-Safe `L2` (`L2` forbidden from touching `HOT_0..HOT_7` or syntax delimiters `()[]{}.:,=`)** to isolate how much of the cold-start loss and CPython `-0.062 BPB` inversion is fixed purely at the representation layer.

### 3.3 Concrete Falsifiable Stage-1 Kill Gates (Single RTX 3080, `< 30` min, Matched `1,509,760` Params)
1. **Gate 1 (Cold-Start Parity, kills Surprise B):** Under strict `ChunkReset` (`C_{<b} = empty`, `160`-byte blocks, `L = 256`), `PY-Gauge` MUST achieve `<= 2.7236 BPB` on English 256 and `<= 2.4565 BPB` on CPython 256 (matching/beating `Static_8192`) while keeping embedding params `<= 20%` (`vs 69.46%`).
2. **Gate 2 (Document-Scope Dominance, kills Surprise A+B jointly):** With document-scope `C_{<b}`, `PY-Gauge` MUST beat BOTH `Static_8192` AND `weft#527`'s `DocScope_MTF_L2` by `>= 0.10 BPB` on English 256 (`<= 2.373 BPB`) and `>= 0.08 BPB` on CPython 256 (`<= 1.971 BPB`, beating `DocScope_MTF_NoL2`'s `2.0512`), `p < 0.001` across 10/5 paired seeds.
3. **Gate 3 (CPython `L2` Sign-Flip Cure, kills Surprise C):** Gauge-Safe `L2` (banning merges on `HOT_k` and syntax delimiters) MUST achieve `Delta_L2 >= 0` on BOTH English AND CPython (`>= +0.05` English, `>= 0.00` CPython vs `-0.0619` before).
4. **Gate 4 (Padding-Asymmetry Control, kills T2 confound):** Include an apples-to-apples **Sliding-Window `Static_8192` (`256` active tokens = `~1,093` bytes)** baseline at matched dense FLOPs, proving `PY-Gauge` STILL gains `>= +0.12 BPB` on long documents (`> 2 KB`) from genuine `> 1,093`-byte infinite-horizon transport!
