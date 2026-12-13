# Portal 614 (`LPI-62`) — Full Excavation & Turn-0 Interposition: `VictorTaelin/polyregular-lean`

- **Portal URL:** `https://github.com/VictorTaelin/polyregular-lean` (`main@98ce848503b3b3ff7bdedc6eb031255165e49cb6`, `2026-12-13T18:21:30Z`, strictly READ-ONLY)
- **Scope & Law-4 Audit Tag:** `N0` prior-art verified (`arXiv:1905.13190` Bojańczyk–Kiefer–Lhote 2019 Thm 7; `arXiv:2604.11935` Bojańczyk–Fabiański–Stefański 2026 higher-order undecidability); `uncompiled_source` (full 63-file static source + DAG audit; PR #1 externally reports offline `sh check.sh` Lean `4.34.0` PASS with axioms `{propext, Classical.choice, Quot.sound}`).
- **License Status:** **NO LICENSE FILE** (`license: null` on GitHub) — strict clean-room / quarantine boundary until upstream adds an explicit license!

---

## 1. Repository, Branch, PR & Static Lean Audit (`SOP-9`, `SOP-18`)

- **Metadata:** `2` commits by `Astra` (`9cf6866a44` "Pin Lean 4.34.0", `98ce848503` "Prove a finite witness bound for marked-tuple interpretations of arbitrary dimensions"), `1` branch (`main`), `0` issues, `1` open PR, `2` forks (`wakamex/polyregular-lean`, `sheaduncan/polyregular-lean` — no extra commits on `sheaduncan`).
- **Build & Footprint:** `leanprover/lean4:v4.34.0`, **0 Mathlib**, pure `Init`, `63` `.lean` files (`12,144` lines total), compiled via POSIX `check.sh` (`LEAN_PATH=.build lean -o $@ $<`).
- **Exhaustive Integrity Scan (all 63 `.lean` files):**
  - `sorry`: `0`, `admit`: `0`, `axiom`: `0`, `native_decide`: `0`, `unsafe`: `0`, `implemented_by`: `0`, `@[extern]`: `0`, `partial`: `0`, `opaque`: `0`, `sorryAx`: `0`, `Mathlib`: `0`.
  - `#print axioms`: `General.lean:50-51` (`short_witness`, `polyregular_all`), `Equivalence.lean:63-66` (`polyregular`, `finite_witness`, `correct`, `equivalent`).
  - `Classical` uses: `54` across noncomputable/proof-by-contradiction modules; **`Sieve.lean` (`59L`), `Ramsey.lean` (`83L`), `Growth.lean` (`111L`), `Lists.lean` (`193L`)** have **`0` `Classical`/`noncomputable`/`grind`** (constructively `[]`-axiom portable).
- **Module DAG Partition (`General.lean` uses all `63/63` files; `0` unused):**
  - **Engine 1 (`Cover.lean`, `31` transitive modules):** `Moments`, `Places`, `Transfer`, `Anchors`, `Quiet`, `Starts`, `Joint`, `Matrices`, `Roots`, `Closure`, `Corner`, `Powers`, `Chart`, `Linear`, `Forms`, `Dominance`, `Spans`, `Rule`, `Ramsey`, `Dense`, `Shapes`, `Correction`, `Cover`.
  - **Engine 2 (`Descent.lean`, `33` transitive modules):** `Stream`, `Plan`, `Tour`, `Segment`, `Remap`, `Real`, `Encode`, `Unfold`, `Akin`, `Lists`, `Loose`, `Sieve`, `Thin`, `Layer`, `Gauge`, `Census`, `Tally`, `Bridge`, `Recall`, `Period`, `Floor`, `Growth`, `Rates`, `Drop`, `Descent`.
  - **Legacy Quadratic Proof (`Equivalence.lean`, `13` transitive modules):** `Cube`, `Blocks`, `Kernel`, `Bounds`, `Weights`, `Separation`, `Budget`, `Presentation`, `Survey`, `Queries`, `Witness`, `Automata`, `Equivalence` (only `words`/`compare_words` imported by `General.lean`).
- **Open PR #1 (`wakamex/polyregular-lean@3832f982`, branch `squaring-instance`):** Adds `Squaring.lean` (`898L`, `0` sorry/admit/native_decide) proving squaring $w \mapsto w^{|w|}$ over `Bool` satisfies `Interpretation Bool Bool 2` (`Tagged 2`, $2^{21}$-state reader), ruling out trivial vacuity of `short_witness` and `polyregular_all`, while confirming the BKL Theorem 7 bridge remains unformalized.

### Key Formal Audit Findings (Model Faithfulness & Exact Upstream Tightening)

1. **Redundant `View.prev` Hypothesis in `General.lean` (Verified Across All 63 Files):**
   - `Automata.lean:36` defines `Test.observe v (.two s t) = (v.prev s t, none, v.less s t)`, forcing any `Interpretation` instance to compile immediate-predecessor (`prev`) into `reader`.
   - Exhaustive DAG grep proves **`Cover ∪ Descent` (`short_witness` and `polyregular_all`) NEVER references `View.prev` or `(R.read _ (.two _ _)).1`** (only `Equivalence.lean` -> `Queries.lean` uses `.prev`).
   - Splitting `OrderInterpretation` (with only `live`, `label`, `less` — the exact 3 primitives of an MSO string-to-string interpretation) strictly weakens `short_witness`'s hypothesis and shrinks concrete readers like PR #1's `Squaring.lean`.
2. **Model-to-Literature Faithfulness (`BKL Thm 7`):**
   - `Presentation.lean` + `Automata.lean` (`Slot`, `View`, `DFA`, `Interpretation`, `Tagged t`) faithfully encode arbitrary-dimension MSO string-to-string interpretations *without* extra growth bounds: `DFA.scan` ignores block boundaries except for reading `(block, offset)` marks; out-of-bounds coordinates trigger missing marks (`rank = none`); tag `0`/arity `0` serves as reserved origin (`rank = some 0`); `0`-arity tags support non-empty outputs on `w = []`; `prev` is MSO-definable via $\neg \exists z\, (t < z < s)$ (and actually unused by `General.lean`).
   - **Remaining Unformalized Gap:** The constructive compiler from standard polyregular models (MSO formulas / pebble transducers / `for`-transducers) to `(Interpretation A B d, Tagged t)` is informal (README prose only).

---

## 2. Author-Graph Expansion (`SOP-10` — `VictorTaelin`, Public `isPrivate==false`)

| Repo | Pushed | Lang | Stars | Relevance / Sibling Portal Note |
|---|---|---|---|---|
| `VictorTaelin/polyregular-lean` | `2026-12-13` | Lean | 3 | Target portal (`main@98ce848503`, `0` license, `1` open PR) |
| `VictorTaelin/sqdh-list-research` | `2026-12-03` | Lean (fork of `tuxxy/sqdh-list-research`) | 0 | Sibling Lean proofs: `SemaevCoefficientBulkSchur.lean`, `SemaevCoefficientRankDrop.lean`, `SemaevCoefficientSplitElimination.lean`, `SqDHBoundedWitnesses.lean` (Schur-complement elimination in Lean!) |
| `VictorTaelin/OptMem` | `2026-07-31` | Python | 2,785 | Binary-tree incremental memory merging (`memo wake/note/nap/recall/zoom/forget`) — sibling to Aletheia Mind Crystals (`SOP-17`) |
| `VictorTaelin/nanoproof` | `2026-05-21` | Haskell | 26 | Minimal proof assistant / kernel experiments |
| `VictorTaelin/lambda-calculus` / `lambench` | `2026-04-23..25` | Haskell/TS | 52 / 57 | Optimal lambda reduction benchmarks (sibling to higher-order `arXiv:2604.11935` boundary) |
| `VictorTaelin/gpu_bitonic_sort` | `2026-04-06` | CUDA | 21 | Fixed-network sorting kernel |

---

## 3. Stage A $\to$ Stage B Bare Mathematical Operators (`Law 5`)

Stripping all CS/automata nouns leaves **four exact mathematical operators**:

1. **$\mathcal{O}_1$ — Graded Unipotent Corner Lie/Log Chart & Zariski-Dense Ramsey Sandwich (`Corner`, `Powers`, `Chart`, `Closure`, `Dominance`, `Rule`, `Dense`):**
   - In a finite-height graded matrix ring $(\mathrm{Mat}(\iota,\mathbb{Q}), \mathrm{grade} < h)$, any $x \in \mathrm{Up}_0$ with $x^2 - x \in \mathrm{Up}_1$ yields an exact idempotent $p = 1 - (1 - x^h)^h$ (`unit c`) whose corner $\mathcal{U}_p = \{p + \nu : \nu \in p\,\mathrm{Up}_1\,p\}$ is a unipotent group with exact polynomial rational powers $\mathrm{pw}(p, y, t) = p\sum_{i=0}^{h-1}\binom{t}{i}(y-p)^i$, exact inverse $\mathrm{pw}(-1)$, and nilpotent log chart $\log_p(y) = \mathrm{slope}(p,y,0)$.
   - Ordered products $k_1^{n_1}\cdots k_m^{n_m}$ ($n_j \in \mathbb{N}^+$) whose logs stay inside $\mathrm{span}_{\mathbb{Q}}\{\log_p(k_j)\}$ are **Zariski-dense** in that subgroup (`Dominance.dominate`). Combined with Ramsey's theorem and the **Sandwich Identity** $xwy = x \cdot c(cxc)^{-1}(c(xwy)c)(cyc)^{-1}c \cdot y$, arbitrary products collapse into the Zariski closure of bounded idempotent-loop templates — **uniformly over polynomials of ALL degrees**.
2. **$\mathcal{O}_2$ — Rank-Weighted Lagrange-Root Moment Separation (`Moments`, `Anchors`, `Quiet`):**
   - Exact sequence equality $u = v$ is encoded via $\mathrm{tally}(r, c, u) = \sum_{k=1}^{|u|} \mathbf{1}_{u[k]=c}\prod_{\rho \in r}(k-\rho)$ where rank $k = \sum_{s'<s} 1$, converting nonlinear positional comparison into polynomial functionals of graded transfer matrices.
3. **$\mathcal{O}_3$ — Presburger Order-Gap-Period Quotient & Gauge-Invariant Census Elimination (`Stream`, `Gauge`, `Census`, `Tally`, `Recall`):**
   - Maps indexed by $k$-tuples in $\prod_g [0, n_g)$ whose predicates depend only on pairwise differences truncated at gap $C$ and residues $\bmod P$ (`Alike r C P`) are closed under counting queries observed through capped gauges (`Gauge.cap c`) or modular gauges (`Gauge.mod q`), with explicit threshold lift $(C', P') = (O(2^k(C + Pq^k)), Pq^k)$.
4. **$\mathcal{O}_4$ — Iterative Local-Period Thinning + Factorial LCM Sieve + Polylog Contraction (`Period`, `Thin`, `Sieve`, `Drop`, `Growth`):**
   - Any point with maximum free coordinates $j+1$ sits at a locally periodic ("dead") site of period $\le R$ via island nudging by $P$.
   - Stripping dead sites while tagging survivors by `(symbol, idx mod q, len mod q)` is losslessly separating for some $q \in [e+1, 2e+1]$ whenever $|w| < 4^e$, proved constructively in `59L` (`Sieve.lean`) via $(2e+1)! \mid d\,(e!)^2$ and $4^e(e!)^2 \le (2e+1)!$.
   - Each thinning round drops free-coordinate dimension $j+1 \to j$; after $k$ rounds, $j=0$ squashes exponents to $\mathrm{poly}(\log \nu)$, forcing **polylogarithmic contraction** $\nu \mapsto \mathrm{poly}(\log \nu)$ down to explicit `deep k T C P`.

---

## 4. Turn-0 7-Pillar Interposition & Targeted Repo Probes (`SOP-19`, `SOP-16`)

Executed `python3 -I -B tools/portal_ingest_interpose.py --title "VictorTaelin/polyregular-lean" ... --json`: **`3/7` automated pillar hits** (`pure_math_formal` score 4, `architecture_silicon` score 2, `historical_heritage` score 1; top RAG hits: `tradition:T6_mesoamerican_multiclock_synchronizers` `rrf=113/550`, `track-s259-wall-breaker-continuum` `4/37`, `track-s250-continuum-core-option2` `2/21`, `track-s71-proximity-barrier-silicon-unlock` `2/23`, `track-s144-eastasia-egypt-maya-operators` `4/49`). Full 7-pillar Law-5 exact-operator vs obstruction audit:

| Pillar / Target Repo | Exact Operator Match vs Explicit Obstruction (`Law 5`, `0` Smuggling) |
|---|---|
| **Pure Math & Formal** (`Foundation-0/{math0,continuum,ground0}`, `analytic-number-theory-chebyshev-mertens-certs`) | **EXACT TRANSFER ($\mathcal{O}_1, \mathcal{O}_4$):** `Sieve.lean` (`59L`, `0` `Classical`/`grind`) is a constructive `[]`-axiom Chebyshev central-binomial LCM lower bound portable directly to `math0` & `chebyshev-mertens-certs`. `Corner`/`Powers`/`Chart`/`Ramsey` give a zero-Mathlib graded-unipotent algebraic engine for `math0`/`continuum`. `ground0` gains a canonical provenance boundary case separating kernel-checked core (`0` sorry) from unformalized modeling bridge (BKL Thm 7). **Scope Caveat:** `Matrices` (`grind`) & `Thin` use `Classical` (`propext`, `Classical.choice`, `Quot.sound`), requiring `[DecidableEq]`/constructive porting to match our literal-`[]` axiom standard. |
| **Tokenizers & Transducers** (`bpe-unigram-viterbi-tokenizer-certs` / `opt-c11-bpe-engine` & `Moissanite-Labs/weft`) | **EXACT TRANSFER ($\mathcal{O}_1, \mathcal{O}_3, \mathcal{O}_4$):** Fixed-rule BPE (with token-healing boundary reopening `bc < ab < cd`) and Unigram-Viterbi DP are $d=1$ MSO string transducers (`OrderInterpretation A B 1`), and multi-pass pre-tokenizer+BPE+template pipelines are polyregular compositions (`BKL Cor. 8`). **Obstruction:** Direct `horizon` brute-force enumeration is non-elementary; practical verification must use Engine 1's finite Zariski-basis moment test + 1-round `Thin` skeleton instead of enumerating all strings up to `horizon`. |
| **Compact Local Intelligence** (`Moissanite-Labs/hone`, `H1–H23`) | **PARTIAL EXACT TRANSFER + OBSTRUCTION:** (a) `Thin.lean` local-period dead-site stripping is an exact lossless canonical quotient operator for `H10` (Data-Gauge Quotient) & `H22` (MDL Concept Codebooks) on discrete structured traces; (b) `Corner`/`Powers` finite-degree rational binomial powers & nilpotent $\log_p$ provide drift-free $\mathbb{Q}$-exact Lie charts for graded triangular fast-weight blocks (`H8`/`H11`). **EXPLICIT OBSTRUCTION:** `Hone`'s core continuous spherical dynamics on $S^{d-1}$ ($O(d)/SO(d)$) are non-nilpotent and have infinite unmarked profiles, so `Cover.lean` Zariski density does **NOT** transfer to continuous spherical loops without finite-state/nilpotent discretization. |
| **Looped Transformers & Control** (`Inkling-2-Mini` / `Portal 611` `arXiv:2612.12433` & `Foundation-0/bi0#5` `Schmitt-PAC`) | **EXACT TRANSFER (Discretized Regime) + SHARP WALL:** Fixed refreshed-KV loop depth $T$ on $k$-hop pointer chasing mirrors tuple/pebble dimension $d$, and finite-state `Schmitt-PAC` hysteretic switching obeys `Alike r C P` gap-period invariants. Thus equivalence of two discretized/quantized fixed-depth discrete loop controllers (`BF16`-thresholded vs `4-bit` `Schmitt-PAC`) sits inside the **decidable first-order polyregular class**, whereas higher-order self-referential meta-controllers cross straight into the `arXiv:2604.11935` **undecidability wall**. **Obstruction:** Continuous floating-point attention escapes finite unmarked profiles. |
| **Historical Heritage (`SOP-16`)** (`Foundation-0/bayt-al-hikma`, `T6` Maya, `S144` East Asia) | **EXACT SUB-OPERATOR MATCH (0 Smuggling):** `Gauge.mod` + `Tally.lift` (`P' = P q^k`) extends classical CRT / multi-clock modular synchronizers (Sunzi, Qin Jiushao, Ibn al-Haytham, Maya Dresden `260/365/584` clocks) to order-gap-period Presburger counting; `Powers.binom_pascal` / `Sieve` factorial divisibility share exact binomial-triangle recurrences with al-Karajī / al-Samawʾal. Unipotent Zariski density & polyregular descent are strictly modern (`2019–2026`). |
| **Optimization & Quantization** (`Moissanite-Labs/siliquant`) | **OBSTRUCTION (Continuous Weights):** Beyond discretized `SilInkling` loop controllers and tokenizer verification, continuous Hessian/Euclidean weight quantization (`PC-WSC`/`DRQ`/Hadamard) is non-nilpotent over $\mathbb{R}^d$; no direct operator transfer. |
| **Bio/Connectome (`S102`) & Physical (`OptiFab`)** | **`N/A` / `NO_DIRECT_TRANSFER`** (zero vocabulary smuggling). Makes `LPI-62` a pure **`SOP-28` Orthogonal Strike** (`target ∉ top-2` LLM-quant/sleep clusters!). |

---

## 5. `SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peeling

- **Future-Back Inversion (2035 Lens):** In verified program synthesis, polynomial-growth deterministic transducers are never tested by ad-hoc fuzzing or brute-force string enumeration; they are compiled to graded unipotent transfer matrices + `Alike` streams and checked via Zariski moment bases + local-period skeleton thinning.
- **Layer 1 ("Why does this defeat the non-local rank-shift obstacle of polyregular pumping?"):** Pumping breaks polyregular outputs because deleting an input loop shifts output ranks nonlinearly. Encoding equality via rank-weighted Lagrange moments turns rank shifts into polynomials over graded upper-triangular transfer matrices, where unipotent Zariski closure (`Cover`) produces ONE short idempotent-loop template independent of polynomial degree. **Buildable Yield #1:** Drop redundant `View.prev` (`OrderInterpretation`) and formalize the BKL Thm 7 compiler.
- **Layer 2 ("Why do unbounded exponents collapse on a fixed template?"):** Maximum-freedom slots (`j+1` free coords) sit at locally periodic ("dead") places (`Period`); stripping dead sites + modular tagging (`Thin`) lowers free coordinates $j+1 \to j$ while `Sieve` ($\mathrm{lcm}(e+1..2e+1) \ge 4^e$) bounds $q = O(\log \nu)$, producing polylog contraction $\nu \mapsto \mathrm{poly}(\log \nu)$ (`Drop`). **Buildable Yield #2:** Extract `[]`-axiom `Sieve`/`Ramsey`/`Corner` toolkit to `math0` & test `Thin` lossless compression on `Hone`/`Schmitt-PAC` traces.
- **Layer 3 ("Why is `horizon` non-elementary and why does order-2 break?"):** Each thinning round lifts period by $q^k$ and exponentiates gap/reach; higher-order functions (`arXiv:2604.11935`) break finite-height nilpotency ($h < \infty$) and simulate 2D tilings. **Buildable Yield #3:** Replace brute-force `horizon` enumeration with direct Zariski-basis + `Thin` algebraic testing for $d \in \{1, 2\}$ real transducers (`BPE`, `Weft`).
- **Layer 4 (Bedrock Wall — STOP per `SOP-27`):** Hits **Rice's Theorem / Halting Undecidability** (at higher-order types) and **Chebyshev/Shannon prime-density floor** ($\ln \mathrm{lcm}(1..m) \sim m$ on separating modulus $q$). Marginal buildable yield = `0`; **STOP**.

---

## 6. `SOP-22b` Braided Stage-1 Experiments (`$0.00` CPU, `SOP-28` Orthogonal)

1. **`EXP-POLY-1` (`EV/cost = 95/2`, Pure Math / FV):** Local isolated Lean `4.34.0`/`4.36.0` + `leanchecker --fresh` audit of `polyregular-lean`; prove `General.lean` holds over `prev`-free `OrderInterpretation`; extract constructive `[]`-axiom `Sieve`/`Ramsey` (+ `[DecidableEq]` `Thin`) for `Foundation-0/math0` & `chebyshev-mertens-certs`. **Kill Gate:** Fails if `leanchecker --fresh` rejects any `.olean`, if `prev` has any hidden dependency in `General`, or if extracted modules leak non-`[]` axioms.
2. **`EXP-POLY-2` (`EV/cost = 88/3`, Braid $\times$ `bpe-unigram-viterbi-tokenizer-certs` / `Weft`):** Mechanize a $d=1$ MSO/deterministic-transducer $\to$ `OrderInterpretation` compiler covering fixed-rule BPE (with boundary-reopening token healing) and test direct Zariski-basis moment equivalence on `20` equivalent vs `1`-rule-mutated BPE tables (matched nulls). **Kill Gate:** Any false positive on mutated nulls (`sensitivity < 100%`) or runtime `>10 s` CPU.
3. **`EXP-POLY-3` (`EV/cost = 76/3`, Braid `Thin`+`Sieve` $\times$ `Hone H10/H22` $\times$ `bi0#5` `Schmitt-PAC`):** Exact-integer `thin(R, q, w)` + reconstruction oracle (`3x -I` parity) benchmarked on structured `Hone` traces & discretized `Schmitt-PAC` loop-depth traces vs matched random-shuffle nulls (measuring lossless ratio, `0`-byte reconstruction error, and discrete controller equivalence). **Kill Gate (Destructive-Interference Check):** Kill if `thin` tag overhead gives `< 1.15x` net compression on structured loop traces vs matched nulls.

## 7. `SOP-23` Upstream Queue Notes (Strictly RO — DO NOT Open 3rd-Party PR!)

- Logged `VictorTaelin/polyregular-lean` in `cartography/UPSTREAM_PR_QUEUE.md` (`NEEDS_VERIFICATION`, `0` license quarantine):
  1. **U-1:** Redundant `View.prev` field in `General.lean` (`Cover ∪ Descent` has `0` uses of `.prev`; splitting `OrderInterpretation` simplifies MSO bridge and PR #1 `Squaring.lean`).
  2. **U-2:** Unformalized BKL Thm 7 (`MSO`/`for`-transducer $\to$ `OrderInterpretation`) bridge + missing repository `LICENSE` file (`license: null`).
