# Portal D — T0 excavation: `elliotglazer/coin-flips`

Seat: glazer-borel-t0. Phase-1 only. No Lean patch, no PR, no prose packaging.

Clone: `raw_t0/coin_flips/` at `4bc54d807bc8760a9c54e8f856afce2ad10ad044` (tag `v1.0.0`, branch `main` only).
PDF extract: `pdftotext -layout`, 21 pages, 1040 lines. SHA-256 of `borel-prognostics.pdf` is `9a0929589dcb783123908ad68869c29b1c1e3c22084160c80bde81e10a6c57e0`, matching `PROJECT.md`.
Oracle: `probes/borel_finite_shadow.py` (rerun exit 0 on 2027-01-01).

Verdict up front: the manuscript and the Lean file prove a qualitative Bernoulli representation. They do not prove a prediction-game determinacy theorem, and they do not supply a typed map into Vassiliev complexity, Arnold sequence complexity, NOR+Composition, `ATR_0`/Fraïssé, reversible CA, Laver tables, or the cubic solver. Cross-portal status: **HOLD_NO_PR**. Internal mathematical status: **N1**. Finite-horizon search: **N0** (the finite algebra is the obstruction the paper already names). No **N2**.

## 1. Law-1 cartography

### `elliotglazer/coin-flips`

Created 2026-12-31T16:31:28Z, pushed 2026-12-31T17:56:01Z, updated 2027-01-01T01:52:35Z. Public, not a fork, no license, 1 star, language TeX. Open issues: 0. Open PRs: 0. Tags: `v1.0.0` → `4bc54d8`. Branches: `main` only.

API commits, all 2026-12-31:

| SHA | Subject |
|---|---|
| `4bc54d8` | Complete Protocol A review and reproduce the Borel proof and its kernel checks |
| `a8b4a60` | Preserve the mathematical handoff and record the Borel and formal statement audits |
| `dec6eab` | Import the original BorelPrognostics Lean release with its audit and dependency pins |
| `8faeca0` | Preserve the supplied 21-page manuscript and its matched TeX for review |

Working tree: 202 files, no `sorry` and no `axiom` declarations in any `.lean` file.

| Area | Files |
|---|---|
| `BorelPrognostics/` | 103 (97 `.lean`: 95 library modules + `AuditBorel.lean` + `Example.lean`) |
| `research/` | 71 |
| `verification/` | 17 |
| repo root | 11 (`borel-prognostics.pdf`, `borel-prognostics.tex`, `FINDINGS.md`, `PROJECT.md`, `README.md`, `RELEASE.md`, `RESEARCH.md`, `SHA256SUMS`, `BorelPrognostics.zip`, dotfiles) |

Lean pin: `leanprover/lean4:v4.30.0`, commit `d024af099ca4bf2c86f649261ebf59565dc8c622`. Mathlib pin `c5ea00351c28e24afc9f0f84379aa41082b1188f`. On 2027-01-01 this seat installed that toolchain, fetched the Mathlib olean cache (8459 files), and ran `lake build`: **2778 jobs, success**. `lake env lean AuditBorel.lean` printed `bernoulliEquiv` depending on exactly `[propext, Classical.choice, Quot.sound]`, and the same triple for `sectionOrder_iff`, `prognostic_iff`, `nadkarni`, `deFinetti`, `augmentingMatchings`, and the other 15 audit names. `Example.lean` exited 0 with empty output. `lake env lean --run verification/lean/original/ReplayLibrary.lean` then replayed the project constants in a fresh kernel environment over the external imports: **1576 constants, 95 modules, 0 extra proof terms, kernel replay passed, 1238 theorem entries including 7 repeated statements, 2 unsafe/partial entries skipped** (`Matching.Partial.before._unsafe_rec`, `OrbitQuota.chain._unsafe_rec`). Those two are compiler-generated and are not hypotheses. A full `leanchecker --fresh` of the Mathlib import closure was not run.

`research/lean/` holds further modules outside the pinned 95 (`FINDINGS` L03). They are not part of the release claim.

### Other public repos of `elliotglazer`

GitHub user `elliotglazer`: `public_repos = 18`, account created 2024-06-07. The public listing is 18 repositories, every one `private: false`. No repository was created in January 2027. Newest is `coin-flips` (2026-12-31).

| Repo | Pushed | Open issue-field | What it is |
|---|---|---|---|
| `coin-flips` | 2026-12-31 | 0 | This portal |
| `astra-6-3-math` | 2026-12-30 | 6, all PRs | Protocol A bundle of many papers. Top level includes `cubic-surfaces`, `ultrafilter-thresholds`, `z2-ordinal-analysis`, `banach-tarski`, `solovay-analysis` |
| `cubic-rational-solubility` | 2026-12-26 | 4 (issues #1–#3, PR #4) | Decidability of rational zeros of degree ≤ 3 polynomials. README: full problem still open in that repo |
| `diophantine-z-q` | 2026-12-24 | 10 | Z is Diophantine in Q |
| `mlc-audit` | 2026-12-22 | 3 | Jaswal Mandelbrot local-connectivity audit |
| `peano-proofs` | 2026-12-22 | 0 | Restricted induction notes |
| `busy-beaver` | 2026-12-22 | 1 | |
| `prime-gaps` | 2026-12-16 | 0 | Gap bounds |
| `protocols` | 2026-12-16 | 0 | Protocol A–D |
| `ternary-goldbach` | 2026-12-16 | 2 | Ternary Goldbach, 3 standard axioms, Lean |
| `smooth-dimensions` | 2026-12-14 | 0 | Smooth Poincaré by dimension |
| `hadwiger-nelson-tree3` | 2026-12-08 | 0 | TREE(3) vs chromatic number of a finite unit-distance graph |
| `k215-pa` | 2026-11-03 | 0 | K215 halts iff ZFC is inconsistent, Metamath Zero |
| `k230-rocq` | 2026-10-20 | 0 | K230, Rocq |
| `solid-lean` | 2026-09-30 | 0 | Solidity of an idealized type theory |
| `definable-saturated` | 2026-09-19 | 0 | Definable arithmetic type with no OD presentation |
| `nf-not-wpp` | 2026-08-27 | 0 | NF: a set with more parts than points |
| `erdos501` | 2026-08-19 | 0 | |

There is no `laver` repository under this user. Laver tables show up as open PRs on `astra-6-3-math`: #2 “Making ineffective theorems effective with Laver tables”, #4 “Random endomorphisms, positive braids and the finite diagonal in Laver tables”. Glazer’s 2026-12-18 public pointer for the rank-into-rank Laver-period work is `Rogerhu12/math-preprints` `laver-tables`, a different owner.

`astra-6-3-math/ultrafilter-thresholds` is a conservativity ladder for “there is a nonprincipal ultrafilter on `V_{ω+n}`” against sentences of second-order arithmetic and `V_{ω+d}`. That is a different statement from the free ultrafilter on `ℕ` used as a hypothesis in Propositions 9.2–9.3 of the coin-flips paper.

`astra-6-3-math/cubic-surfaces` claims a decision procedure for rational zeros of rational cubics (Colliot-Thélène–Sansuc existence for smooth cubic surfaces). `cubic-rational-solubility` says, as of its 22 December 2026 snapshot and 26 December note, that the same decision problem is still open in that repo. Same author, two repos, two statuses. Neither document mentions Bernoulli prognostics.

## 2. The problem in Glazer’s terms

Source: `borel-prognostics.pdf` (21 pages, 31 December 2026) and `BorelPrognostics/Prognostics/Borel/Basic.lean`.

Sample space `Ω = 2^ℕ`. A **prognostic** on a Boolean algebra of events is a reflexive transitive relation `≼` with six axioms. None of them mentions a number, a countable union, or a strategy.

| Axiom | Statement |
|---|---|
| (P1) nontriviality | `Ω ≢ ∅` |
| (P2) positivity | `∅ ≼ E` |
| (P3) cancellation | if `D` misses both `E` and `F`, then `E ≼ F` iff `D ∪ E ≼ D ∪ F` |
| (P4) permutation invariance | `E ≡ π_* E` for every bijection `π : ℕ → ℕ` |
| (P5) weak independence | if `E` is even-supported, `F` is odd-supported, and `E ∩ F` is null, then `E` is null or `F` is null |
| (P6) conglomerability | if every even-section satisfies `E_y ≼ F_y`, then `E ≼ F` |

A **section preorder** keeps (P2), (P3), (P4), (P6) and drops (P1) and (P5). Null means `E ≡ ∅`. For `p ∈ [0,1]`, `β_p` is the Bernoulli product, endpoints included, and `E ≼_p F` means `β_p(E) ≤ β_p(F)`. For `P ⊆ [0,1]`, `≼_P` is unanimous comparison over `p ∈ P`. `B_D` is the set of sequences whose limiting frequency of ones exists and lands in `D`.

**Theorem 1.2.** `p ↦ ≼_p` is a bijection from `[0,1]` onto the prognostics on the codable Borel algebra. Totality of comparisons is a conclusion.

**Theorem 1.3.** `P ↦ ≼_P` is a bijection from the power set of `[0,1]` onto the section preorders. The inverse reads the null ideal: `P_≼ = {p : B_{{p}}` is nonnull`}`. The empty parameter set is the relation that accepts every comparison.

The paper works in ZF with **codable** Borel sets: countable operations are used only when a sequence of codes is supplied or built. `Borel` in the prose means codable Borel. Corollary 8.8 adds countable choice for sets of reals to get ordinary `σ`-additivity of the representing law. The Feferman–Levy discussion in `research/december31/savage-totality-and-zf-sigma-additivity-boundary.md` says why that extra choice is doing work: if the reals are a countable union of countable sets, Cantor space is a countable disjoint union of individually codable `β_p`-null sets.

What this is not, inside this repository: Gale–Stewart games, Borel determinacy, a predictor that names the next bit, Baire-category games, Ramsey theory, Laver tables, or a transfinite rank hierarchy of strategies. A separate Glazer remark on 2026-12-31 about a Borel predictor for measurable functions (countably many past values, almost every `t`) is not a file in this repo. Ultrafilters appear only as an extra assumption in the counterexamples of §9.4–9.5, when conglomerability is dropped. de Finetti’s theorem is cited as the contrasting numerical fact: an exchangeable probability is a mixture, whereas Theorem 1.3 is unanimous comparison across a set of biases, with no mixing measure.

### Bare operator chain (the printed proof)

1. **Coded calculus (Lemma 3.1).** Cylinder masses, injective coordinate selections, and even/odd integration are computed in `L[c]` and transferred by open/closed certificates plus a Shoenfield argument that the paper says goes through in ZF.
2. **Strong law by a fourth moment (display (4)).** Centered sum `S_n`. `E(S_n − np)^4 ≤ n + 6 C(n,2) ≤ 3n^2`, hence `β_p(|S_n/n − p| ≥ ε) ≤ 3/(ε^4 n^2)`. So `β_p(B_D) = 1_D(p)`.
3. **Null ideal (Theorems 5.3, 6.5).** On co-infinite copies, spreadability is available. Universally null saturations are compressible. The defect is killed by a six-track counting argument (five tracks are said to fail the pair count). Nadkarni / published Borel compression, with an internal substitute in `verification/ORBIT.md`, puts `I_B ⊆ I_≼`.
4. **One matching for every bias (Lemma 7.2–7.5, Proposition 7.6).** A Borel bipartite graph given by finitely many invertible maps has one augmenting-path matching, built with no probability chosen. Expansion uses the left action of the free group `F_2` on itself: the averaging operator of the four generators has norm at most `ρ = √3 / 2` on mean-zero `L^2(β_p)`. Words of length ≤ 20 satisfy `(3/4)^20 ≤ 1/256`, and `β_p(QY) ≥ min{8 β_p(Y), 15/16}`. Equal Bernoulli profiles imply equivalence. No totality is used.
5. **Dominance (Theorem 7.1).** If `β_p(E) ≤ β_p(F)` for every `p`, Lemma 3.3 cuts a subset of `F` with the same profile, so `E ≼ F`.
6. **Reconstruction (Lemmas 8.1–8.3, Theorem 1.3).** Nullity of `A` is nullity of `B_{S_A}`. Comparisons are null tests of `{p : β_p(E) > β_p(F)}`.
7. **Selector (Proposition 8.6, Theorem 1.2).** `(WI)` holds for `≼_P` iff `|P| ≤ 1`. Nontriviality kills `P = ∅`.

Corollary 8.7: for a nontrivial section preorder, weak independence, totality, and a single Bernoulli law are equivalent. Corollary 8.9: finite-permutation-invariant Borel events modulo nullity recover the relative Borel algebra of `P`; a countable family of rational half-events can replace the full `(WI)` axiom.

## 3. `Characterization.lean` — what is proved

File: `BorelPrognostics/Prognostics/Borel/Characterization.lean` (97 lines). It imports `Matching`, `NullComplete`, `SelectionCharacterization`, `SelectionSupport`, `RepresentationReconstruction`.

Definitions in `Basic.lean` match Definition 1.1. `SectionOrder` is (P2)+(P3)+(P4)+(P6) plus reflexivity and transitivity on measurable events. `Prognostic` extends it by `¬ Null r Set.univ` and `WeakIndependence`. `Bias := Set.Icc (0:ℝ) 1`. `bern p` is the infinite product of the two-point measure `p·δ_true + (1-p)·δ_false`.

| Lean theorem | Paper statement |
|---|---|
| `sectionOrder_iff` | Theorem 1.3: `SectionOrder r ↔ ∃! P, Represents r P` |
| `prognostic_iff` | Theorem 1.2, including endpoints 0 and 1 |
| `bernoulliEquiv : Bias ≃ BorelPrognostic` | the bijection `p ↦ ≼_p` on relations restricted to measurable events |
| `sectionPreorders : (Set Bias)ᵒᵈ ≃o BorelSectionOrder` | larger bias sets impose more inequalities, so the parameter order is reversed |
| `without_nontriviality` | `(WI)` iff the order is indiscriminate or a single bias |
| `empirical_identification` | the bias is the unique `q` with `frequencySet q` nonnull, and that set is conull |
| `bernoulli_dominance` | a section preorder extends unanimous comparison over all biases |

`Example.lean` is the one-line witness `example : Bias ≃ BorelPrognostic := bernoulliEquiv`.

Sorry count in the clone: **0**. Project `axiom` declarations: **0**. The author’s `#print axioms` record for `sectionOrder_iff`, `bernoulliEquiv`, and the rest of the audit list is exactly `propext`, `Classical.choice`, `Quot.sound`.

### The scope gap (H05, L02), read from the repo

This is a genuine Mathlib formalization of the classical statement. It is not a formalization of the paper’s ZF-with-codes argument.

- `FINDINGS` L02: the Lean development “treats the earlier Borel classification in the ordinary Mathlib setting. Its transitive axioms include classical choice. It cannot serve as a formal proof in ZF.”
- `FINDINGS` H05 and Corollary 8.8: ordinary `σ`-additivity for an arbitrary sequence of individually codable events uses countable choice for sets of reals. The main representation does not.
- `RELEASE.md`: “The manuscript uses codable events. … The original Lean project uses the ordinary Mathlib measurable space and classical choice.”
- `board_measurableSpace_eq_borel` identifies the product `σ`-algebra on `ℕ → Bool` with the Borel `σ`-algebra of that type. In Mathlib that is the classical measurable space, not a code tree.

No hidden custom axiom turned up in the 97 project files. The choice is the ambient one, and the author flags it. `research/lean/` is a larger unpinned companion (L03) and is outside this claim.

## 4. Finite shadows (oracle)

`probes/borel_finite_shadow.py` uses only `Fraction`. Result of the rerun: `PASS`.

### Fourth-moment bound, Lemma-level

For `n ≤ 10` and `p ∈ {1/2, 1/4, 3/4, 1/10}`, the exact `E(S_n − np)^4` is at most `n + 3n(n−1) = 3n^2 − 2n`. The paper’s `3n^2` is the stated convenient majorant. The tail `3/(ε^4 n^2)` follows from that majorant by Markov on the fourth moment. This checks the inequality the strong-law display uses. It does not check the coded Borel–Cantelli bookkeeping.

### Expansion constants, Lemma 7.3

`(3/4)^20 = 3486784401/1099511627776 < 1/256`, since `3486784401 · 256 = 892616806656 < 1099511627776`.

At `u = 1/16` and `ρ^{40} ≤ 1/256`, the Cauchy–Schwarz denominator is exactly `271/4096`. The paper’s `17/256` is a strict upper bound: `17/256 − 271/4096 = 1/4096`. The resulting ratio is exactly `256/271 > 15/16`. With the exact `(3/4)^20` in place of `1/256`, the same corner is still above `256/271` and above `15/16`. The printed numerical skeleton holds.

### Conglomerability is not exchangeability

Interior mixture `μ = (β_{1/4} + β_{3/4})/2`, the §2 example. On the first two bits, `μ({x_0 = x_1}) = 5/8` and `μ({x_0 = 1}) = 1/2`. For each fixed odd bit `y_0`, both sections `{x_0 = y_0}` and `{x_0 = 1}` have `μ`-mass `1/2`. Sectionwise ties, global failure of (P6). The law is exchangeable.

Endpoint mixture `μ = (δ_{0^ℕ} + δ_{1^ℕ})/2`, §9.3. `μ({x_0 = x_1}) = 1`, `μ({x_0 = 1}) = 1/2`, and every corresponding section has mass `1/2`.

### Finite-coordinate algebra does not select a bias (Proposition 9.1)

On the algebra of all subsets of `{0,1}^3` (256 events, `C(256,2) = 32640` pairs):

| Order | Null events | Incomparable pairs | (WI) failures on even/odd supports | heads vs tails |
|---|---|---|---|---|
| `≼_{1/4}` | only `∅` | 0 | 0 | `1/4 < 3/4` |
| `≼_{{1/4,3/4}}` | only `∅` | 12998 | 0 | incomparable |

Weak independence holds on this finite algebra for the two-bias order because the only null event is empty, so a null intersection of an even-supported event and an odd-supported event forces one of them empty. The same order is not total. Definition 1.1 does not assume totality, so the restriction is a prognostic on the finite-coordinate algebra and is not induced by one `p`. The empirical events that separate `1/4` from `3/4` in Proposition 8.6 use infinitely many coordinates. That is why the Borel domain is a hypothesis of Theorems 1.2–1.3.

Infinitesimal wall at the end of §9, checked on the real side: `(n+1)` heads versus `n` tails. At `p = 1/2` the inequality `(1/2)^{n+1} < (1/2)^n` holds for every `n ≥ 1`, which is the standard part of the `p = 1/2 + ε` field example. For a real `p = 51/100 > 1/2` the inequality reverses at `n = 17`. No single real `p > 1/2` preserves the whole family of field comparisons. Existence over `ℝ` is doing work that a finite product of field elements does not.

### Kraft–Pratt–Seidenberg, the finite de Finetti obstruction the paper cites

Published quadruple (Kraft–Pratt–Seidenberg 1959, as recorded by Conder–Slinko, Example 4), characteristic differences:

```
{1,3} ≻ {2,4,5}     ( 1,-1, 1,-1,-1)
{2,4} ≻ {1,5}       (-1, 1, 0, 1,-1)
{2,5} ≻ {3,4}       ( 0, 1,-1,-1, 1)
{4,5} ≻ {2}         ( 0,-1, 0, 1, 1)
```

These four vectors sum to 0, so no real weight is strictly positive on all of them. Closing under sums that stay in `{-1,0,1}^5`, together with the atom chain `1 ≻ 2 ≻ 3 ≻ 4 ≻ 5 ≻ ∅`, stays consistent. Backtracking extends it to a discrete cone of size 121, which is a complete linear comparative probability on a 5-element set (one of `v, −v` for each of the 242 nonzero points of the cube). De Finetti cancellation plus totality still does not yield an additive probability. The paper cites this phenomenon; the oracle exhibits one concrete order.

Neon’s weights `w = (7,11,12,17,20)` on atoms `(a,b,c,d,e)` have 32 distinct subset sums (sum of atoms `67`). The unique adjacent transposition is `{c,e}` (sum 32) against `{a,b,d}` (sum 35): nothing has sum 33 or 34. Declaring `{a,b,d} < {c,e}` and keeping every other pair in weight order gives **0** transitivity failures and **0** cancellation mismatches across all disjoint addends. The four strict inequalities

```
{a,b,d} < {c,e},  {d} < {a,b},  {b,c} < {a,d},  {a,e} < {b,d}
```

have characteristic differences summing to 0, so this order is another C4 witness. With the alphabetical atom chain `a ≻ b ≻ c ≻ d ≻ e` the four neon vectors do **not** form a consistent cone (the closure already contains a vector and its negative). Some relabeling does. The published quadruple is the one that sits on the standard decreasing chain without a relabel.

Neither finite witness is a new theorem. Both say the same thing the manuscript says in §9: the six axioms on a finite or finite-coordinate algebra do not give Theorem 1.2.

### N2 test

No finite-horizon breakthrough appeared. The 3-bit unanimous order satisfies the qualitative axioms available at that depth and refuses a unique bias. The 5-atom orders satisfy de Finetti’s axioms and refuse an additive real weight. The transfinite content of the paper is the passage through codable Borel events, one bias-uniform matching, and frequency events `B_{{p}}`. That passage is already the statement of Theorems 1.2–1.3. Tag: **N0** on the finite search, **N1** on the portal as a verified representation theorem with a documented choice gap. **No N2.**

## 5. Law 5 — collisions asked for, and the refusals

A bridge counts only with an explicit typed map or a shared obstruction that both sides prove. Keyword contact is recorded so it is not reused.

### (a) Vassiliev topological complexity, Arnold sequence complexity

**REFUSE.**

Vassiliev `TC_alg` grades the branching of an algorithm that decides a stratified problem. Arnold’s sequence complexity (sails, continued-fraction periods, or the `A_n` jet stratification) grades singularities or orbits of sequences of diffeomorphisms.

A prognostic is a preorder on events. The object `bernoulliEquiv` has type `Bias ≃ BorelPrognostic`, that is `Set.Icc (0:ℝ) 1 ≃ {relations on measurable subsets of ℕ → Bool}`. There is no algorithm, no discriminant hypersurface, and no jet in that type.

The nearest printed analytic estimate is Lemma 7.3: the Cayley graph of `F_2`, operator norm `√3/2` on the mean-zero subspace, ball of radius 20. That estimate is a hypothesis for the expansion condition (8) in the matching lemma. It is an internal bound of one proof. It does not equal `TC_alg(d)`, and it does not identify a discriminant component with a set of biases.

Shared words that do not survive: “prediction”, “branching”, “tree”, “hierarchy”. The augmenting-path tree is a search tree for a matching in a Borel graph. It is not a decision tree whose depth is an invariant of a semialgebraic set.

### (b) NOR+Composition (`I_1` / Swarm AC), `ATR_0` / Fraïssé (`LPI-471`), reversible CA (`math0` #632–#638, `weft-loom` #104)

**REFUSE** all three. One near-miss is spelled out so the refusal can be checked.

NOR+Composition is a two-operation signature. The prognostic signature is a Boolean algebra plus a preorder, with cancellation, a `Sym(ℕ)` action, a section quantifier, and a primeness condition on the even/odd null ideal. No translation between those signatures is written in this repo or forced by the theorems.

`ATR_0` is the reverse-math strength of clopen determinacy and arithmetical transfinite recursion. This paper does not prove determinacy. Its descriptive-set-theory input is absoluteness for coded measures and a compression theorem for a countable Borel equivalence relation generated by finite coordinate permutations. The classification output is a set of real biases, not a well-founded recursive rank and not a Fraïssé limit. `Sym(ℕ)` is the symmetry of the empty-language infinite set. That is the ambient group of (P4), already fully used inside the proof, and it is not a map to the Fraïssé theory of `LPI-471`.

Near-miss, refused: Nadkarni compressibility versus an information-erasure wall. The paper proves, in substance, that a Borel set saturated under finite coordinate permutations is order-null for every section preorder exactly when it is `β_p`-null for every `p`. The mechanism is a Borel injection of the saturation into itself with a defect meeting every orbit. A reversible cellular automaton is a shift-commuting local bijection on a different alphabet configuration space. The obstruction proved here is “invariant positive measure forbids a Borel compression.” The obstruction in the CA wall is “a local reversible rule does not delete information.” Same English verb, different group, different locality, different conclusion. No commuting square is available.

The order anti-isomorphism `(Set Bias)ᵒᵈ ≃o BorelSectionOrder` is internal. Intersection over a larger set of biases yields a smaller relation. That reversal has no NOR.

### (c) Earlier Glazer Laver-table / rational-cubic portal

**REFUSE.**

`coin-flips` contains no Laver table, no braid, and no cubic form. Laver material under this user is `astra-6-3-math` PRs #2 and #4, plus the off-account tree `Rogerhu12/math-preprints/laver-tables`. Those statements are about periods and endomorphisms of Laver tables and, in the public discussion, rank-into-rank strength. Theorem 1.2 is a bijection `[0,1] ≃ {prognostics}`.

The cubic repos are about rational zeros of degree-3 polynomials, Prym varieties, Selmer groups, and Brauer–Manin conditions. `cubic-rational-solubility` still lists open cases (issues #1–#3). `astra` `cubic-surfaces` claims a decision theorem. Whichever status is right, the typed output is a bit “has a rational point”, not a bias `p ∈ [0,1]` and not a preorder on `2^ℕ`.

Same owner is not a morphism.

### Also refused, because the seat prompt invited them

| Tempting sentence | Why it fails |
|---|---|
| Borel prognostics ↔ Borel–Écalle resurgence | Écalle’s Borel transform is a function-space isomorphism. This Borel is the `σ`-algebra of `2^ℕ`. |
| Prognostics ↔ cosmic-censorship branching or Arnold caustics in `VacuumWaveFocusing` | No event of `2^ℕ` is sent to a spacetime extension or a caustic. |
| `(WI)` ↔ a primeness axiom in Swarm AC | Both use the word “prime” for an ideal. The ideal here is the null ideal of a specific preorder on one algebra. |
| Ultrafilter counterexample ↔ `ultrafilter-thresholds` | Prop 9.2 assumes one free ultrafilter on `ℕ` to build a preorder that fails (P6). The Astra note classifies conservativity of ultrafilters on `V_{ω+n}`. |
| `F_2` expansion ↔ Vassiliev’s 4-regular diagrams or Arnold’s `A_2` | `√3/2` is the norm of an average of four translations. It is not a Coxeter number and not a caustic codimension. |

## 6. What would change the verdict

A typed map would have to send, at least, either `Bias ≃ BorelPrognostic` or the expansion hypothesis (8) onto an invariant the other portal already computes, and a finite check would have to agree on both sides.

Concrete falsifiers of the reading in this note:

- A `sorry`, a project `axiom`, or a theorem in `Characterization.lean` whose statement is not Theorem 1.2 or 1.3. Source read on this clone: none.
- A Lean replay whose axiom footprint is larger than `{Quot.sound, Classical.choice, propext}`. The 2027-01-01 replay of `bernoulliEquiv` and the project kernel replay printed only those three. A fourth axiom would reopen L02 rather than create a bridge.
- A finite `n` on which `≼_{{1/4,3/4}}` either makes a nonempty finite-coordinate event null, or makes heads comparable to tails. The `n = 3` oracle says neither.
- An additive weight vector strictly positive on the four published KPS vectors. Impossible: they sum to 0.
- A definition, in this repository, of a game, a Laver table, a cubic form, or a Vassiliev class. Grep of the clone: none of those subjects is present except the ordinary word “ultrafilter” inside §9.

## 7. Seat verdict

| Item | Tag | Disposition |
|---|---|---|
| Theorems 1.2 and 1.3 as qualitative Bernoulli representation | N1 | Real, in the author’s terms. Prose argument is the ZF-code proof. |
| `Characterization.lean` classical formalization | N1 | Built and kernel-replayed on this machine (Lean 4.30.0, 2778 jobs, 1576 constants). `Bias ≃ BorelPrognostic`. Axioms `{propext, Classical.choice, Quot.sound}`. Does not discharge the ZF claim. |
| Finite / transfinite breakthrough beyond the paper | N0 | Oracle agrees with §9 and with KPS. |
| Bridge to Vassiliev `TC` or Arnold sequence complexity | N0 | HOLD_NO_PR |
| Bridge to NOR+Composition, `ATR_0`/Fraïssé, reversible CA | N0 | HOLD_NO_PR. Nadkarni near-miss refused. |
| Bridge to Laver tables or the cubic solver | N0 | HOLD_NO_PR. Separate repos, separate types. |

Portal D is a finished representation theorem with an honestly documented choice gap. It is not an unlock for `LPI-495`.
