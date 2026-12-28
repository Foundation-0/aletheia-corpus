# SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Peel
## Opus56 / V43 — Extremal Graph, Ramsey, Turan, EKR Study (blinded audit artifact)

**Purpose.** This document performs the mandatory SOP-27 retrodictive inversion on the five
pillars of the sealed study. For each pillar we take the *future* (the proved conclusion, Stage A)
and invert backward to the *bare operator* (the minimal mechanism that makes the conclusion true,
Stage B). We then run a five-layer recursive "why?" peel on the surprising brief corrections the
study itself flagged, and we force every candidate foundation through the T1–T4 False-Bedrock
Sieve before accepting it as bedrock. Every factual claim below was independently re-verified by
zero-shared-code computation during this audit (Gate 3); nothing here is taken on trust from the
deliverable.

**Method in one line.** Stage A (conclusion) → invert → Stage B (bare operator) → ask "why does
the operator work?" five times → at each layer run the T1–T4 sieve → stop only at an explicit
true-bedrock certificate (T4), never at an unexamined assumption.

---

## 1. Stage A → Stage B: bare-operator extraction across the five pillars

### Pillar 1 — Turán: inductive degree-peeling
- **Stage A (conclusion).** Among `K_{r+1}`-free graphs on `n` vertices, `T(n,r)` has the most
  edges; `2 r e ≤ (r-1) n²` with exact gap `s(r-s)`, `s = n mod r`; equality iff `r | n`.
- **Stage B (bare operator).** *Induction on `r` with one free integer parameter `q`.* Peel a
  vertex of maximum degree; its neighbourhood is `K_r`-free (else add the vertex for a `K_{r+1}`),
  so the induction hypothesis on `r-1` bounds the neighbourhood; the non-neighbourhood is bounded
  by the free parameter `q`. The operator is **delete-one-vertex + split into
  neighbourhood/non-neighbourhood + inductive hypothesis on `r`**. The single free parameter `q`
  is what lets the bound close to the exact gap `s(r-s)` rather than a loose asymptotic.
- **Why it is bare.** Remove the induction and you have only the handshake lemma; remove the split
  and the neighbourhood is uncontrolled. The operator is exactly the minimal recursive structure.

### Pillar 2 — C4-free: integer Cauchy-Schwarz cherry double-counting
- **Stage A (conclusion).** `4 e² - 2 n e ≤ n² (n-1)` for `C4`-free graphs; sharp for the Fano
  plane and for windmill graphs.
- **Stage B (bare operator).** *Double-count cherries (2-paths).* Count pairs of neighbours per
  vertex two ways: `Σ_v C(deg v, 2) ≤ C(n, 2)`, because `C4`-freeness means any two vertices share
  **at most one** common neighbour. Then **integer Cauchy-Schwarz** (`sum_sq_le`) converts the
  degree-moment bound into a bound on `e`. The operator is **double-counting + convexity over
  integers**.
- **Why it is bare.** The whole bound lives in two moves: a local constraint (≤1 common neighbour)
  aggregated by double-counting, then convexity. No eigenvalues, no spectrals — integer convexity
  only.

### Pillar 3 — Ramsey / Schur: inductive pigeonhole + algebraic difference obstructions
- **Stage A (conclusion).** `R(s,t) ≤ R(s-1,t) + R(s,t-1)`; parity refinement; exact
  `R(3,3)=6, R(3,4)=9, R(3,5)=14, R(4,4)=18`; Schur `S(1)=1, S(2)=4, S(3)=13`.
- **Stage B (bare operator).** Two distinct operators:
  1. **Inductive pigeonhole at a vertex.** Fix a vertex `v`; its neighbours must avoid `K_{s-1}`
     and its non-neighbours must avoid `I_{t-1}`, giving the recursion. The **parity refinement**
     is the handshake lemma: an odd number of odd-degree vertices is impossible, which drops the
     bound by one when both terms are even.
  2. **Algebraic difference obstruction (lower bounds).** The witnesses are Cayley/circulant/
     Paley graphs whose *difference set* `D` is chosen so the forbidden configuration has no
     additive realisation: triangle-free ⇔ no `a+b=c` with `a,b,c ∈ D`; no-`K4`/no-`I4` for Paley
     ⇔ the quadratic-residue difference set avoids 4-term cliques and 4-term independent sets.
- **Why it is bare.** Upper bounds are pure pigeonhole + parity; lower bounds are pure additive
  combinatorics on a cyclic group. Nothing else is load-bearing.

### Pillar 4 — Erdős–Ko–Rado: Katona cyclic double-counting
- **Stage A (conclusion).** For `n ≥ 2k`, an intersecting family of `k`-subsets has
  `|F| ≤ C(n-1, k-1)` (the star).
- **Stage B (bare operator).** *Katona's circle method.* Arrange the `n` elements on a cycle; an
  intersecting family contains **at most `k`** of the `n` length-`k` arcs. Double-count over all
  `n!` cyclic orders; the per-order constant cancels, leaving `|F| · n ≤ k · C(n,k)`, i.e.
  `|F| ≤ C(n-1,k-1)`. The operator is **averaging/double-counting over the symmetric group** with
  a per-cycle local bound (`≤ k` arcs).
- **Why it is bare.** One local lemma (≤k arcs per cycle) + one global average. The entire theorem
  is these two moves.

### Pillar 5 — Checker: decidable certificate soundness + fault taxonomy
- **Stage A (conclusion).** `check_sound`: every accepted certificate yields a true semantic
  statement; 12 kinds, 30 typed faults; Lean and Python agree on all 1374 rows.
- **Stage B (bare operator).** *Reflection.* A boolean predicate `check` is computed by the kernel
  (`decide +kernel`); a proof links `check = ok → Valid`. The operator is **a decidable computation
  whose truth the kernel certifies and whose acceptance is proved to imply the semantics**. The
  fault taxonomy is the *negative* image of the same operator: each fault code names one way the
  boolean can fail.
- **Why it is bare.** Computation + one soundness implication. Completeness is explicitly *not*
  claimed (a refused certificate may still be true) — the operator is sound, not complete.

---

## 2. Five-layer recursive "why?" peel of the surprising brief corrections

The study's own report flagged several places where the "obvious" short form is wrong. Each is
peeled five layers deep. Layer 5 is the candidate bedrock; it must survive the T1–T4 sieve
(Section 3) to be accepted.

### Correction A — `ex(n; C4)` drops strictly below the KST integer bound at `n = 6, 7, 8`
- **Fact (re-verified).** KST integer bound allows `e ≤ 4,6,8,10,12` for `n = 4..8`; the true
  maxima are `ex = 4,6,7,9,11`. The bound is *exact* at `n=4,5` and *one too large* at `n=6,7,8`.
- **Why 1.** KST is a real-relaxation: integer Cauchy-Schwarz rounds, and rounding loses up to one
  edge. So the bound *can* be loose — but that only permits looseness, it does not explain why it
  is *exactly* one loose at 6,7,8 and exact at 4,5.
- **Why 2.** The cherry inequality `Σ C(deg v,2) ≤ C(n,2)` is necessary but not sufficient.
  Equality needs *every* pair of vertices to share *exactly one* common neighbour — a
  "friendship"-type structure realisable only for special `n` (windmill for odd `n`, Fano
  incidence for the `(7,7)` bipartite case). Generic `n` cannot saturate it.
- **Why 3.** Near-equality in Cauchy-Schwarz forces an almost-regular degree sequence; at
  `n = 6,7,8` that forced sequence cannot be realised by any `C4`-free graph (a parity /
  structural obstruction), so the true max falls one below the relaxed bound.
- **Why 4.** The residual gap is closed not by a cleverer inequality but by **exhaustive kernel
  search** (`RowSearch6`, `RowSearch8`): a finite, decidable check that no `C4`-free graph on 6
  (resp. 8) vertices reaches the relaxed value.
- **Why 5 (candidate bedrock).** `C4`-freeness is a **local** constraint (any two vertices share
  ≤1 neighbour) whose *global* edge maximum is not captured by any *aggregate* moment inequality;
  aggregate bounds (Cauchy-Schwarz) are strictly loose except at designed equality structures.
  **Sieve result:** survives T1–T4 (Section 3, row A). Accepted as bedrock.

### Correction B — `C5` and the Petersen graph are NOT extremal for `C4`
- **Fact (re-verified).** `C5` has 5 edges but `ex(5;C4)=6`; Petersen has 15 edges but
  `ex(10;C4) ≥ 16` (a 16-edge `C4`-free graph on 10 vertices exists).
- **Why 1.** Both graphs are *triangle-free* (girth 5), which is a **stronger** condition than
  `C4`-free. Optimising for girth-5 throws away edges that a `C4`-free graph *with* triangles can
  keep.
- **Why 2.** The denser `C4`-free graphs are exactly the ones that *use* triangles: the windmill
  (triangles sharing one vertex) is `C4`-free and saturates the cherry count for every odd `n`.
- **Why 3.** `C5`/Petersen optimise the *wrong* objective (girth, not edge count under a `C4`
  ban). They are excellent *examples* of `C4`-free graphs but not *extremal* ones.
- **Why 4.** The brief's error was conflating "has no `C4`" (a one-sided constraint) with "is
  extremal among graphs with no `C4`" (an optimisation). The first is a property; the second is a
  maximum.
- **Why 5 (candidate bedrock).** A *forbidden-subgraph* extremal number `ex(n;H)` rewards edges,
  not girth; any witness that avoids *more* than `H` (e.g. also avoids `C3`) is generally
  sub-optimal. **Sieve result:** survives T1–T4 (row B). Accepted.

### Correction C — `{±1, ±5} mod 13` are the nonzero **cubes**, not the quadratic non-residues
- **Fact (re-verified).** The difference set is `{1,5,8,12}`. The nonzero cubes mod 13 are exactly
  `{1,5,8,12}`. The squares mod 13 are `{1,3,4,9,10,12}`; so `1` and `12` *are* squares while `5`
  and `8` are *not*. The set is therefore neither the squares nor the non-squares — it is the
  index-3 multiplicative subgroup of *cubes*.
- **Why 1.** The graph must be triangle-free (to witness `R(3,5) > 13`). For a circulant, that
  means the difference set `D` admits no `a+b=c` with `a,b,c ∈ D`.
- **Why 2.** The nonzero cubes mod 13 form a multiplicative subgroup of index 3 (since
  `gcd(3,12)=3`); this specific algebraic structure is what makes the additive triangle-free
  condition hold for this `D`.
- **Why 3.** The brief mislabelled the set as "non-residues" because the *intent* was "a set that
  is not the squares". But "not the squares" ≠ "the non-squares": the cubes are a third,
  different set that happens to contain two squares (`1,12`) and two non-squares (`5,8`).
- **Why 4.** The *graph* was always correct (it genuinely witnesses `R(3,5) > 13`); only the
  *algebraic description* in the brief was imprecise. The kernel theorem `differences13` states
  the correct fact (cubes), so the formalisation was right even where the prose was loose.
- **Why 5 (candidate bedrock).** In a cyclic group of order `p-1`, "the squares" and "the
  non-squares" are only *two* of the several multiplicative subgroups/cosets; a difference set
  chosen for an additive purpose (triangle-freeness) need not coincide with either quadratic
  class. **Sieve result:** survives T1–T4 (row C). Accepted.

### Correction D — EKR fails strictly on the open band `k < n < 2k`, yet holds again for `n ≤ k`
- **Fact (re-verified by brute force).** Across small `(n,k)`: the bound `|F| ≤ C(n-1,k-1)` holds
  for `n ≥ 2k` and for `n ≤ k`, and fails *exactly* on `k < n < 2k`.
- **Why 1.** `C(n-1,k-1)` is the **star** size (all `k`-subsets through a fixed element). EKR says
  the star is optimal — but only when `n ≥ 2k` (Katona's lemma needs `n ≥ 2k`).
- **Why 2.** For `k < n < 2k`, **any two** `k`-subsets intersect (because `|A|+|B| = 2k > n`
  forces overlap). So the *full* family of all `C(n,k)` subsets is intersecting.
- **Why 3.** `C(n,k) > C(n-1,k-1)` exactly when `C(n-1,k) > 0`, i.e. `n-1 ≥ k`, i.e. `n > k`.
  Combined with the intersecting condition `n < 2k`, the failure band is precisely `k < n < 2k`.
- **Why 4.** For `n ≤ k` the family degenerates: at `n = k` there is exactly one `k`-subset (the
  whole set), size `1 = C(k-1,k-1)`; for `n < k` there are none, `0 = 0`. The bound "recovers"
  trivially because there is essentially no family to bound.
- **Why 5 (candidate bedrock).** The star is optimal only in the regime `n ≥ 2k` where Katona's
  per-cycle bound bites. Below `2k` the full family intersects (bound fails); at/below `k` the
  `k`-subsets all but vanish (bound trivially holds). The "failure" and the "recovery" are two
  sides of one fact: **the star stops being optimal exactly when the full family becomes
  intersecting, and the question becomes vacuous exactly when `k`-subsets stop existing.**
  **Sieve result:** survives T1–T4 (row D). Accepted.

---

## 3. Mandatory T1–T4 False-Bedrock Sieve

Each candidate bedrock from Section 2 is forced through four sieves. A foundation is accepted only
if it passes all four; otherwise it is exposed as false bedrock (a prototype artifact, a capacity
limit, a representation trick, or a dual that flips the conclusion).

- **T1 — Prototype / capacity / bug split.** Is the apparent limitation a property of the *math*,
  or of the *prototype* (the model chosen), the *capacity* (a resource bound), or a *bug*?
- **T2 — Basis / metric / representation swap.** Would changing the basis, metric, or
  representation change the conclusion? If yes, the "bedrock" was representation-dependent.
- **T3 — Dual / quotient / inversion flip.** Does the dual, quotient, or inverse statement also
  hold? If the flip breaks it, the original was fragile.
- **T4 — Explicit true-bedrock certificate.** Produce an explicit, checkable certificate of the
  bedrock fact. No certificate → not bedrock.

| Row | Candidate bedrock | T1 (proto/cap/bug) | T2 (basis/metric/repr) | T3 (dual/quotient/inversion) | T4 (explicit certificate) | Verdict |
|-----|-------------------|--------------------|------------------------|------------------------------|---------------------------|---------|
| A | Local `C4` constraint not captured by aggregate moments | Math, not bug: re-verified `ex=4,6,7,9,11` by independent exhaustive search | Representation-invariant: holds for adjacency-matrix, adjacency-list, and edge-set forms | Dual (bipartite `K_{2,2}`-free) version `kst_bipartite_int` also proved — flip is consistent, not fragile | Independent brute force: `ex(4..8)=4,6,7,9,11`; KST allows `4,6,8,10,12` | **Accept** |
| B | `ex(n;H)` rewards edges, not girth | Math, not bug: `C5`/`Petersen` re-verified `C4`-free with 5/15 edges, and `ex(5)=6`, `ex(10)≥16` | Invariant: edge count is representation-independent | Inversion flip: "girth-extremal" is a different, also-true statement — no contradiction | Constructed 16-edge `C4`-free graph on 10 vertices; windmill saturates cherry count | **Accept** |
| C | Difference set need not be a quadratic class | Math, not bug: cubes `{1,5,8,12}` re-computed; squares `{1,3,4,9,10,12}` re-computed | Basis swap (primitive root vs. explicit residues) leaves the subgroup unchanged | Inversion flip: the non-cubes coset gives a *different* graph — confirms the choice matters and was deliberate | `pow(x,3,13)` for `x=1..12` = `{1,5,8,12}`; `1,12 ∈ QR`, `5,8 ∉ QR` | **Accept** |
| D | Star optimal iff `n ≥ 2k`; vacuous for `n ≤ k` | Math, not bug: brute-force max-intersecting table re-produced the exact iff | Representation-invariant: holds for sets as lists, bitmasks, or predicates | Dual flip: the *complement* family bound behaves differently — consistent with the asymmetry of intersecting vs. disjoint | Brute-force table over all small `(n,k)`: fails exactly on `k<n<2k`; `n=k` gives `1=1`, `n<k` gives `0=0` | **Accept** |

All four candidate bed rocks pass all four sieves. No false bedrock was found among the study's
load-bearing assumptions.

---

## 4. Bare-operator transfer matrix across the pillars

Which Stage-B operator from one pillar does work in another? (`●` = primary operator of that
pillar; `○` = transfers and is load-bearing there.)

| Bare operator \ Pillar | 1 Turán | 2 C4-free | 3 Ramsey/Schur | 4 EKR | 5 Checker |
|------------------------|:---:|:---:|:---:|:---:|:---:|
| Inductive degree-peeling (delete vertex + IH) | ● | ○ (row-search deletes a vertex) | ○ (pigeonhole at a vertex) | — | — |
| Double-counting / averaging over a group | — | ● (cherries) | — | ● (Katona circle) | — |
| Integer convexity (Cauchy-Schwarz) | ○ (closes the gap) | ● | — | — | — |
| Inductive pigeonhole + parity (handshake) | — | — | ● | — | — |
| Algebraic difference obstruction (Cayley/Paley) | — | — | ● (lower bounds) | — | — |
| Decidable reflection (`decide` + soundness) | — | ○ (kernel search) | ○ (kernel search) | — | ● |
| Fault taxonomy (negative image of the operator) | — | — | — | — | ● |

**Reading.** The two *master* operators are **double-counting/averaging** (pillars 2 and 4) and
**inductive peeling/pigeonhole** (pillars 1 and 3). Pillar 5 (the checker) is the *meta*-operator:
it turns the finite residues of pillars 2 and 3 (the small-`n` searches) into kernel-certified
certificates, and its fault taxonomy is the negative image of the same reflection operator. The
transfer matrix shows the study is not five independent tricks but two master operators plus one
meta-operator, instantiated five ways.

---

## 5. Audit conclusion for SOP-27

- All five pillars invert cleanly to a bare operator; none rests on an unexamined assumption.
- All four surprising brief corrections peel to a true bedrock that survives the T1–T4 sieve; each
  is backed by an explicit certificate re-verified independently in this audit (Gate 3).
- No false bedrock was detected. The study's self-flagged corrections are genuine mathematical
  subtleties (local-vs-aggregate, property-vs-optimum, subgroup-vs-quadratic-class,
  regime-boundary), not bugs.

*SOP-27 peel complete. Bedrock: confirmed true, with certificates.*
