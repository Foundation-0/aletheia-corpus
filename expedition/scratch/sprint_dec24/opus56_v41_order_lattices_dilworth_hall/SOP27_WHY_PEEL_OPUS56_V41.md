# SOP-27 Retrodictive Future-Back Inversion and Recursive "Why?" Peel

Audit artifact for the deliverable `opus56_v41_order_lattices_dilworth_hall` (finite orders,
lattices, set families and matchings in Lean 4 + independent Python verifier). Written by the
blinded auditor after Gates 1-5 passed. This document is interpretive: it asks what the
package's architecture would look like from the future, and peels "why?" down to bedrock.

---

## Stage A -> B: Bare-Operator Extraction

Strip every domain label (lattice, graph, set family, poset) from the package's pillars and
what remains is a small set of domain-free operators:

| # | Bare operator (label-free form) | Where it appears labelled |
|---|---|---|
| O1 | **Monotone fixed-point closure**: for monotone `F` on a complete order, `Fix(F)` is itself a complete order; least fixed point = meet of pre-fixed points, reachable by iteration from bottom in `n - 1` steps on `n` elements | Galois connections, `knaster_tarski`, `fixLattice`, `kleene_finite` |
| O2 | **Finite forbidden-substructure obstruction**: property P holds iff no member of a finite list of small structures embeds | `M3`/`N5` for distributivity/modularity; `C_{2k+1}` for bipartiteness |
| O3 | **Chain-antichain min-max duality**: min number of chains covering = max antichain; min antichains covering = max chain; and the same spine recomputed on a height-2 order | Mirsky, Dilworth, then König, Hall, BvN |
| O4 | **Double-counting with weights**: count pairs (object, maximal chain through it) two ways; integer cross-multiplied bound | LYM `sum |A|!(n-|A|)! <= n!`, Sperner |
| O5 | **Certificate + refused-fault taxonomy**: a claim is a small table; a checker either accepts (and soundness turns it into a theorem) or names one of 41 faults | `check`, `check_sound`, 12 kinds, 41 codes |

The extraction is not a metaphor. Each labelled theorem in the package is literally an
instance of its bare operator applied to a specific order:

- König = O3 applied to the height-2 poset of a bipartite graph (`bipartitePoset`).
- Hall = O3/König applied to the neighbourhood relation, plus a deficiency term.
- Birkhoff-von Neumann = Hall applied `k` times, peeling one permutation matrix per step.
- Sperner = O4 plus the observation that `C(n,k)` is maximized at `k = n/2`.
- Erdős-Szekeres = O3 (Mirsky + Dilworth) applied to the dominance order on indices.

## Future-Back Inversion

From the vantage point of a unified discrete duality-and-obstruction architecture, which
standard textbook separations look artificial?

1. **"Graph theory" vs "order theory" as separate courses.** König, Hall, BvN and
   1-factorization are all O3 on height-2 orders. Teaching them as four separate graph
   theorems with four separate proofs (augmenting paths each time) looks, from the unified
   view, like four dialects of one induction.
2. **"Lattice theory" vs "poset theory".** The Birkhoff representation theorem is O2 + O1:
   distributivity is exactly the absence of `M3`/`N5` (O2), and the representation map is a
   fixed-point/closure construction on join-irreducibles (O1). The traditional separation
   between "characterization by forbidden sublattices" (Dedekind/Birkhoff) and
   "representation as downset lattices" (Birkhoff) hides that both are the same
   obstruction-certificate architecture.
3. **"Combinatorics on sets" vs "order theory".** LYM/Sperner is O4, but its sharpness
   (middle layer) and its chain-cover corollary (`chainCover_boolean`) are O3 on the
   Boolean lattice. The wall between "extremal set theory" and "order theory" is a
   label, not a method boundary.
4. **Proof assistants vs pen-and-paper.** The package's certificate layer (O5) makes the
   classical "produce a witness + prove optimality" pattern into a *decidable object*:
   1170 rows kernel-checked for Lean/Python parity. From the future, the artificial
   separation is between "theorem" and "test case" — here they are the same data type.

What still looks genuinely separate after inversion: O4 (double-counting) does not reduce
to O3, and O1 (fixed points) does not reduce to either. The architecture has three
irreducible spines, not one.

## Five-Layer Recursive "Why?" Peel

### Layer 1 — Why does `Dilworth => König => Hall => BvN` collapse four famous min-max theorems into one inductive chain-cover spine?

Because all four are the *same* inequality pair on the *same* kind of object. Dilworth
states: in any finite poset, min chain cover = max antichain. A bipartite graph is a poset
of height 2 (left elements below right elements when adjacent); chains are then
"alternating paths of length <= 2", antichains are "matchings + uncovered left vertices",
and the min-max equality *is* König's `ν = τ`. Hall is König restricted to "can the left
side be fully matched", with the deficiency form `ν + max(|S| - |N(S)|) = |L|` making the
obstruction explicit. BvN iterates Hall: a `k`-regular bipartite multigraph always has a
perfect matching (Hall's condition holds by counting), remove it, induct on `k`. The spine
is one induction (Galvin's: remove a maximal element, extend the colouring, repair with an
antichain swap); the four theorems are four *readings* of its output on four orders. The
collapse happens because min-max duality in finite orders is a single combinatorial fact
about chain colourings, and every "separate" theorem had privately re-proved that fact.

### Layer 2 — Why is `M3`/`N5` the exact minimal obstruction threshold (`|L| = 5`) while Birkhoff injectivity NEVER fails on finite bounded lattices (only surjectivity fails)?

Because the two laws fail for *different reasons at different sizes*. Every lattice with
`|L| <= 4` is a chain or a small product-like order where the distributive and modular
identities can be checked element-by-element and always hold (`distributive_of_size_le_four`);
the first size at which a non-chain branching can occur *and* close under joins/meets is 5,
and at 5 there are exactly two ways to break: the pentagon `N5` breaks modularity
(`x <= z` yet `x v (y ^ z) != (x v y) ^ z`) and the diamond `M3` keeps modularity but
breaks distributivity. That is why the threshold is exactly 5 and why the obstruction list
is exactly `{N5, M3}` — `minimal_obstruction_size` proves both directions.

Injectivity of the Birkhoff map `x |-> {j join-irreducible : j <= x}` never fails because
it is *order-reflecting by construction*: `birkhoffMap x <= birkhoffMap y iff x <= y`
(`birkhoffMap_le_iff`), which forces `x = y` from equal images on any finite bounded
lattice, distributive or not. What fails without distributivity is *surjectivity*: on `M3`
the downset `{a, b}` of join-irreducibles is not the image of any element
(`m3_birkhoff`), because no element of `M3` sits above exactly `a` and `b` and nothing
else — `a v b = 1` is above `c` too. So the map is always an order-embedding; it is an
isomorphism onto *all* downsets exactly when the lattice is distributive
(`birkhoffMap_surjective_iff`). Injectivity is a property of the map's definition;
surjectivity is a property of the lattice's law. That asymmetry is the whole content of
the "injectivity never fails" phenomenon.

### Layer 3 — Why does the paw graph (`ν = τ = 2`) break the naive converse of König while `C_{2k+1}` proves bipartiteness cannot be dropped?

König says bipartite `=> ν = τ`. The naive converse "ν = τ => bipartite" is false, and
the paw (triangle + one pendant edge, 4 vertices) is the smallest counterexample:
it contains a triangle (so it is not bipartite) yet its matching number and cover number
are both 2 (`konig_converse_fails`). The equality `ν = τ` is a *numerical* coincidence
that can survive odd cycles as long as they are small enough relative to the rest of the
graph; bipartiteness is a *structural* property. The odd cycles `C_{2k+1}` prove the
hypothesis cannot be dropped in the forward direction: for every `k >= 1`,
`ν(C_{2k+1}) = k < k + 1 = τ(C_{2k+1})` (`odd_cycle`), so no proof of `ν = τ` can avoid
using bipartiteness somewhere — the gap `τ - ν = 1` on every odd cycle is the standing
witness. Paw and `C_{2k+1}` together delimit the exact scope: bipartiteness is sufficient
(König), not necessary (paw), and irreplaceable (odd cycles).

### Layer 4 — Why does the certificate layer (O5) not collapse into the theorem layer?

Because soundness is one-directional. `check_sound` proves: accepted certificate `=>` true
statement. The converse is false and the package says so (Limits: "Completeness is not
proved: a refused certificate may still describe a true statement"). Of the 1000 random
mutants, 949 are refused and 51 are still true (accepted); whether any *refused* row
also describes a true statement is exactly the unproved completeness direction. The
41-fault taxonomy is a *refusal logic*, not a decision procedure for truth. This is why the negative controls
matter: 9 false claims are kernel-refused with exact error messages, proving the checker's
refusals are load-bearing, not decorative.

### Layer 5 — Bedrock: what is the certified algebraic/combinatorial bedrock under all five layers?

Peeling "why?" one more time on each spine:

- **O1 bedrock**: a monotone map on a complete lattice has a fixed point because the meet
  of all pre-fixed points is itself pre-fixed (monotonicity), and is below every fixed
  point. Bedrock fact: *meets of pre-fixed points are pre-fixed*. Everything else
  (Kleene iteration bound `n - 1`, Galois closures) is corollary.
- **O3 bedrock**: a chain and an antichain meet in at most one point; therefore
  `max antichain <= min chain cover` always, and Galvin's induction constructs the
  matching cover. Bedrock fact: *chain ∩ antichain <= 1*, plus finite induction.
- **O2 bedrock**: identities in lattices are universal statements over triples; a
  counterexample triple generates a sublattice on <= 5 elements; finite enumeration of
  5-element lattices finds exactly `N5` and `M3`. Bedrock fact: *finitely many small
  lattices, exhaustively checkable*.
- **O4 bedrock**: each subset `A` of an `n`-set lies on exactly `|A|!(n-|A|)!` maximal
  chains, and an antichain's chains are disjoint. Bedrock fact: *double counting +
  disjointness*.

### T1-T4 false-bedrock sieve check

The sieve asks: which candidate "bedrock" statements are actually FALSE, i.e. which
short forms would collapse the architecture if believed?

| ID | Candidate bedrock (short form) | Verdict | Evidence in package |
|---|---|---|---|
| T1 | "Birkhoff's map can fail injectivity on non-distributive lattices" | **FALSE** | `birkhoffMap_injective` (all finite bounded lattices); `m3_birkhoff` (injective on `M3`, misses `{a,b}`); ZSC confirmed independently |
| T2 | "ν = τ implies bipartite" | **FALSE** | `konig_converse_fails` (paw); ZSC confirmed: paw non-bipartite, ν=τ=2 |
| T3 | "No poset has as many downsets as `M3` has elements (5), so size alone excludes `M3` as a downset lattice" | **FALSE** | `chain_downsets`: the 4-chain has exactly 5 downsets; `M3` is excluded because it is not distributive, not by size; ZSC confirmed `\|O(C_4)\| = 5` |
| T4 | "The empty lattice satisfies Birkhoff's theorem" | **FALSE** | `empty_lattice_obstruction`: the empty lattice has no elements but the empty poset has one downset, so the isomorphism fails; the theorem needs a bounded (nonempty) lattice |

All four false bedrock candidates are explicitly refuted inside the package (and T1-T3
were re-verified by the auditor's zero-shared-code script). The architecture's bedrock is
therefore *certified*: every load-bearing short form that could have been false is either
proved or explicitly flagged as false with a counterexample.

## Bare-Form Operator Transfer Across Pillars: PASS vs FAIL

Which bare operators transfer across the package's pillars (orders / lattices / set
families / graphs), and which do not?

| Bare operator | Orders | Lattices | Set families | Graphs | Verdict |
|---|---|---|---|---|---|
| O1 monotone fixed-point closure | yes (Galois, Kleene) | yes (`fixLattice`, Birkhoff inverse as join of downset) | partial (closure under subsets) | no | **PASS (3 of 4 pillars)** |
| O2 forbidden-substructure obstruction | yes (chain/antichain duality has no obstruction list — see FAIL note) | yes (`N5`, `M3`) | yes (Sperner: middle layer is the extremal "obstruction-free" config) | yes (`C_{2k+1}` for bipartiteness) | **PASS** |
| O3 chain-antichain min-max | yes (Mirsky, Dilworth — source) | yes (Boolean lattice width) | yes (LYM -> Sperner -> chain cover) | yes (König, Hall, BvN — derived) | **PASS (all four; this is the unified spine)** |
| O4 double-counting with weights | partial | partial | yes (LYM — source) | partial (Gallai `α + τ = \|V\|` is a counting identity) | **PARTIAL — transfers TO graphs only as Gallai, not as LYM-style weights** |
| O5 certificate + fault taxonomy | yes | yes | yes | yes | **PASS (all four; 12 kinds span all pillars)** |

**FAIL cases (where a bare form does NOT transfer):**

1. **O1 -> graphs: FAIL.** Matching theory has no fixed-point closure spine; its
   backbone is O3. Forcing O1 onto graphs produces nothing (the package correctly does
   not attempt it).
2. **O4 -> orders/lattices as a *weighted* method: FAIL.** LYM's `|A|!(n-|A|)!` weights
   are specific to subset lattices; on general posets the analogous weight has no
   closed form. The package uses O4 only on the Boolean lattice, which is the honest
   scope.
3. **O2 -> chain-antichain duality: FAIL (as an obstruction list).** Dilworth's theorem
   has no finite forbidden-substructure characterization — width is not "absence of a
   finite list". The package correctly proves Dilworth by induction (O3 spine), not by
   obstruction search. Claiming an obstruction-list form for Dilworth would be a false
   bedrock (a T5 candidate the package wisely never states).

## Auditor's closing note

The package's central architectural claim — that Dilworth, König, Hall and
Birkhoff-von Neumann are one inductive spine read four ways, and that `M3`/`N5`/`C_{2k+1}`
are the exact minimal obstruction certificates for their respective laws — survived every
attempt to falsify it in Gates 1-5, including independent zero-shared-code recomputation
of every concrete claim (M3 modularity/non-distributivity, Birkhoff injectivity with
missed downset `{a,b}`, `|O(J(M3))| = 8 != 5`, `|O(C_4)| = 5`, N5 modularity witness,
paw `ν = τ = 2` non-bipartite, `C_3/C_5/C_7` gaps, LYM integer bound and Sperner
sharpness for `n = 1..6`, Kleene `n - 1` sharpness). The T1-T4 sieve found no false
bedrock still standing.
