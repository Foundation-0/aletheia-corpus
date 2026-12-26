# Lean formalization of the lift theorems

**Scope.** The Lean development proves two purely finite-combinatorial theorems of this result
in full, with no `sorry`, no custom axioms and no native computation. Both depend only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. The equivalence of purity with the
polynomial Erdős–Hajnal bound in [sparse-reduction.md](sparse-reduction.md), which is the
headline of this result, is **not** formalized.

Sources: `lean/Conjectures/ErdosHajnalLifts.lean` (root) and
`lean/Conjectures/ErdosHajnalLifts/*.lean` (namespace `EHLifts`).

## Theorem 1: relaxed lift theorem

Name: `EHLifts.relaxed_lift_theorem` (file `RelaxedThm.lean`).

**Lean excerpt**

```lean
theorem relaxed_lift_theorem {W : Type} [Fintype W] (H : SimpleGraph W) (v : W)
    (hW : 3 ≤ Fintype.card W) :
    ∃ m N : ℕ, ∀ (V0 : Type) (G : ∀ n, SimpleGraph (Vt V0 n)),
      Nonempty (lexPow (delV H v) m ↪g G 0) →
      (∀ n, n < N → IsRelaxedLift (G n) (G (n + 1))) → ContainsInduced (G N) H
```

In words: for a finite graph `H` with at least three vertices and a vertex `v`, there are `m`
and `N` such that any sequence of `N` relaxed lifts (apex joined exactly to the `z` vertices; the
pairs `z_x z_y` and `z_x b_y` copy `xy`; the `b b` pairs and `z_x b_x` pairs arbitrary) whose
starting graph contains the `m`-fold lexicographic power of `H - v` as an induced subgraph ends in
a graph containing an induced `H`. The vertex type `Vt V0 n` is the level-`n` vertex set
(`none` is the apex, `some (x, true)` is `z_x`, `some (x, false)` is `b_x`).

The hypothesis `3 ≤ |W|` is the written `h ≥ 3`; the smaller cases are not included. The remark
about an arbitrary starting graph that contains the power is part of the theorem.

Not formalized: explicit bounds on `m` and `N`, and the remark that `Q` has the Erdős–Hajnal
property when `H − v` does (Alon–Pach–Solymosi substitution). Vertex types are taken in `Type`.

## Theorem 2: iterated (ordinary) lift theorem

Name: `EHLifts.iterated_lift_theorem` (file `Iterated.lean`).

**Lean excerpt**

```lean
theorem iterated_lift_theorem {W : Type} [Fintype W] (H : SimpleGraph W) :
    ∃ N : ℕ, ∀ (V0 : Type) (G : ∀ n, SimpleGraph (Vt V0 n)), Nonempty V0 →
      (∀ n, n < N → IsLift (G n) (G (n + 1))) → ContainsInduced (G N) H
```

In words: for every finite graph `H` there is `N` such that after `N` successive ordinary lifts
(a relaxed lift in which `b_x b_y` is an edge only if `xy` is), starting from any nonempty graph
and with all optional edges chosen arbitrarily, the final graph contains an induced `H`.

Proof structure in Lean: abstract erase-and-add game (`GameDefs` to `GameWin`: positions,
`Wins`, auxiliary colour observation `aux`, stage induction `stage_key`, `game_win`); real play
(`RealBasic`, `RealStable`, `RealErase`, `RealAdd`, `RealPlay`, `RealGoal`: red/blue edges via
`FixedPair`, stabilization by a maximizing tuple, single-edge erasure, adding the apex, extraction
of the induced copy, `infinite_contains`); compactness (`Compact`, Tychonoff on a product of
discrete spaces) and transfer from the one-vertex start (`Restrict`).

Not formalized: effective bounds on `N` (the written proof is qualitative too).

## Checks

- Every file compiles with warnings as errors under `-M4500`, and the module is registered in
  `lean/Conjectures.lean`, `lean/ProofAudit.lean` and `scripts/verify_lean.sh`.
- `#print axioms` for both theorems: `[propext, Classical.choice, Quot.sound]`.
- The new files contain no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
  `implemented_by` or `set_option`.
- An agent reviewed the two statements against the written text adversarially, including that
  their hypotheses are satisfiable. This is not independent human review.

## What the equivalence still needs

The written proof in [sparse-reduction.md](sparse-reduction.md) cites published results that are
not formalized here, and no Lean file for it has been written:

1. the polynomial Rödl theorem of Bucić, Fox and Pham, used to show that the Erdős–Hajnal
   property implies purity;
2. Theorem 4 of Bucić, Fox and Pham on viral graphs, used in the parameter conversion and the
   leaf corollary;
3. Alon–Pach–Solymosi substitution;
4. Rödl's theorem in the form of Nguyen's Theorem 2.4;
5. the generalized niceness of Huang, Zhou and Zhou, used in the leaf corollary.
