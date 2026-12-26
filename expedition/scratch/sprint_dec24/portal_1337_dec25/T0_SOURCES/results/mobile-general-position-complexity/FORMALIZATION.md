# Lean formalization of the mobile general position reduction

The module `MobileGPComplexity` proves that the reduction in the [written proof](PROOF.md) is correct. It treats the reduction as pure finite graph theory, from proper four-colouring reachability to the mobile general position threshold problem. Both directions of every correspondence are proved for every finite source graph and every pair of proper colourings. Nothing is assumed about the reduction. The build has no `sorry` and no custom axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every main theorem.

[Lean source](../../lean/Conjectures/MobileGPComplexity.lean)

## What the definitions model

- `OnCommonGeodesic G x y z`: some walk whose length equals the graph distance between its ends passes through $`x`$, $`y`$ and $`z`$. `IsGP G S`: no three distinct vertices of $`S`$ lie on a common geodesic. This is the standard general-position notion stated in PROOF.md; it was not compared line by line with the source paper's wording.
- `Slide G S T`: one robot moves along an edge $`xy`$ from $`x \in S`$ to an unoccupied vertex $`y`$, so $`T = (S \setminus \{x\}) \cup \{y\}`$. `Step` acts on pairs of an occupied set and a visited set. Each new configuration must be in general position, and its vertices are added to the visited set.
- `Mobile G S`: $`S`$ is in general position, and some finite run of legal moves from $`(S,S)`$ reaches visited set equal to every vertex. `MobAtLeast G k` says some mobile general position set has at least $`k`$ robots, which is the threshold problem. The theorem `mobile_iff_mobileSeq` proves that this agrees with `MobileSeq`, the plain formulation as a finite sequence of configurations $`\sigma_0 = S, \dots, \sigma_n`$ where every vertex is occupied at some time.
- `LStep` and `CompletelyMobile G p`: labelled robots at distinct positions $`p`$. One robot at a time moves along an edge to an empty vertex, every configuration is in general position, and each robot keeps its own visited set. Success means that every robot has visited every vertex. `CompMobAtLeast G k` is the completely mobile threshold.
- `Proper4 X c`, `Recolor X c c'` and `Reconf X s t`: proper colourings $`V \to \mathrm{Fin}\,4`$, single-vertex recolourings that keep properness, and reachability. This is the source problem of Bonsma and Cereceda.
- `gadget X s t` is the graph $`B`$ exactly as tabulated in the proof. It has one data slot per vertex, with four colour values and a backup, plus a mode slot (`start`, `sim`, `bridge`, `sweep`) and a lock slot (`left`, `right`). `host X s t` is $`H`$: $`B`$ together with a clique of $`L = |V(B)|+1`$ universal bank vertices. `robots V` is $`R = L + K - 1`$, where $`K = m + 2`$. `startSet s` is the supplied initial set: the full clique Start, Left, $`s`$ in $`B`$, plus all bank vertices except one.

## Main theorems

Throughout, `X : SimpleGraph V` with `[Fintype V] [DecidableEq V]`, and `s t : V → Fin 4`.

**Lean excerpt**

```lean
theorem mobAtLeast_iff_reconf (hs : Proper4 X s) (ht : Proper4 X t) :
    MobAtLeast (host X s t) (robots V) ↔ Reconf X s t

theorem startSet_mobile_iff_reconf (hs : Proper4 X s) (ht : Proper4 X t) :
    IsGP (host X s t) (startSet s) ∧ (startSet s).card = robots V ∧
      (Mobile (host X s t) (startSet s) ↔ Reconf X s t)

theorem compMobAtLeast_iff_reconf (hs : Proper4 X s) (ht : Proper4 X t) :
    CompMobAtLeast (host X s t) (robots V) ↔ Reconf X s t

theorem startSet_completelyMobile_iff (hs : Proper4 X s) (ht : Proper4 X t)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → HV V) (hp : Function.Injective p)
    (himg : Finset.univ.image p = startSet s) :
    CompletelyMobile (host X s t) p ↔ Reconf X s t

theorem host_structure [Nonempty V] :
    (host X s t).Connected ∧ (host X s t).diam = 2 ∧
      ∃ U : Finset (HV V), (∀ u ∈ U, ∀ w, w ≠ u → (host X s t).Adj u w) ∧
        Fintype.card (HV V) < 2 * U.card
```

In words:

1. `mobAtLeast_iff_reconf` (threshold with an arbitrary start): $`H`$ has a mobile general position set of at least $`R`$ robots if and only if $`s`$ reconfigures to $`t`$.
2. `startSet_mobile_iff_reconf` (supplied initial set): the explicit start set is in general position, has exactly $`R`$ vertices, and is mobile if and only if $`s`$ reconfigures to $`t`$.
3. `compMobAtLeast_iff_reconf` (completely mobile threshold): some placement of at least $`R`$ labelled robots lets every robot visit every vertex if and only if $`s`$ reconfigures to $`t`$.
4. `startSet_completelyMobile_iff` (completely mobile, supplied set, arbitrary labels): the equivalence holds for every assignment of labels to the robots on the supplied set.
5. `host_structure`: when the source graph has $`m \ge 1`$ vertices, $`H`$ is connected, has diameter exactly two, and more than half of its vertices are universal.

The hypothesis `ht` (properness of $`t`$) is used only in the direction from reconfiguration to mobility. `reconf_of_mobile` and `reconf_of_completelyMobile` need only `hs`.

## Proof route

The direction from reconfiguration to mobility follows the written proof. `jump_walk` realises a full-clique token jump as two slides through the bank hole. `closed_tour` builds the route Start, Sim, the recolourings, Bridge, the backups, Right, Sweep, and the excursions, then returns. The returning half uses the symmetry of token jumps. `mobile_startSet` adds the first bank move that visits the remaining bank vertex.

The direction from mobility to reconfiguration proves the same correspondence through an invariant instead of the written projection and first-exit argument. Suppose $`t`$ is not reachable from $`s`$. The invariant says that the base part of a configuration lies inside a full clique with mode Start or Sim, lock Left and the data of a colouring reachable from $`s`$. `toLeft_isCl` shows that, with a universal vertex occupied, general position means the occupied base vertices form a clique. `qb_insert` and `qb_step` show the invariant survives every legal move when there are exactly $`R`$ robots. The count gives at least $`K-1`$ base vertices, and the same-slot clique exclusion appears as `slot_nonadj` and `card_le_of_isCl`. Moves are symmetric, so the invariant spreads from the configuration that visits Start to the one that visits Sweep, which is a contradiction. `no_slide_above` shows that more than $`R`$ robots are frozen, so larger thresholds add no yes-instances.

For complete mobility, a labelled run projects to an ordinary run (`project_run`). Conversely, an ordinary run lifts to labelled robots (`lift_run`), and runs can be relabelled (`lwalks_relabel`). Using the bank hole, `swap_walk` brings any robot to any occupied position while restoring the occupied set. `iterate_rounds` alternates these exchanges with copies of the closed covering tour until every robot has visited every vertex. This is a variant of the written argument, which permutes labels with transpositions and replays the closed schedule.

## Not formalized

This list is about the module above. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) with its own definitions covers PSPACE-completeness of the threshold, supplied-start and completely mobile threshold problems on diameter-two graphs in which more than half of the vertices are universal.

- PSPACE membership, PSPACE-hardness and the polynomial size and constructibility of $`H`$ and of the start set. Mathlib has no complexity classes. The reduction's correctness is proved; its efficiency is not.
- The PSPACE-completeness of four-colouring reachability (Bonsma and Cereceda). It is only cited, and no Lean statement depends on it.
- The remark that the reduction transfers superpolynomial shortest recolouring distances to shortest schedules.
- The separate [three-layer cone companion](CONE.md) and its NP-completeness claim.
