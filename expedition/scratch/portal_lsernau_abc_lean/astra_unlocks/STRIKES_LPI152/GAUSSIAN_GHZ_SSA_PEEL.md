# STRIKE 4B (LPI-152) — Gaussian-Layer GHZ Submodularity / SSA Seam: Forensic & SOP-25/SOP-27 Peel

Scope: mathematical/source peel only. All `file:line` citations verified against
`repo/src/New/` @ `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. Paths below are relative to `repo/src/New/`.

---

## 0. Provenance honesty note (read first)

The claim "an explicit submodularity theorem for intersecting GHZ supports … changes the SSA verdict"
originates from **log commentary only** (`lpi151_astra.log`, line 112, `item_55`, agent_message):

> "Lean checked a stronger version of S6's stack lemma. … I also found an explicit submodularity theorem for intersecting GHZ supports, which changes the SSA verdict."

and from the report's main-findings line (`LPI151_ASTRA_SEAM_DEEPDIVE.md:3`): "A genuine
strong-subadditivity inequality is already in the Gaussian construction." Per the rescue audit
(`LPI151_ASTRA_SEAM_DEEPDIVE.md:213–218`, `SUMMARY_LPI151_ASTRA.md:10`), **no completed Seam-3
SSA verdict was ever delivered by that session**; the RT/HaPPY/MMI obstruction text visible in the
log is quoted from `S2_SEED_METATHEOREM_FABLE.md`, not an independent deduction. This peel therefore
re-derives the verdict from the Lean source directly (Sections 1–4), which is what STRIKE 4B is for.

---

## 1. Every relevant Lean theorem, verbatim, with `file:line`

### 1.1 Raw Seed layer (the multiplicative character — where SSA is obstructed)

`Seed/Tensor/Functional.lean:114–117` (structure):
```lean
structure Functional (K P : Type) [ValuedSeminormedRing K]
    extends AddChar (TensorClass K P) ℝ where
  isAsympMonotone' : IsAsympMonotone toAddChar
```
`Seed/Tensor/Functional.lean:134`:
```lean
@[simp] theorem apply_add (a b) : F (a + b) = F a * F b := F.map_add_eq_mul a b
```
`Seed/Tensor/Functional.lean:171`:
```lean
noncomputable def ghzRate (y : V → P) : ℝ := logb 2 (F.comap y (ghz Bool))
```
`Seed/Tensor/Functional.lean:176`:
```lean
noncomputable def dist (p q : P) : ℝ := F.ghzRate ![p, q]
```
`Seed/Tensor/Functional.lean:255`:
```lean
noncomputable def gromovProduct (o a b : P) : ℝ := (F.dist o a + F.dist o b - F.dist a b) / 2
```
`Seed/Tensor/Functional.lean:317` (inside `scale`, the power `F^c`):
```lean
  map_add_eq_mul' := by simp [mul_rpow]
```

### 1.2 Gaussian layer — the GHZ rate as a set function on compact plane sets

`Model/Gaussian/Layout/GHZRate.lean:57–58`:
```lean
noncomputable def ghzRateOn (S : NonemptyCompacts Plane) : ℝ :=
  ⨆ y : Σ n, Fin (n + 1) → S, F.ghzRate fun i => (y.2 i : Plane)
```
`Model/Gaussian/Layout/GHZRate.lean:91`:
```lean
theorem ghzRateOn_pair (p q : Plane) : F.ghzRateOn {p, q} = F.dist p q := by
```
`Model/Gaussian/Layout/GHZRate.lean:115`:
```lean
theorem convexOn_ghzRateOn : ConvexOn ℝ .univ F.ghzRateOn := by
```
`Model/Gaussian/Layout/GHZRate.lean:142`:
```lean
theorem ghzRateOn_smul {t : ℝ} (ht : 0 ≤ t) : F.ghzRateOn (t • S) = t * F.ghzRateOn S := by
```
`Model/Gaussian/Layout/GHZRate.lean:156`:
```lean
theorem ghzRateOn_add_le : F.ghzRateOn (S + T) ≤ F.ghzRateOn S + F.ghzRateOn T := by
```

### 1.3 The submodularity / SSA-shaped core (the STRIKE-4B target)

`Model/Gaussian/Layout/RateAdditivity.lean:37–38` — **the intersecting-support submodularity theorem**:
```lean
theorem ghzRateOn_submodular {I} (left : I ≤ S) (right : I ≤ T) :
    F.ghzRateOn (S ⊔ T) + F.ghzRateOn I ≤ F.ghzRateOn S + F.ghzRateOn T := by
```
Full proof (verbatim, `RateAdditivity.lean:38–48`):
```lean
  -- Take a bit that is known on `S`, so on `I ⊆ T`, and refine the partitions on `T` by it.
  let bit := discreteOn S Bool
  have le := calc exp (F.ghzRateOn (S ⊔ T) * log (card Bool))
    _ ≤ (bit.refineByFibres id T).size F 1 :=
        exp_le_size F fun _ mem _ _ ⟨old, new⟩ => mem.elim old new
    _ ≤ bit.size F 1 * exp ((F.ghzRateOn T - F.ghzRateOn I) * log (card Bool)) :=
        size_refineByFibres_le_mul_exp_sub F (fun _ mem _ _ known => known (left mem)) right
  simpa [bit, size_discreteOn, ← exp_add, ← add_mul, log_pos, ← add_sub_assoc,
    le_sub_iff_add_le] using le
```
`Model/Gaussian/Layout/RateAdditivity.lean:51–53` (concavity lemma feeding additivity):
```lean
theorem add_ghzRateOn_le_of_concave {Q : NonemptyCompacts Plane}
    (second : ∀ S, F.ghzRateOn (S + Q + Q) + F.ghzRateOn S ≤ 2 * F.ghzRateOn (S + Q)) :
    F.ghzRateOn S + F.ghzRateOn Q ≤ F.ghzRateOn (S + Q) := by
```
`Model/Gaussian/Layout/RateAdditivity.lean:72` — **Minkowski additivity** (proved *from* submodularity):
```lean
theorem ghzRateOn_add : F.ghzRateOn (S + T) = F.ghzRateOn S + F.ghzRateOn T := by
```

### 1.4 Consumers of the submodularity theorem inside `Model/Gaussian/`

`Model/Gaussian/Rank/Edge.lean:87–88` (proof at :91–95 invokes `F.ghzRateOn_submodular`):
```lean
theorem ghzRateOn_insert_le {S} (ha : a ∈ S) (hb : b ∈ S) (c : Plane) :
    F.ghzRateOn (insert c S) ≤ F.ghzRateOn S + F.gromovProduct c a b := by
```
`Model/Gaussian/Rank/Edge.lean:101–103`:
```lean
theorem ghzRateOn_edge_sup_edge (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge t b ⊔ edge s a) =
      F.dist a b + F.gromovProduct 0 a b - F.gromovProduct 0 ((1 - s) • a) ((1 - t) • b) := by
```
`Model/Gaussian/Rank/Edge.lean:135`:
```lean
theorem ghzRateOn_edge_sup_edge_self (hs : s ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge s b ⊔ edge s a) = F.dist a b + s * F.gromovProduct 0 a b := by
```
`Model/Gaussian/Rank/Edge.lean:325–326` — **the Gaussian `(s−t)²/2` limit**:
```lean
theorem tendsto_netRate [F.IsHomogeneous] (s t : ℝ) :
    Tendsto (·.netRate F s t) lateStages (𝓝 ((s - t) ^ 2 / 2)) := by
```
`Model/Gaussian/Layout/Sums.lean:38`:
```lean
theorem two_mul_ghzRateOn_triangle_le (p q r : Plane) :
```
`Model/Gaussian/Spreading/Triangle.lean:90–93`:
```lean
theorem ghzRateOn_sub_gromovProduct_le {a b d : Plane}
    (mean : ∀ x ∈ k, d + x ∈ convexHull ℝ {0, a + x, b + x}) :
    let P := edge 1 b ⊔ edge 1 a
    F.ghzRateOn k - F.gromovProduct 0 a d ≤
      F.ghzRateOn (P ⊔ ({a} + k) ⊔ ({b} + k)) - F.ghzRateOn P := by
```
`Model/Gaussian/Rank/MatrixLayout.lean:326–327` (local functionals inherit the rate):
```lean
theorem _root_.Tensor.GeodesicFunctional.LocalFunctional.ghzRateOn_eq (G : F.LocalFunctional σ) :
    G.functional.ghzRateOn = F.ghzRateOn :=
```
`Model/Gaussian/LogVolume/Realization.lean:88` (the multiplicative twist, still `map_add_eq_mul'`-shaped):
```lean
    map_add_eq_mul' s t := by simp [← map_mul, mul_comm] }
```

---

## 2. SOP-25 Expectation-Mismatch Resolution: why raw `Seed` obstructs SSA yet submodularity emerges in `Model/Gaussian/`

**The mismatch (raw Seed).** `Functional` extends `AddChar (TensorClass K P) ℝ`
(`Seed/Tensor/Functional.lean:114–117`), and `apply_add` (:134) says `F (a + b) = F a * F b`
where `+` is the **Kronecker product** of tensor classes. So `log F` is *exactly additive* on the
whole tensor-class monoid. Entropy is only *sub*additive (`S(ρ⊗σ) ≤ S(ρ)+S(ρ)`, equality only for
product states), and SSA is a strict conditional-subadditivity statement. An exactly additive
character cannot satisfy the entropy chain rule: conditional entropy is not determined by
marginals, and equality-on-all-products forces the "all states are product states" degeneration.
This is the Layer-4b obstruction (`LPI151_SPINE_EXPLANATION_AND_WHYPEEL.md:217–233`): the
entropy cone's monoid operation (cone sum `∔` / tensor product of *states* with partial trace) is a
different monoid on a different type universe than Kronecker product on tensor *classes*; no typed
morphism `Functional → entropy cone` exists. **Verdict on raw Seed: SSA obstructed, exactly.**

**The transformation that flips the verdict.** The submodular object is **not** `log F` on tensor
classes. It is a *different function on a different domain*, produced by a three-step transformation:

1. **Log-of-GHZ-value (character → rate).** `ghzRate y := logb 2 (F.comap y (ghz Bool))`
   (`Seed/Tensor/Functional.lean:171`) converts multiplicativity into additivity *in the leg-placement
   index*: the value on the unit GHZ tensor `∑_{i<m} e_i ⊗ ⋯ ⊗ e_i` with legs at `y` is `m ^ ghzRate y`.
2. **Magnification to a homogeneous curved plane functional (step 2).** `Model/Geodesic/NormedPlane/Minimal`
   selects `F` with `IsHomogeneous` (`F.comap (t • y) a = F.comap y a ^ t`) and `IsCurved`
   (`ν(t,1) = 1 + t² + o(t²)`). Legs are now points of `Plane = ℝ²`; homogeneity gives
   `ghzRateOn_smul` (`GHZRate.lean:142`): `V(t • S) = t · V(S)`.
3. **Supremum over leg placements in a compact set (rate → set function).** `ghzRateOn S`
   (`GHZRate.lean:57–58`) is the **supremum of `ghzRate` over all finite families of points of `S`**.
   This supremum-over-geometry step is the precise point where exact additivity dies and
   submodularity is born: `V` is now a function of *compact subsets of the plane* under **union `⊔`,
   intersection `≤`, and Minkowski sum `+`** — not of tensor classes under Kronecker product.

**The proof mechanism of `ghzRateOn_submodular` is itself the tell** (`RateAdditivity.lean:38–48`):
one takes a Bool-valued partition ("bit") known on `S` — hence on `I ⊆ S ∩ T` — and **refines the
partitions on `T` by its fibres** (`bit.refineByFibres id T`), paying
`size_refineByFibres_le_mul_exp_sub`: the size of the refined partition is at most
`bit.size · exp((V(T) − V(I))·log 2)`. This is a *conditioning/counting* argument — "knowing the bit
on the overlap costs exactly `V(T) − V(I)`" — which is the combinatorial shadow of
"conditioning reduces entropy". The inequality `V(S∪T) + V(I) ≤ V(S) + V(T)` for intersecting
supports is exactly the **Shannon-SSA / polymatroid shape** (submodular set function).

**The self-rate subtraction.** The Gaussian coefficient comes from
`Stage.netRate = M·[V(s,t) − (V(s,s) + V(t,t))/2]` (`LPI151_ASTRA_SEAM_DEEPDIVE.md:91–108`, §1.4):
with `C(x,y)` the tall-vector Gromov-product limit, the common triangle cancels and

```
(C(x,x) + C(y,y))/2 − C(y,x) = (y−x)²/((x+y)ε⁴) = (s−t)²/(x+y) → (s−t)²/2,
```

formalized as `tendsto_netRate` (`Model/Gaussian/Rank/Edge.lean:325–326`). This is a
**mutual-information-shaped quantity**: self-rates subtracted from the joint rate, zero on the
diagonal, nonnegative, quadratic. So the answer to "which transformation flips the verdict" is:
**none of the three candidates alone — it is the composition (log-of-GHZ) ∘ (homogeneous plane
magnification) ∘ (supremum over compact leg placements), followed by self-rate subtraction in
`netRate`.** The asymptotic log-rank and the Gaussian restriction are *consequences* of this
composition, not independent flips. The raw `map_add_eq_mul'` multiplicativity is never contradicted:
it survives intact inside `ghzRateOn_add` (`RateAdditivity.lean:72`), where Minkowski additivity
`V(S+T) = V(S)+V(T)` is *proved from* `ghzRateOn_submodular` — submodularity and additivity
coexist because they live on different operations (`⊔`/`≤` vs `+`).

---

## 3. Law-5 bare-operator check: does this reopen a rigorous bridge to holographic entropy cones / RT / quantum marginals?

**Bare-operator strip of the proved theorem.** Remove every name. What `ghzRateOn_submodular`
actually states is: *for one specific real-valued function `V` on nonempty compact subsets of a
normed plane, `V(S∪T) + V(I) ≤ V(S) + V(T)` whenever `I ⊆ S∩T`.* The statement's entire type
vocabulary is `NonemptyCompacts Plane`, `⊔` (union), `≤` (subset), `+`, `≤` (on ℝ). **Zero quantum
operators appear: no density matrix, no Hilbert-space tensor factorization into subsystems
A/B/C, no partial trace, no von Neumann entropy anywhere in `Model/Gaussian/`.** Zero smuggling
confirmed at the level of the theorem statement.

**Verdict: NO rigorous bridge is reopened.** The exact minimal obstructions:

1. **Wrong entropy.** `ghzRateOn` is a classical support/rank-flavored quantity (a sup of log GHZ
   *tensor values* — `H_0`-like), not the von Neumann entropy of a quantum marginal. The proved
   inequality has the *classical* SSA (polymatroid) shape; quantum SSA
   `S(ρ_ABC)+S(ρ_B) ≤ S(ρ_AB)+S(ρ_BC)` is a statement about partial traces that has no counterpart
   here because there are no subsystems to trace out.
2. **Wrong monoid (persists from Layer 4b).** The entropy cone's operation is state tensor product
   with partial trace; Seed's is Kronecker product on tensor classes; `ghzRateOn_add` adds a third,
   Minkowski sum on plane sets. No typed morphism between any two of these exists in the repo.
3. **Too many equalities.** `ghzRateOn` is *exactly* additive under Minkowski sum
   (`ghzRateOn_add`) and homogeneous of degree 1 (`ghzRateOn_smul`), and `ghzRateOn_pair = dist` is a
   metric (`GHZRate.lean:91`). Quantum entropy is subadditive with equality *only* on product
   states, is not homogeneous, and two-party marginal entropy is not a metric. The GHZ-rate cone
   therefore cannot homomorphically contain the quantum entropy cone: any correlated (non-product)
   state violates the additivity that `ghzRateOn` satisfies identically.
4. **Holographic cones need more than submodularity.** RT/holographic entropy cones satisfy SSA
   *and* additional non-Shannon inequalities (notably MMI — monogamy of mutual information) that are
   not implied by submodularity. Nothing in `Model/Gaussian/` proves or disproves MMI for
   `ghzRateOn`; the submodularity theorem alone places `ghzRateOn` in the (much larger) polymatroid
   cone, not in the holographic cone.

**Falsifiable kill gate (concrete).** Either direction kills the bridge at cone level, not proof level:
- *Kill gate A (representation):* exhibit a single correlated bipartite state `ρ_AB` with
  `S(ρ_AB) < S(ρ_A) + S(ρ_B)` strictly (any entangled state). Since `ghzRateOn_add` forces
  `V(S+T) = V(S)+V(T)` for *all* compact `S,T`, no degree-1 homogeneous Minkowski-additive set
  function can represent `S(ρ_·)`; the bridge dies unless the representation map abandons
  Minkowski-additivity — which is the only operation the Gaussian layer proves things about.
- *Kill gate B (cone separation):* exhibit compact plane sets `S,T,I` with `I ⊆ S∩T` where
  `ghzRateOn_submodular` is *strict* while the corresponding classical Shannon SSA is tight, or
  prove/disprove MMI for a concrete triple of compact sets. A single MMI violation would show the
  GHZ-rate cone strictly contains non-holographic polymatroids and cannot equal the holographic cone.

**What would minimally remain to be built** (the honest "remaining obstruction"): a map from
tripartite states `ρ_ABC` to compact plane sets with `ghzRateOn S(ρ_AB) = S(ρ_AB)` (an isometric
embedding of the quantum entropy cone into the GHZ-rate cone), plus proofs of MMI and the RT
surface-term identification. None of these objects exist in the formalization today; obstruction (3)
above shows the embedding cannot respect the Minkowski operation, so it would have to be carried by
a new, currently absent structure.

---

## 4. Bottom line

- The submodularity theorem is **real, verbatim, and load-bearing**: `ghzRateOn_submodular`
  (`Model/Gaussian/Layout/RateAdditivity.lean:37–38`) is proved by fibre-refinement counting and is
  consumed by `ghzRateOn_add` (:72), `ghzRateOn_insert_le` (`Rank/Edge.lean:87`), and the
  two-edge rate formulas (`Rank/Edge.lean:101,135`) feeding `tendsto_netRate` (:325).
- The SOP-25 mismatch resolves as: **exact additivity of `log F` on the Kronecker monoid
  (raw Seed) is not contradicted; a different set function `ghzRateOn` on compact plane sets,
  built by log-of-GHZ ∘ homogeneous magnification ∘ supremum over leg placements, is submodular
  under union/intersection, and its self-rate-subtracted net rate is the Gaussian `(s−t)²/2`.**
- The "SSA verdict change" is a change of *shape* (polymatroid inequality appears), not of
  *physics*: **no rigorous bridge to holographic entropy cones / Ryu–Takayanagi / quantum
  marginals is reopened**; the minimal obstructions and the two falsifiable kill gates are in
  Section 3.
