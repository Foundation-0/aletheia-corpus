import UniversalDet.SearchLists

/-!
# Sharing the recovered lists with the full collapse

The tuple of ambient models records the equalities of expanded canonical
models from the Berkeley manuscript dated 28 December 2026, Theorem 2.3
parts (3) and (4). Proposition 2.4 supplies list closure in the tower
extension. No equality of the two whole extensions is assumed.
-/
namespace UniversalDet.Search.Code
noncomputable section

/-- Expanded structure for the canonical predicate on its actual carrier. -/
structure Expanded where
  carrier : Z
  predicate : Z → Prop

/-- A fixed injection into an ordinal, chosen in the ZFC ground for the
small support. -/
structure OrdCode (M U : Z) where
  bound : Z
  ordinal : bound.IsOrdinal
  inside : bound ∈ M
  value : Z → Z
  graph : graphOn U value ∈ M
  into : ∀ a ∈ U, value a ∈ bound
  injective : ∀ a ∈ U, ∀ b ∈ U, value a = value b → a = b

variable {M : Z} {c : Parameters} {N : Z → Expanded}

/-- A common collapse object and the separate external results used below.
The amenability assertion concerns the set-sized support only. -/
structure Comparison (w : Ground M c) (i : Image M) (N : Z → Expanded) where
  tower : Z
  collapse : Z
  towerZF : ModelsZF tower
  collapseZF : ModelsZF collapse
  baseT : M ⊆ tower
  baseH : M ⊆ collapse
  targetIn : i.target ⊆ tower
  graph : graphOn (c 0) i.map ∈ tower
  targetEq : N i.target = N tower
  collapseEq : N tower = N collapse
  canonicalIn : (N collapse).carrier ⊆ collapse
  transitive : (N tower).carrier.IsTransitive
  ordinals : ∀ z ∈ tower, z.IsOrdinal → z ∈ (N tower).carrier
  lists : ∀ x : Play Z, seqZ x ∈ tower → (∀ n, x n ∈ (N tower).carrier) →
    seqZ x ∈ (N tower).carrier

variable {w : Ground M c} {i : Image M}

theorem Ground.hw (w : Ground M c) : omegaZ ∈ M :=
  w.num.omega ▸ w.inside 12

theorem Image.inj (i : Image M) {a b : Z} (ha : a ∈ M) (hb : b ∈ M)
    (h : i.map a = i.map b) : a = b := by
  let v : Fin 2 → Z := ![a,b]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact ha
    · exact hb
  exact (i.elem.2 2 (.eq 0 1) v hv).mpr h

namespace Comparison

variable (D : Comparison w i N)

/-- Pull the coordinate preimages back inside the tower extension. -/
theorem recover_in_tower (p : Play (El (c 0)))
    (hp : conditions (i.map ∘ c) (liftLetter i.elem w.model.trans w.inside 0 ∘ p)) :
    playZ p ∈ D.tower := by
  have ha := i.elem.maps (w.inside 0)
  have hq := D.targetIn (i.trans _ (i.elem.maps (w.inside 11)) hp)
  apply recover_seq D.towerZF (D.baseT w.hw) (D.baseT (w.inside 0))
    (D.targetIn ha) D.graph _ (fun n => (p n).val) (fun n => (p n).property) _ hq
  · intro a hav b hb
    exact i.inj (w.model.trans _ (w.inside 0) hav) (w.model.trans _ (w.inside 0) hb)
  · exact fun n => (liftLetter i.elem w.model.trans w.inside 0 (p n)).property

/-- Transfer an arbitrary countable list on the support by ordinal coding. -/
theorem list_in_collapse (d : OrdCode M (c 0)) (p : Play (El (c 0)))
    (hp : playZ p ∈ D.tower) : playZ p ∈ D.collapse := by
  let z := fun n => (p n).val
  have hv := fun n => d.into _ (p n).property
  have ht : seqZ (d.value ∘ z) ∈ D.tower :=
    map_seq D.towerZF (D.baseT w.hw) (D.baseT (w.inside 0)) (D.baseT d.inside)
      (D.baseT d.graph) z (fun n => (p n).property) hv hp
  have hB := D.ordinals d.bound (D.baseT d.inside) d.ordinal
  have hn := D.lists _ ht (fun n => D.transitive _ hB (hv n))
  rw [D.collapseEq] at hn
  exact recover_seq D.collapseZF (D.baseH w.hw) (D.baseH (w.inside 0))
    (D.baseH d.inside) (D.baseH d.graph) d.injective z (fun n => (p n).property) hv
    (D.canonicalIn hn)

/-- The actual small filter is in the chosen full collapse extension. -/
theorem generated_in_collapse (d : OrdCode M (c 0)) (r : El (c 0)) (p : Play (El (c 0)))
    (hp : conditions (i.map ∘ c) (liftLetter i.elem w.model.trans w.inside 0 ∘ p)) :
    filterZ (generated (tbl w) r p) ∈ D.collapse :=
  filter_in D.collapseZF w D.baseH r p (D.list_in_collapse d p (D.recover_in_tower p hp))

end Comparison
end
end UniversalDet.Search.Code
