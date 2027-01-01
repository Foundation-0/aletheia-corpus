import Foundations.DoubleResidual

/-! An actual generic that meets the sampled dense sets inside the
sample yields a total master for the separative preorder, provided
this particular extension adds no countable plays. -/
namespace UniversalDet.Foundations.Residual
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

theorem forces_members (b : Base M P R) (ht : IsTop P R t) (gen : Generic M P R g)
    (ha : A ∈ M) (s : A ⊆ g) :
    ∃ p ∈ g, ∀ h, Generic M P R h → p ∈ h → A ⊆ h := by
  let B := fun (_ x _ : Z) (v : Fin 1 → Z) => ∀ r ∈ v 0, r ∈ x
  have e : Expressible (fun W (v : Option (Option (Fin 1)) → Z) =>
      B W (v none) (v (some none)) (fun j => v (some (some j)))) := by
    unfold B
    firstOrder
  have hv : InModel M (fun _ : Fin 1 => A) := fun _ => ha
  have k := filterName_mem b.model b.order.conditions
  obtain ⟨p,hp,i⟩ := Persist.pair_truth (F := B) b ht gen e k k hv (by
    rw [val_filterName (fun _ l => gen.cond _ l : g ⊆ P)]
    exact fun _ h => s h)
  refine ⟨_,hp,?_⟩
  intro h z j r l
  have w := i _ z j
  rw [val_filterName (fun _ u => z.cond _ u : h ⊆ P)] at w
  exact w _ l

theorem separate (b : Base M P R) (cnt : (M : Set Z).Countable) (hp : p ∈ P) (hr : r ∈ P)
    (e : ∀ h, Generic M P R h → p ∈ h → r ∈ h) : relates (sepOrder P R) p r := by
  refine sepOrder_iff.mpr ⟨⟨hp,hr⟩,?_⟩
  intro s hs l
  obtain ⟨_,z,k⟩ := b.through cnt hs
  obtain ⟨_,i,u,v⟩ := z.directed _ k _ (e _ z (z.upward _ k _ hp l))
  exact ⟨_,z.cond _ i,u,v⟩

theorem total (b : Base M P R) (cnt : (M : Set Z).Countable) (ht : IsTop P R t)
    (gen : Generic M P R g) (old : OldPlays M (extension M g))
    (hp : p ∈ g) (hu : U ∈ M) (ha : a ∈ CountableIn M U)
    (hits : ∀ D ∈ a, D ∈ openSets M P (sepOrder P R) → ∃ r ∈ a, r ∈ D ∧ r ∈ g) :
    Sealing.Ready P (sepOrder P R) (openSets M P (sepOrder P R)) p a := by
  have h := same_countable b.model (b.ground gen) old hu
  have c : a ∈ CountableIn (extension M g) U := by rwa [h]
  have e : a ∩ g ∈ M := by
    have k := count_subset (b.zf gen) c
      ((b.zf gen).intersection (countable_parts c).1 (b.generic_mem gen))
      (fun _ i => (mem_inter.mp i).1) (fun _ i => (countable_parts c).2 (mem_inter.mp i).1)
    rw [h] at k
    exact (countable_parts k).1
  obtain ⟨q,l,w⟩ := forces_members b ht gen e (fun _ i => (mem_inter.mp i).2)
  obtain ⟨s,j,y,z⟩ := gen.directed _ hp _ l
  refine ⟨_,gen.cond _ j,relates_star b y,?_⟩
  intro D hd k
  obtain ⟨r,i,v,o⟩ := hits _ hd k
  refine ⟨_,i,gen.cond _ o,v,separate b cnt (gen.cond _ j) (gen.cond _ o) ?_⟩
  intro G u m
  exact w _ u (u.upward _ m _ (gen.cond _ l) z) (mem_inter.mpr ⟨i,o⟩)

end
end UniversalDet.Foundations.Residual
