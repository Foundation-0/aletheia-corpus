import Continuum.RowChoice
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap

def slice (I B H a : Z) := filterPairs (prod I B) fun i y => pair (pair a i) y ∈ H
def flatten (A I B H : Z) := filterPairs (prod A B) fun a y =>
  ∃ i ∈ I, pair (pair a i) y ∈ H

theorem slice_mem (v : ModelsZF V) (k : I ∈ V) (b' : B ∈ V) (h : H ∈ V) (e : a ∈ V) :
    slice I B H a ∈ V := by
  let w := fun i : Fin 2 => some (some (some i))
  have u : Expressible (fun _ (r : Option (Option (Option (Fin 2))) → Z) =>
    pair (pair (r (w 0)) (r (some none))) (r none) ∈ r (w 1)) := by apply Limit.pair_link
  have m : InModel V ![a,H] := by intro i; fin_cases i; exact e; exact h
  have t' := v.product k b'
  obtain ⟨φ,c⟩ := u
  apply v.filter t' _ _ m φ
  exact fun _ x _ y _ r => c _ v.trans (fun _ => False) _ (((m.cons (v.trans _ t' r)).cons x).cons y)

theorem flatten_mem (v : ModelsZF V) (a' : A ∈ V) (k : I ∈ V) (b' : B ∈ V) (h : H ∈ V) :
    flatten A I B H ∈ V := by
  let w := fun i : Fin 2 => some (some (some i))
  have u : Expressible (fun _ (r : Option (Option (Option (Fin 2))) → Z) =>
    ∃ i ∈ r (w 0), pair (pair (r (some none)) i) (r none) ∈ r (w 1)) := by
    firstOrder; apply Limit.pair_link
  have m : InModel V ![I,H] := by intro i; fin_cases i; exact k; exact h
  have t' := v.product a' b'
  obtain ⟨φ,c⟩ := u
  apply v.filter t' _ _ m φ
  exact fun _ x _ y _ r => c _ v.trans (fun _ => False) _ (((m.cons (v.trans _ t' r)).cons x).cons y)

theorem flat_thin (v : ModelsZFC V) (a' : A ∈ V) (k : Λ ∈ V) (b' : B ∈ V)
    (big : Ordinal.omega0 ≤ κ) (n : B.Nonempty) (h : H ∈ V)
    (s' : ∀ i ∈ prod A Λ, Lists V Λ (slot B H i)) :
    flatten A Λ B H ∈ Thin V Λ A B := by
  have l := flatten_mem v.1 a' k b' h
  refine (thin_iff v.1 k a' b' n).mpr
    ⟨⟨by unfold flatten filterPairs; exact sep_subset,l⟩,?_⟩
  intro a e
  have t := v.1.trans _ a' e
  have r : slice Λ B H a ∈ Thin V Λ Λ B := by
    refine (thin_iff v.1 k k b' n).mpr
      ⟨⟨by unfold slice filterPairs; exact sep_subset,slice_mem v.1 k b' h t⟩,?_⟩
    intro i j
    apply (s' _ (pair_mem_prod.mpr ⟨e,j⟩)).adjust (fun _ u => u)
    intro y p
    exact mem_sep.mpr ⟨(mem_sep.mp p).1,(pair_filterPairs.mp (mem_sep.mp p).2).2⟩
  apply compress v k b' big r (slot_mem v.1 b' l t)
  intro y p
  obtain ⟨i,j,q⟩ := (pair_filterPairs.mp (mem_sep.mp p).2).2
  exact ⟨i,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,(mem_sep.mp p).1⟩,q⟩⟩

theorem expand (m : ModelsZFC M) (v : ModelsZFC V) (sub' : M ⊆ V)
    (u : UniformCover M V κ) (a' : A ∈ M) (k : Λ ∈ M) (b' : B ∈ M)
    (big : Ordinal.omega0 ≤ κ) (n : B.Nonempty) (r : H ∈ Thin V Λ A B) :
    ∃ Y ∈ Thin M Λ A B, H ⊆ Y := by
  obtain ⟨X,h,s',f',c⟩ := lay v (sub' a') (sub' k) (sub' b') r
  obtain ⟨F,g,l,_,q⟩ := u _ (m.1.product a' k) _ b' _ h s' f'
  refine ⟨_,flat_thin m a' k b' big n g (fun _ j => smaller_list (q _ j)),?_⟩
  intro z w
  have p := (in_space.mp (mem_sep.mp r).1).1 w
  obtain ⟨a,j,y,t,rfl⟩ := mem_prod.mp p
  obtain ⟨i,e,b⟩ := c _ _ w
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,t⟩,i,e,l b⟩
end
end CanonicalContinuum.Width
