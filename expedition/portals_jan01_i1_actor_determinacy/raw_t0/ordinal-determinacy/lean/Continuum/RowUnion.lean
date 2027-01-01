import Continuum.RowWidth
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

def window (I B D F a : Z) := filterPairs (prod I B) fun i y =>
  ∃ H ∈ D, pair i H ∈ F ∧ pair a y ∈ H

theorem window_mem (v : ModelsZF V) (k : I ∈ V) (b' : B ∈ V)
    (d : D ∈ V) (h : F ∈ V) (e : a ∈ V) :
    window I B D F a ∈ V := by
  let w := fun i : Fin 3 => some (some (some i))
  have u : Expressible (fun _ (r : Option (Option (Option (Fin 3))) → Z) =>
    ∃ H ∈ r (w 0), pair (r (some none)) H ∈ r (w 1) ∧ pair (r (w 2)) (r none) ∈ H) := by
    firstOrder
  have m : InModel V ![D,F,a] := by intro i; fin_cases i; exact d; exact h; exact e
  have t' := v.product k b'
  obtain ⟨φ,c⟩ := u
  apply v.filter t' _ _ m φ
  exact fun _ x _ y _ r => c _ v.trans (fun _ => False) _ (((m.cons (v.trans _ t' r)).cons x).cons y)

theorem thin_union (v : ModelsZFC V) (k : Λ ∈ V) (a' : A ∈ V) (b' : B ∈ V)
    (big : Ordinal.omega0 ≤ κ) (n : B.Nonempty)
    (d : D ∈ V) (s' : D ⊆ Thin V Λ A B) (h : F ∈ V) (f' : UniqueValues F) :
    priorSet (prod A B) Λ D F ∈ Thin V Λ A B := by
  have u := in_space.mp (prior_mem v.1 (v.1.product a' b') k d h)
  refine (thin_iff v.1 k a' b' n).mpr ⟨u,?_⟩
  intro a e
  have z := v.1.trans _ a' e
  have w : window Λ B D F a ∈ Thin V Λ Λ B := by
    refine mem_sep.mpr ⟨in_space.mpr ⟨by unfold window filterPairs; exact sep_subset,window_mem v.1 k b' d h z⟩,?_⟩
    intro i _
    by_cases p : ∃ H ∈ D, pair i H ∈ F
    · obtain ⟨H,l,t⟩ := p
      obtain ⟨f,r,j,c⟩ := (mem_sep.mp (s' l)).2 _ e
      refine ⟨_,r,j,?_⟩
      intro x y' q
      obtain ⟨_,_,_,b,g⟩ := pair_filterPairs.mp q
      exact c _ y' (f' b t ▸ g)
    obtain ⟨b,r⟩ := n
    refine ⟨_,v.1.product k (v.1.sing (v.1.trans _ b' r)),?_,?_⟩
    · apply isFunc_iff.mpr
      refine ⟨prod_sub (fun _ j => j) (fun _ j => mem_singleton.mp j ▸ r),?_,?_⟩
      · exact fun {_ _ _} i j => (mem_singleton.mp (pair_mem_prod.mp i).2).trans
          (mem_singleton.mp (pair_mem_prod.mp j).2).symm
      exact fun _ j => ⟨b,r,pair_mem_prod.mpr ⟨j,mem_singleton.mpr rfl⟩⟩
    intro x _ q
    obtain ⟨_,H,j,c,_⟩ := pair_filterPairs.mp q
    exact (p ⟨H,j,c⟩).elim
  apply compress v k b' big w (slot_mem v.1 b' u.2 z)
  intro x r
  obtain ⟨y',t'⟩ := mem_sep.mp r
  obtain ⟨_,i,j,H,p,q,o⟩ := mem_sep.mp t'
  exact ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,y'⟩,H,p,q,o⟩⟩
end
end CanonicalContinuum.Width
