import UniversalDet.OmegaBasic
import UniversalDet.SeedSelect
import UniversalDet.CompanionRestrict

/-!
# Uniform bounds in the response calculation

Every ordinal-indexed short family of nonempty subsets of κ has a
bounded transversal in W. This special form uses the ordinal ordering
of the values and regularity in W, without ambient regularity.
-/
namespace UniversalDet.Response
noncomputable section
open ZFSet
variable {W R : Z} {κ α : Ord}

theorem uniform (m : ModelsZF W) (b : Omega.Big W κ) (ha : α < κ)
    (hr : R ∈ W) (tot : ∀ x ∈ α.toZFSet, ∃ y ∈ κ.toZFSet, pair x y ∈ R) :
    ∃ β < κ, ∀ x ∈ α.toZFSet, ∃ y ∈ κ.toZFSet, y ⊆ β.toZFSet ∧ pair x y ∈ R := by
  have hk := b.card.1
  have cov : Seed.Covered W κ.toZFSet :=
    ⟨_,hk,isOrdinal_toZFSet _,Limit.Packing.Lists.idle m hk⟩
  obtain ⟨f,hf,u,sub,prod,t⟩ := Seed.selector m (b.low m ha) hk hr cov
  have fn : IsFunc α.toZFSet κ.toZFSet f :=
    isFunc_iff.mpr ⟨prod,u,fun x hx => t _ hx (tot x hx)⟩
  obtain ⟨β,hβ,bd⟩ := b.reg α ha f hf fn
  refine ⟨β,hβ,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := t _ hx (tot x hx)
  exact ⟨y,hy,bd x hx y e,sub e⟩

/-- Bound every length-n extension of p whose next letter is a. -/
def Next (W I K T n p i a y : Z) :=
  ∀ g ∈ W, IsFunc n I g → (∀ z ∈ p, z ∈ g) → pair i a ∈ g →
    ∀ x ∈ K, pair g x ∈ T → x ∈ y

def nextBounds (W I K T n p i : Z) :=
  filterPairs (prod I K) (Next W I K T n p i)

theorem next_mem {I K T n p i : Z} (m : ModelsZF W) (hi : I ∈ W) (hk : K ∈ W)
    (ht : T ∈ W) (hn : n ∈ W) (hp : p ∈ W) (hj : i ∈ W) :
    nextBounds W I K T n p i ∈ W := by
  let k := fun j : Fin 6 => some (some (some j))
  have c : Expressible (fun M (v : Option (Option (Option (Fin 6))) → Z) =>
      Next M (v (k 0)) (v (k 1)) (v (k 2)) (v (k 3)) (v (k 4)) (v (k 5))
        (v (some none)) (v none)) := by unfold Next; firstOrder
  obtain ⟨φ,e⟩ := c
  have hv : InModel W ![I,K,T,n,p,i] := by
    intro j; fin_cases j
    exact hi
    exact hk
    exact ht
    exact hn
    exact hp
    exact hj
  have h := m.product hi hk
  apply m.filter h _ _ hv φ
  intro _ a _ d _ f
  exact e _ m.trans _ _ (((hv.cons (m.trans _ h f)).cons a).cons d)

/-- Bound all responses of one fixed arity, with no prefix restriction. -/
def Arity (W I K T n y : Z) :=
  ∀ g ∈ W, IsFunc n I g → ∀ x ∈ K, pair g x ∈ T → x ∈ y

def arities (W I K T : Z) := filterPairs (prod omegaZ K) (Arity W I K T)

theorem arities_mem {I K T : Z} (m : ModelsZF W) (hi : I ∈ W) (hk : K ∈ W)
    (ht : T ∈ W) : arities W I K T ∈ W := by
  let k := fun j : Fin 3 => some (some (some j))
  have c : Expressible (fun M (v : Option (Option (Option (Fin 3))) → Z) =>
      Arity M (v (k 0)) (v (k 1)) (v (k 2)) (v (some none)) (v none)) := by
    unfold Arity; firstOrder
  obtain ⟨φ,e⟩ := c
  have hv : InModel W ![I,K,T] := by intro j; fin_cases j; exact hi; exact hk; exact ht
  have h := m.product m.omega_mem hk
  apply m.filter h _ _ hv φ
  intro _ a _ d _ f
  exact e _ m.trans _ _ (((hv.cons (m.trans _ h f)).cons a).cons d)

end
end UniversalDet.Response
