import Continuum.LowOrder
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


def Index (M J t i : Z) := ∃ b ∈ J, ∃ a ∈ b, ∃ u ∈ M, u = pair b i ∧ t = pair u a

theorem index_code (j t i : ι) :
    Expressible (fun M v => Index M (v j) (v t) (v i)) := by firstOrder

include w

theorem bound (h : p ∈ P₀) :
    ∃ β < γ, ∀ b i a, pair (pair b i) a ∈ p → i ∈ β.toZFSet := by
  obtain ⟨v,x,_,α,l,F,f,u,c⟩ := member.mp h
  have m := w.model
  have y := low m w.row l
  by_cases n : p.Nonempty
  · obtain ⟨G,g,d,z⟩ := Columns.total m y v n f u c
    let T := filterPairs (prod p Γ) (Index M E₀)
    have t : T ∈ M := Long.filter_in m (m.product v w.row)
      (index_code (some (some (some 0))) (some none) none)
      (i := fun _ : Fin 1 => E₀) (fun _ => w.height) (fun _ _ _ => Iff.rfl)
    have k (b i a : Z) (s : pair (pair b i) a ∈ p) : i ∈ Γ ∧ pair (pair (pair b i) a) i ∈ T := by
      obtain ⟨r,_,h,o⟩ := (cell (isOrdinal_toZFSet ε).isTransitive).mp (x s)
      exact ⟨h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨s,h⟩,b,r,a,o,_,
        m.ordered (m.trans _ w.height r) (m.trans _ w.row h),rfl,rfl⟩⟩
    have a : IsFunc p Γ T := by
      refine ⟨sep_subset,?_⟩
      intro t e
      obtain ⟨b,_,_,i,_,a,_,rfl⟩ := decode (x e)
      refine ⟨i,(k _ _ _ e).2,?_⟩
      intro j s
      obtain ⟨_,_,_,_,_,_,_,rfl,u⟩ := pair_filterPairs.mp s
      exact (pair_inj.mp (pair_inj.mp u).1).2.symm
    obtain ⟨β,s,r⟩ := w.regular α l _ (m.compose_mem y v w.row g t) (compose_function d a)
    refine ⟨_,w.limit.succ_lt s,?_⟩
    intro b i a e
    obtain ⟨j,o,p⟩ := z _ e
    obtain ⟨y,h⟩ := k _ _ _ e
    have q := r _ o _ (pair_mem_compose.mpr ⟨o,y,_,e,p,h⟩)
    rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one,mem_insert_iff]
    exact (((isOrdinal_toZFSet γ).mem y).subset_iff_eq_or_mem (isOrdinal_toZFSet β)).mp q
  exact ⟨0,Ordinal.omega0_pos.trans w.infinite,fun _ _ _ j => (n ⟨_,j⟩).elim⟩

end
end CanonicalContinuum.Low
