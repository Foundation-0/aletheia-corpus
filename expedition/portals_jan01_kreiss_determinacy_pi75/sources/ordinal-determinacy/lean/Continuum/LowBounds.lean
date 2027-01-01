import Continuum.LowCover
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
variable {o : Omega.Big M ε} {r₀ : PowerBound M ε}
local notation "C₀" => ε.toZFSet

theorem small_bound (m : ModelsZF M) (o : Omega.Big M ε) (h : X ∈ M)
    (s : X ⊆ E₀) (l : SmallDomain M ε (X : Set Z)) :
    ∃ β < ε, X ⊆ β.toZFSet := by
  by_cases n : X.Nonempty
  · obtain ⟨α,a,F,f,u,c⟩ := l
    obtain ⟨G,g,t,v⟩ := Columns.total m (o.low m a) h n f u c
    obtain ⟨β,k,b⟩ := o.reg _ a _ g (Companion.widen s t)
    refine ⟨_,(o.limit m).succ_lt k,?_⟩
    intro x r
    obtain ⟨i,d,z⟩ := v _ r
    rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one,mem_insert_iff]
    exact (((isOrdinal_toZFSet ε).mem (s r)).subset_iff_eq_or_mem
      (isOrdinal_toZFSet β)).mp (b i d _ z)
  exact ⟨0,(o.limit m).pos,fun _ k => (n ⟨_,k⟩).elim⟩

theorem image_bound (m : ModelsZF M) (o : Omega.Big M ε) (h : X ∈ M)
    (a : SmallDomain M ε (X : Set Z)) (t : F ∈ M) (u : UniqueValues F) :
    ∃ β < ε, ∀ x ∈ X, ∀ i ∈ E₀, pair x i ∈ F → i ∈ β.toZFSet := by
  let Y := (E₀).sep fun i => ∃ x ∈ X, pair x i ∈ F
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1)) := by firstOrder
  have y : Y ∈ M := e.sep m o.card.1 ![X,F] (by intro i; fin_cases i; exact h; exact t)
  obtain ⟨β,d,b⟩ := small_bound m o y sep_subset
    (partial_image_small m o.card.1 h o.card.1 t u a (fun _ k => mem_sep.mp k))
  exact ⟨β,d,fun x i _ j k => b (mem_sep.mpr ⟨j,x,i,k⟩)⟩

theorem shorten (h : Short M ε X) : SmallDomain M ε (X : Set Z) := by
  obtain ⟨i,a,F,f,b,c⟩ := h
  exact ⟨i,a,F,f,isFunc_unique b,c⟩

theorem short_product (m : ModelsZF M) (o : Omega.Big M ε) (r : PowerBound M ε)
    (a : X ∈ M) (b : Y ∈ M) (l : Short M ε X) (t : Short M ε Y) :
    Short M ε (prod X Y) := by
  by_cases n : (prod X Y).Nonempty
  · exact l.product t m o.card.1 r a b n
  have e : prod X Y = ∅ := by ext x; exact ⟨fun i => (n ⟨_,i⟩).elim,by simp⟩
  rw [e,← Ordinal.toZFSet_zero]
  exact small_ordinal m o.card.1 (o.limit m).pos

end
end CanonicalContinuum.Low
