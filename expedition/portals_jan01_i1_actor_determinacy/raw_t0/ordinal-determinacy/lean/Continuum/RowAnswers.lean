import Continuum.ShortPredense
namespace CanonicalContinuum.ChainCondition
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
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

def domain (P I F x : Z) := P.sep fun p => ∃ i ∈ I, pair (pair x i) p ∈ F

def report (A I P H F x : Z) := filterPairs (prod A I) fun a i =>
  ∃ p ∈ P, pair a p ∈ H ∧ pair (pair x i) p ∈ F

theorem domain_mem (m : ModelsZF M) (p : P ∈ M) (i : I ∈ M) (f : F ∈ M) (a : x ∈ M) :
    domain P I F x ∈ M := by
  have d : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ t ∈ v (some 0), pair (pair (v (some 1)) t) (v none) ∈ v (some 2)) := by
    apply Expressible.bounded
    exact Limit.pair_link _ _ _ _
  exact d.sep m p ![I,x,F] (by intro k; fin_cases k; exact i; exact a; exact f)

theorem report_mem (m : ModelsZF M) (a : A ∈ M) (i : I ∈ M) (p : P ∈ M)
    (h : H ∈ M) (f : F ∈ M) (l : x ∈ M) : report A I P H F x ∈ M := by
  let c := fun j : Fin 4 => some (some (some j))
  have d : Expressible (fun _ (v : Forcing.Three (Fin 4) → Z) =>
      ∃ q ∈ v (c 0), pair (v (some none)) q ∈ v (c 1) ∧
        pair (pair (v (c 3)) (v none)) q ∈ v (c 2)) := by
    apply Expressible.bounded
    exact Expressible.conj (by firstOrder) (Limit.pair_link _ _ _ _)
  have e : InModel M ![P,H,F,x] := by intro j; fin_cases j; exact p; exact h; exact f; exact l
  exact Long.filter_in m (m.product a i) d e (fun _ _ _ => Iff.rfl)

theorem report_func (b : Base M P R) (v : Limit.Answers F X I P R) (a : x ∈ X)
    (s : IsFunc A (domain P I F x) H) : IsFunc A I (report A I P H F x) := by
  refine ⟨?_,fun j k => ?_⟩
  · unfold report filterPairs; exact sep_subset
  obtain ⟨p,t,u⟩ := s.2 _ k
  obtain ⟨r,i,d,c⟩ := mem_sep.mp (pair_mem_prod.mp (s.1 t)).2
  refine ⟨i,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,d⟩,p,r,t,c⟩,?_⟩
  intro y l
  obtain ⟨z,q,o,e,g⟩ := pair_filterPairs.mp l
  obtain rfl := u q e
  exact v _ a _ (pair_mem_prod.mp z).2 _ o g _ d _ r c ⟨_,r,b.reflexive r,b.reflexive r⟩

def Bound (P I F x y : Z) := ∀ i ∈ I, ∀ p ∈ P, pair (pair x i) p ∈ F → i ∈ y

theorem Control.one (w : Control M P R δ) (l : δ ≤ κ) (k : Rows.Level M κ)
    (f : F ∈ M) (v : Limit.Answers F X Λ P R) (e : X ∈ M) (a : x ∈ X) :
    ∃ y ∈ Λ, Bound P Λ F x y := by
  have b := w.base
  have m := b.model
  have i := k.cardinal.1
  have p := b.order.conditions
  have t := m.trans _ e a
  obtain ⟨α,d,H,h,j,_,r⟩ := w.maximal (domain_mem m p i f t) (by unfold domain; exact sep_subset)
  have z := d.trans_le l
  obtain ⟨β,u,s⟩ := k.regular _ z _ (report_mem m (low m i z) i p h f t)
    (report_func b v a j)
  have o := (k.cardinal.limit m k.infinite.le).succ_lt u
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr o,?_⟩
  intro y c q g l
  obtain ⟨a₁,u₁,s₁,x₁,k₁,b₁⟩ := r q (mem_sep.mpr ⟨g,y,c,l⟩)
  obtain ⟨_,v₁,r₁,t₁⟩ := mem_sep.mp (pair_mem_prod.mp (j.1 k₁)).2
  obtain rfl := v x a y c q g l _ r₁ _ x₁ t₁ b₁
  have z' := s a₁ u₁ y (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u₁,c⟩,s₁,x₁,k₁,t₁⟩)
  obtain ⟨ρ,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp c
  apply Ordinal.toZFSet_mem_toZFSet_iff.mpr
  apply Order.lt_succ_iff.mpr
  by_contra! d'
  exact mem_irrefl _ (z' (Ordinal.toZFSet_mem_toZFSet_iff.mpr d'))

end
end CanonicalContinuum.ChainCondition
