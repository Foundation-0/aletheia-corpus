import Continuum.BinaryChain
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

def New (I P R H x : Z) := ∀ i ∈ I, ∀ y ∈ P, pair i y ∈ H → ¬ Common P R x y
def Try (I P R D H x : Z) := (∃ y ∈ D, New I P R H y) → New I P R H x

def Separated (I P R F : Z) := ∀ i ∈ I, ∀ x, pair i x ∈ F → New i P R F x

def Maximal (I P R D F : Z) :=
  ∀ p ∈ D, ∃ i ∈ I, ∃ q ∈ P, pair i q ∈ F ∧ Common P R p q

theorem try_code (i p r d f x : ι) :
    Expressible (fun _ v => Try (v i) (v p) (v r) (v d) (v f) (v x)) := by
  unfold Try New Common; firstOrder

theorem new_iff (i : A ⊆ I) : New I P R (takeBelow A H) x ↔ New A P R H x :=
  ⟨fun h a b y v u => h a (i b) y v (take_pair.mpr ⟨u,b⟩),
    fun h a _ y v u => h a (take_pair.mp u).2 y v (take_pair.mp u).1⟩

theorem attempt (b : Base M P R) (r : Θ ∈ M) (l : HistoryDC M δ)
    (d : D ∈ M) (o : D.Nonempty) :
    ∃ F ∈ M, IsFunc Θ D F ∧ ∀ i ∈ Θ, ∀ p, pair i p ∈ F →
      (∃ q ∈ D, New i P R F q) → New i P R F p := by
  have m := b.model
  let C := filterPairs (prod (histories M Θ D) D) (Try Θ P R D)
  have c : C ∈ M := by
    let v := fun a : Fin 4 => some (some (some a))
    have e : InModel M ![Θ,P,R,D] := by
      intro i; fin_cases i; exact r; exact b.order.conditions; exact b.order.order; exact d
    exact Long.filter_in m (m.product (histories_mem m r d) d)
      (try_code (v 0) (v 1) (v 2) (v 3) (some none) none) e (fun _ _ _ => Iff.rfl)
  have j := isOrdinal_toZFSet δ
  have t : ∀ i ∈ Θ, ∀ H ∈ M, IsFunc i D H → ∃ y ∈ D, pair H y ∈ C := by
    intro i a H h f
    have z := in_histories (j.isTransitive _ a) h f
    by_cases y : ∃ p ∈ D, New Θ P R H p
    · obtain ⟨p,u,v⟩ := y
      exact ⟨_,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,u⟩,fun _ => v⟩⟩
    obtain ⟨p,u⟩ := o
    exact ⟨_,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,u⟩,fun k => (y k).elim⟩⟩
  obtain ⟨F,h,f,z⟩ := l _ d _ c t
  refine ⟨F,h,f,?_⟩
  rintro i a p e ⟨q,u,v⟩
  have s := j.isTransitive _ a
  exact (new_iff s).mp ((pair_filterPairs.mp (z _ a _ e)).2 ⟨q,u,(new_iff s).mpr v⟩)

theorem no_full (l : Binary.Chain M P R δ) (h : F ∈ M) (u : D ⊆ P) (f : IsFunc Θ D F) :
    ¬ Separated Θ P R F := by
  have t : IsFunc Θ P F := by
    refine ⟨?_,f.2⟩
    intro z k
    obtain ⟨i,a,x,b,rfl⟩ := mem_prod.mp (f.1 k)
    exact pair_mem_prod.mpr ⟨a,u b⟩
  obtain ⟨i,a,j,b,e,p,v,q,w,x,r,s,n⟩ := l _ h t
  intro c
  have o := isOrdinal_toZFSet δ
  rcases (o.mem a).mem_trichotomous (o.mem b) with k|k|k
  · exact c j b _ w i k _ (pair_mem_prod.mp (t.1 v)).2 v ⟨x,r,n,s⟩
  · exact e k
  exact c i a _ v j k _ (pair_mem_prod.mp (t.1 w)).2 w ⟨x,r,s,n⟩

end
end CanonicalContinuum.ChainCondition
