import Continuum.IsolationCode
namespace CanonicalContinuum.Isolation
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

def Reads (M I J Y T F t : Z) := ∃ A ∈ I, ∃ H ∈ M, IsFunc A Y H ∧ IsFunc A I F ∧
  First M I T H A t ∧ ∀ a ∈ A, ∃ j ∈ J, ∃ k ∈ I, ∃ y ∈ M, y = pair j k ∧
    pair a y ∈ H ∧ pair a k ∈ F ∧ First M I T H a j

theorem reads_code (i j y t f x : ι) :
    Expressible (fun M v => Reads M (v i) (v j) (v y) (v t) (v f) (v x)) := by
  unfold Reads
  apply Expressible.bounded
  apply Expressible.bound
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Expressible.conj (first_code _ _ _ _ _)
  apply Expressible.boundedAll
  iterate 2 apply Expressible.bounded
  apply Expressible.bound
  iterate 3 apply Expressible.conj (by firstOrder)
  exact first_code _ _ _ _ _

theorem enumerate (m : ModelsZF M) (i : I ∈ M) (j : J ∈ M) (t : T ∈ M)
    (o : I.IsOrdinal) (p : J.IsOrdinal)
    (h : ∀ x ∈ J, ∃ F ∈ M, ∃ A ∈ I, ∃ H ∈ M, Certificate M I J T H A F x) :
    Lists M (SmallGraphs M I) J := by
  let r := Reads M I J (prod J I) T
  let L := filterPairs (prod (SmallGraphs M I) J) r
  have u : L ∈ M := by
    let d := fun a : Fin 4 => some (some (some a))
    have l : InModel M ![I,J,prod J I,T] := by
      intro k; fin_cases k; exact i; exact j; exact m.product j i; exact t
    exact Long.filter_in m (m.product (graphs_mem m i) j)
      (reads_code (d 0) (d 1) (d 2) (d 3) (some none) none) l (fun _ _ _ => Iff.rfl)
  refine ⟨L,u,?_,?_⟩
  · intro F x y a b
    obtain ⟨v,A,c,H,_,d⟩ := pair_filterPairs.mp a
    obtain ⟨w,B,_,G,_,e⟩ := pair_filterPairs.mp b
    exact certificate_unique (T := T) (F := F) (H := H) (G := G) (B := B)
      o p c (pair_mem_prod.mp v).2 (pair_mem_prod.mp w).2 d e
  intro x b
  obtain ⟨F,f,A,a,H,v,c⟩ := h x b
  have k : F ∈ SmallGraphs M I :=
    mem_sep.mpr ⟨in_histories (o.isTransitive _ a) f c.2.1,A,a,c.2.1⟩
  exact ⟨F,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,b⟩,A,a,H,v,c⟩⟩

def shortCode (H A I J : Z) := filterPairs (prod A I) fun a k =>
  ∃ y ∈ prod J I, pair a y ∈ H ∧ ∃ j ∈ J, y = pair j k

theorem code_mem (m : ModelsZF M) (i : I ∈ M) (j : J ∈ M) (h : H ∈ M) (l : A ∈ M) :
    shortCode H A I J ∈ M := by
  let d := fun a : Fin 3 => some (some (some a))
  have t : InModel M ![prod J I,H,J] := by
    intro k; fin_cases k; exact m.product j i; exact h; exact j
  have e : Expressible (fun _ (v : Forcing.Three (Fin 3) → Z) =>
      ∃ y ∈ v (d 0), pair (v (some none)) y ∈ v (d 1) ∧ ∃ a ∈ v (d 2), y = pair a (v none)) := by
    firstOrder
  exact Long.filter_in m (m.product l i) e t (fun _ _ _ => Iff.rfl)

theorem projected (h : IsFunc A (prod J I) H) :
    IsFunc A I (shortCode H A I J) := by
  refine ⟨?_,fun a b => ?_⟩
  · unfold shortCode filterPairs; exact sep_subset
  obtain ⟨y,c,d⟩ := h.2 a b
  have v := (pair_mem_prod.mp (h.1 c)).2
  obtain ⟨j,l,k,r,rfl⟩ := mem_prod.mp v
  refine ⟨k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,r⟩,_,v,c,_,l,rfl⟩,?_⟩
  intro z t
  obtain ⟨_,_,_,s,_,_,rfl⟩ := pair_filterPairs.mp t
  exact (pair_inj.mp (d _ s)).2

end
end CanonicalContinuum.Isolation
