import Continuum.IsolationList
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

def Hit (M I J T B H A y : Z) :=
  (∃ j ∈ J, ∃ k ∈ I, y = pair j k ∧ First M I T H A j) ∧ ∃ x ∈ B, pair y x ∈ T

def Rule (M I J Y T B H y : Z) :=
  (∃ z ∈ Y, Hit M I J T B H I z) → Hit M I J T B H I y

def Legal (M I J T B H : Z) :=
  ∀ a ∈ I, ∀ y, pair a y ∈ H →
    (∃ z ∈ prod J I, Hit M I J T B H a z) → Hit M I J T B H a y

theorem hit_code (i j t b h a y : ι) :
    Expressible (fun M v => Hit M (v i) (v j) (v t) (v b) (v h) (v a) (v y)) := by
  unfold Hit
  apply Expressible.conj
  · iterate 2 apply Expressible.bounded
    exact Expressible.conj (by firstOrder) (first_code _ _ _ _ _)
  firstOrder

theorem rule_code (i j s t b h y : ι) :
    Expressible (fun M v => Rule M (v i) (v j) (v s) (v t) (v b) (v h) (v y)) := by
  unfold Rule
  apply Expressible.impl
  · apply Expressible.bounded
    exact hit_code _ _ _ _ _ _ _
  exact hit_code _ _ _ _ _ _ _

theorem hit_take (s : A ⊆ I) : Hit M I J T B (takeBelow A H) I y ↔ Hit M I J T B H A y := by
  unfold Hit
  simp only [first_take s]

theorem play (m : ModelsZF M) (i : Γ ∈ M) (j : J ∈ M) (t : T ∈ M) (b : B ∈ M)
    (l : (Γ).Nonempty) (r : J.Nonempty) (d : HistoryDC M γ) :
    ∃ H ∈ M, IsFunc Γ (prod J Γ) H ∧ Legal M Γ J T B H := by
  let Y := prod J Γ
  let U := histories M Γ Y
  let R := filterPairs (prod U Y) (Rule M Γ J Y T B)
  have y := m.product j i
  have q : R ∈ M := by
    let v := fun a : Fin 5 => some (some (some a))
    have g : InModel M ![Γ,J,Y,T,B] := by
      intro k; fin_cases k; exact i; exact j; exact y; exact t; exact b
    exact Long.filter_in m (m.product (histories_mem m i y) y)
      (rule_code (v 0) (v 1) (v 2) (v 3) (v 4) (some none) none) g (fun _ _ _ => Iff.rfl)
  have ready : ∀ a ∈ Γ, ∀ h ∈ M, IsFunc a Y h → ∃ z ∈ Y, pair h z ∈ R := by
    intro a v H u f
    have h : H ∈ U := in_histories ((isOrdinal_toZFSet _).isTransitive _ v) u f
    by_cases e : ∃ z ∈ Y, Hit M Γ J T B H Γ z
    · obtain ⟨z,c,k⟩ := e
      exact ⟨_,c,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,c⟩,fun _ => k⟩⟩
    obtain ⟨x,x'⟩ := l
    obtain ⟨z,z'⟩ := r
    have c := pair_mem_prod.mpr ⟨z',x'⟩
    exact ⟨_,c,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,c⟩,fun v => (e v).elim⟩⟩
  obtain ⟨H,u,f,w⟩ := d _ y _ q ready
  refine ⟨H,u,f,?_⟩
  rintro a v z p ⟨s,c,e⟩
  have k := (isOrdinal_toZFSet _).isTransitive _ v
  exact (hit_take k).mp ((pair_filterPairs.mp (w a v z p)).2
    ⟨s,c,(hit_take k).mpr e⟩)

end
end CanonicalContinuum.Isolation
