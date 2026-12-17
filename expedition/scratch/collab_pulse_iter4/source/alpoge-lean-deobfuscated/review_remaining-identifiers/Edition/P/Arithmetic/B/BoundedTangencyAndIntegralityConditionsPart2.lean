/- Reading edition
Packages tangent equations and monic relations into indexed conditions over field
extensions and combines their individual bounds to control the full system.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfacesPart2
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

namespace ModelRelationBounds

theorem univariate_coefficient_bound_mono {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => PolynomialBoundProperties.polynomial_bound_mono h (hq.2 k)⟩

theorem add_two_pow_four_le_admissible_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold baseGrowth
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem val_prod_le_add {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold baseGrowth
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem condition_count_le_twice_sq_add_one {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith

theorem bounded_universal_vanishing_on_open (hReduce10 : rootConditionDefinable) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (hWBound18 : UnivariateCoefficientBound b W)
    (hD : UnivariateCoefficientBound b D) (hP : UnivariateCoefficientBound b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (evalCoeffPoly (algebraMap S S' ∘ c) t ϑ W = 0 →
        evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    BoundedExistentialPresentation (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := hReduce10 γ ι s b W D P hW hWBound18 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => PolynomialBoundProperties.polynomial_bound_mono hB (PolynomialBoundProperties.bounded_rename25 (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)

def tangencyAt (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : IntegralVars γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular2 c' t ϑ → ∑ l, aeval (𝒮.coord2 c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.coord2 c' t ϑ l * 𝒮.logDeriv4 c' t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) 0) l) = 0

def IntegralRelationAt (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : IntegralVars γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular2 c' t ϑ → ∀ y, 𝒮.logDerivMinor c' t ϑ I ≠ 0 →
    let v := 𝒮.logDeriv4 c' t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.logDerivMinor c' t ϑ I' / 𝒮.logDerivMinor c' t ϑ I) (coeffPolys u b I l k) * v l ^ (k : ℕ) = 0

def ModelRelation : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (IntegralVars γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), tangencyAt 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        IntegralRelationAt 𝒮 n b I l S S' c u t ϑ

theorem all_conditions_iff_model_relations (S : Type) [Field S] [CharZero S] (c : γ → S) (u : IntegralVars γ σ s r n → S) :
    (∀ j, ModelRelation 𝒮 ρ n j S c u) ↔ integralityHolds 𝒮 ρ c n (directionVectors u) (coeffPolys u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm hWitness l => h (.inr (b, I, l)) S' t ϑ hreg y hm hWitness⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ hWitness
      exact (h S' t ϑ hreg b).2 I y hm hWitness l

end ModelRelationBounds

open ModelRelationBounds in
theorem bounded_model_relations_of_components : integralityAssembly := by
  intro hInitial hReduce10 htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, hAux, hconj⟩ := hInitial
  have hW : UnivariateCoefficientBound (G g) 𝒮.W :=
    univariate_coefficient_bound_mono ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (add_two_pow_four_le_admissible_growth hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := add_two_pow_four_le_admissible_growth hG (G g)
  have hTermBound : ∀ j, BoundedExistentialPresentation (ModelRelation 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact bounded_universal_vanishing_on_open hReduce10 𝒮.W D P 𝒮.monic hW hD hP hB (tangencyAt 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact bounded_universal_vanishing_on_open hReduce10 𝒮.W D P 𝒮.monic hW hD hP hB (IntegralRelationAt 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using condition_count_le_twice_sq_add_one hs ha
  exact hAux _ _ _ _ _ (all_conditions_iff_model_relations 𝒮 ρ n) (hmono _ _ _ _ _ (val_prod_le_add hG hK (G^[2] g)) (hconj _ _ _ _ _ hTermBound))

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
