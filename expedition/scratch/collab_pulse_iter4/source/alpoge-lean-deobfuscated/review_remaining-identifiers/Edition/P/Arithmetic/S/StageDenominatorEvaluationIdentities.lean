/- Reading edition
Combines exponent bounds and common denominator cancellation with coordinate evaluation
identities to transfer bounds and establish nonvanishing of the evaluated stage
denominator.
-/

import P.Arithmetic.C.ClearedStageSectionPolynomials
import P.Vojta.M.MultivariatePolynomialSizeBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ClearedStageSections

namespace StageDenominatorCancellation

variable {s r : ℕ} {φ : Type}

theorem prod_pow_indicator [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : FactorIndex s r φ → R) (i₀ : FactorIndex s r φ) (n : ℕ) :
    ∏ i, F i ^ ClearedStageSections.of_single i₀ n i = F i₀ ^ n := by
  simp [ClearedStageSections.of_single, pow_ite]

theorem kappaWeight_le {ι : Type} [Fintype ι] (κ : RectangleRepresentation ι) (D W : ℕ) :
    κ.sideLength2 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold RectangleRepresentation.sideLength2
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_natAbs_exponents_le {κ : RectangleRepresentation (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.IsAdmissible12 W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem denominator_exponent_le_stage_exponent [Fintype φ] [DecidableEq φ] {P : Wiring s r φ} {D W T θ g : ℕ}
    (hP : P.CutParameters W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : FactorIndex s r φ) : stageExponents P D W j f i ≤ denominatorExponent4 g := by
  obtain ⟨-, -, -, hPSpec, hG, -⟩ := hP
  have h1 := kappaWeight_le (P.shape f) D W
  have h2 := sum_natAbs_exponents_le (hPSpec f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : FactorIndex s r φ) n, ClearedStageSections.of_single i₀ n i ≤ n := fun i₀ n => by
    unfold ClearedStageSections.of_single
    split_ifs <;> omega
  have hk : stageExponents P D W j f i ≤ (P.shape f).sideLength2 D W + P.G j := by
    have h5 := hs (unitFactorIndex (P.shape f).real) ((P.shape f).sideLength2 D W)
    have hSApplied := hs sizeFactorIndex (P.G j)
    simp only [stageExponents, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold denominatorExponent4
  nlinarith

theorem eval_denominator_factor_product [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ stageExponents P D W j f i =
      evalParamsVars c x (unitFactorVariable (P.shape f).real) ^ (P.shape f).sideLength2 D W *
        evalParamsVars c x (size (P.shape f).real) ^ P.G j := by
  simp only [stageExponents, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_indicator]
  cases (P.shape f).real
  · simp [stageFactorPoly, unitFactorIndex, size]
  · simp only [↓reduceIte, prod_pow_indicator]
    simp [stageFactorPoly, unitFactorIndex, sizeFactorIndex, size]

end StageDenominatorCancellation

open StageDenominatorCancellation in
theorem stage_denominator_cancellation : StageDenominatorCancellation := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 hData38 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := hData38
  have hden : E * ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ denominatorExponent4 g = 1 := by
    rw [mul_comm, ← hE]
    simp [boundaryFactor, map_prod, map_pow]
  have key := hFE R (FactorIndex s r φ) (fun i => evalParamsVars c x (stageFactorPoly P 𝓛 i)) (denominatorExponent4 g)
    (stageExponents P D W j f) E (evalParamsVars c x (stageProductPoly P 𝓛 D T j f))
    (fun i => denominator_exponent_le_stage_exponent hP (by omega) j f i) hden
  rw [eval_denominator_factor_product] at key
  calc z.β (some j) f * u ^ κ.sideLength2 D W * v ^ P.G j
      = E * (evalParamsVars c x (stageProductPoly P 𝓛 D T j f) * ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^
          (denominatorExponent4 g - stageExponents P D W j f i)) * (evalParamsVars c x (unitFactorVariable (P.shape f).real) ^
          (P.shape f).sideLength2 D W * evalParamsVars c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, clearedRepresentatives, betaNumeratorPoly, scaledPoly, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = evalParamsVars c x (stageProductPoly P 𝓛 D T j f) := key
    _ = _ := by simp [z, clearedRepresentatives, stageProductPoly, map_prod, map_pow]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

namespace StageFactorBoundsTransfer

variable {s r : ℕ} {φ : Type} (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r)

private theorem bounded_mono159 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : Bounded2 a p) : Bounded2 b p :=
  (polynomial_bound_properties2 σ σ a b p 0).1 h hp

private theorem bounded_X {σ : Type} (v : σ) : Bounded2 1 (X v : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 v

private theorem bounded_one {σ : Type} : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  have h := (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem bounded_zero {σ : Type} : Bounded2 1 (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.1

private theorem bounded_wiring_matrix_entry (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded2 1 (P.eventual_base_mem (genericRepresentatives (γ := 𝓛.γ)) j l k) := by
  unfold Wiring.eventual_base_mem
  split_ifs
  · exact bounded_X _
  · exact bounded_one
  · exact bounded_zero

private theorem bounded_stage_matrix_det (j : ℕ) :
    Bounded2 ((s + r) * (1 + (s + r))) (stageMinorDet (γ := 𝓛.γ) P j) := by
  have h := (polynomial_bound_properties2 (𝓛.γ ⊕ SectionInputIndex s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.eventual_base_mem (genericRepresentatives (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => bounded_wiring_matrix_entry P 𝓛 j _ _)
  simpa [stageMinorDet, Fintype.card_fin] using h

private theorem bounded_renamed_jacobian_det {g : ℕ} (hFamily15 : 𝓛.Size2 g) :
    Bounded2 (r * (2 * g + r)) (jacobianDetPoly (φ := φ) 𝓛) := by
  have hρ : ∀ i, Bounded2 g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (polynomial_bound_properties2 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (hFamily15.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded2 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (polynomial_bound_properties2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have hSumIndexAux := (polynomial_bound_properties2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at hSumIndexAux
  exact (polynomial_bound_properties2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ SectionInputIndex s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 hSumIndexAux _

private theorem bounded_stage_factor [Fintype φ] {D W T θ e t g : ℕ}
    (hData38 : StageParameterHypotheses D W T θ e t g P 𝓛)
    (i : FactorIndex s r φ) : Bounded2 ((g + 2) ^ 4) (stageFactorPoly P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := hData38.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact bounded_mono159 h1 (bounded_X _)
  · exact bounded_mono159 h1 (bounded_X _)
  · exact bounded_mono159 h1 (bounded_X _)
  · refine bounded_mono159 ?_ (bounded_stage_matrix_det P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show Bounded2 _ (triangular j f (k, k))
    simp only [triangular, le_refl, ↓reduceIte]
    exact bounded_mono159 h1 (bounded_X _)
  · refine bounded_mono159 ?_ (bounded_renamed_jacobian_det 𝓛 hData38.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R)

private theorem eval_stage_denominator (g : ℕ) :
    evalParamsVars c x (boundaryFactor P 𝓛 g) = ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ denominatorExponent4 g := by
  simp [boundaryFactor, map_prod, map_pow]

private theorem eval_cleared_numerator (g : ℕ) (k : FactorIndex s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    evalParamsVars c x (scaledPoly P 𝓛 g k a) =
      evalParamsVars c x a * ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ (denominatorExponent4 g - k i) := by
  simp [scaledPoly, map_mul, map_prod, map_pow]

private theorem exists_bounded_degree_eval_factorization (hFE : ComplementaryPowerCancellation) {g : ℕ}
    (hScaledBounded : ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a))
    (E : R) (hE : evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : Bounded2 ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      evalParamsVars c x a = E * evalParamsVars c x A := by
  have hRenamed : E * ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ denominatorExponent4 g = 1 := by
    rw [← eval_stage_denominator, mul_comm]; exact hE
  have h := hFE R (FactorIndex s r φ) (fun i => evalParamsVars c x (stageFactorPoly P 𝓛 i)) (denominatorExponent4 g) 0 E
    (evalParamsVars c x a) (fun _ => Nat.zero_le _) hRenamed
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨scaledPoly P 𝓛 g 0 a, (hScaledBounded 0 a ha).1, ?_⟩
  rw [eval_cleared_numerator]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem exists_bounded_stage_factor_inverse [DecidableEq φ] (hFE : ComplementaryPowerCancellation) {g : ℕ}
    (hScaledBounded : ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a))
    (E : R) (hE : evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1) (i : FactorIndex s r φ) :
    ∃ a', evalParamsVars c x (stageFactorPoly P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * evalParamsVars c x A := by
  have hRenamed : E * ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ denominatorExponent4 g = 1 := by
    rw [← eval_stage_denominator, mul_comm]; exact hE
  have hk : ∀ i', of_single i 1 i' ≤ denominatorExponent4 g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold of_single denominatorExponent4
    split_ifs <;> omega
  have h := hFE R (FactorIndex s r φ) (fun i => evalParamsVars c x (stageFactorPoly P 𝓛 i)) (denominatorExponent4 g)
    (of_single i 1) E 1 hk hRenamed
  have hProdSingleEval : ∏ i', evalParamsVars c x (stageFactorPoly P 𝓛 i') ^ of_single i 1 i' =
      evalParamsVars c x (stageFactorPoly P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [of_single]
    · intro b _ hb; simp [of_single, hb]
    · simp
  rw [hProdSingleEval] at h
  refine ⟨E * evalParamsVars c x (scaledPoly P 𝓛 g (of_single i 1) 1), ?_,
    scaledPoly P 𝓛 g (of_single i 1) 1, (hScaledBounded _ 1
        (bounded_mono159 (Nat.one_le_pow _ _ (by omega)) bounded_one)).1, rfl⟩
  rw [eval_cleared_numerator, map_one]
  linear_combination h

end StageFactorBoundsTransfer

open StageFactorBoundsTransfer in
theorem stage_factor_bounds_transfer : StageFactorBoundsTransfer := by
  intro hFE hPrev hIndexJ s r D W T θ e t g φ _ _ P 𝓛 hData38 hScaledBounded R _ c x E hE q q' z
  have key : ∀ i, q' (evalParamsVars c x (stageFactorPoly P 𝓛 i)) := fun i =>
    ⟨exists_bounded_degree_eval_factorization P 𝓛 c x hFE hScaledBounded E hE _ (bounded_stage_factor P 𝓛 hData38 i),
      exists_bounded_stage_factor_inverse P 𝓛 c x hFE hScaledBounded E hE i⟩
  have hqOne : q' 1 := by
    have h1 : Bounded2 ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      bounded_mono159 (Nat.one_le_pow _ _ (by omega)) bounded_one
    obtain ⟨A, hA, hA'⟩ := exists_bounded_degree_eval_factorization P 𝓛 c x hFE hScaledBounded E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (evalParamsVars c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact hqOne
    · exact key (.inr (.inr (.inl ())))
  · rw [← (hPrev s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => evalParamsVars c x (coord2 l)) _)
    rw [hIndexJ s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

private lemma bounded_X_of_one_le2 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded2 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma bounded_one9 {σ : Type} (n : ℕ) : Bounded2 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma bounded_scale_polynomial {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded2 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact bounded_one9 n
  · exact bounded_X_of_one_le2 hn _

private lemma eval_eq_mul_cleared_numerator_zero (hF : ComplementaryPowerCancellation) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : SectionInputIndex s r φ → R) (E : R) (hE : evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : evalParamsVars c x a = E * evalParamsVars c x (scaledPoly P 𝓛 g 0 a) := by
  have hRenamed : E * ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ denominatorExponent4 g = 1 := by
    rw [mul_comm]
    simpa [boundaryFactor, map_prod, map_pow] using hE
  have h := hF R (FactorIndex s r φ) (fun i => evalParamsVars c x (stageFactorPoly P 𝓛 i)) (denominatorExponent4 g) 0 E
    (evalParamsVars c x a) (fun _ => Nat.zero_le _) hRenamed
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [scaledPoly, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem stage_coordinate_bound_transfer : StageEntryPolynomialRepresentation := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr hEval R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded2 ((g + 2) ^ 4) a → q (evalParamsVars c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, eval_eq_mul_cleared_numerator_zero hF P 𝓛 g c x E hE a⟩
  have hEntryProp : ∀ j f i, q (E * evalParamsVars c x (entryNumeratorPoly P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (hEval j f i).1, rfl⟩
  have hEntryEq : ∀ j f i a, entryNumeratorPoly P 𝓛 g j f i = scaledPoly P 𝓛 g 0 a → q (evalParamsVars c x a) :=
    fun j f i a h => ⟨_, (hEval j f i).1, by rw [h]; exact eval_eq_mul_cleared_numerator_zero hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (bounded_X_of_one_le2 hpos _), fun k => free _ (bounded_X_of_one_le2 hpos _)⟩,
    fun a => ⟨free _ (bounded_X_of_one_le2 hpos _), free _ (bounded_scale_polynomial hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact hEntryEq 0 f (.inl (.inl (.inl none))) _ rfl
  · exact hEntryProp 0 f _
  · exact hEntryProp 0 f _
  · exact hEntryProp _ f _
  · exact hEntryEq 0 f (.inr none) _ rfl
  · exact hEntryEq (j.getD 0) f (.inr (some q')) _ rfl

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

namespace StageInputReconstruction

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem eval_cleared_zero_div_eq (hF : ComplementaryPowerCancellation) (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r)
    (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R)
    (hden : evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * evalParamsVars c x (scaledPoly P 𝓛 g 0 a) = evalParamsVars c x a := by
  have hE : E * ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ denominatorExponent4 g = 1 := by
    rw [boundaryFactor, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (FactorIndex s r φ) (fun i => evalParamsVars c x (stageFactorPoly P 𝓛 i)) (denominatorExponent4 g) 0 E
    (evalParamsVars c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [scaledPoly, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end StageInputReconstruction

open StageInputReconstruction in
theorem stage_input_reconstruction : StageInputReconstruction := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, Wiring.variableAssignment, clearedRepresentatives, entryNumeratorPoly, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (eval_cleared_zero_div_eq hF P 𝓛 c x E hden _).symm

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2
open ClearedStageSections

theorem section_input_of_coordinate_bound : SectionInputsOfAllEntries := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

namespace StageDenominatorNonvanishing

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_section_coordinate (c : γ → F) (z : SystemData2 s r φ F) (l : Fin s ⊕ Fin r) :
    evalParamsVars c (tailCoords z) (coord2 (γ := γ) (φ := φ) l) = z.x l := by
  simp [evalParamsVars, coord2, tailCoords]

theorem eval_section_tangent_entry (c : γ → F) (z : SystemData2 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    evalParamsVars c (tailCoords z) (tangentVariable (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [evalParamsVars, tangentVariable, tailCoords]

theorem eval_section_u (c : γ → F) (z : SystemData2 s r φ F) (a : Bool) :
    evalParamsVars c (tailCoords z) (unitFactorVariable (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [evalParamsVars, unitFactorVariable, tailCoords]

theorem eval_section_v_true (c : γ → F) (z : SystemData2 s r φ F) :
    evalParamsVars c (tailCoords z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [evalParamsVars, size, tailCoords]

theorem eval_formal_triangular_diagonal (c : γ → F) (z : SystemData2 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    evalParamsVars c (tailCoords z) (triangular (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [evalParamsVars, triangular, tailCoords]

end StageDenominatorNonvanishing

open StageDenominatorNonvanishing in
theorem eval_stage_denominator_ne_zero : StageDenominatorNonvanishing := by
  intro hF hIndexJ s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU hUAux
  rw [boundaryFactor, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show stageFactorPoly P 𝓛 (.inl l) = coord2 l from rfl, eval_section_coordinate]
    exact hU.1 l
  · rw [show stageFactorPoly P 𝓛 (.inr (.inl a)) = unitFactorVariable a from rfl, eval_section_u]
    exact (hU.2.1 a).1
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, eval_section_v_true]
    exact (hU.2.1 true).2
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inr (.inl j)))) = stageMinorDet P j from rfl,
      (hF s r φ 𝓛.γ F P c (tailCoords z) z fun l k => (eval_section_tangent_entry c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      triangular j f (i, i) from rfl, eval_formal_triangular_diagonal]
    exact (hU.2.2 j).2 f i
  · rw [show stageFactorPoly P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = jacobianDetPoly 𝓛 from rfl,
      ← hIndexJ s r φ F 𝓛 c (tailCoords z)]
    simpa only [eval_section_coordinate] using hUAux

end ArithmeticCore.FixedDegree2

end
