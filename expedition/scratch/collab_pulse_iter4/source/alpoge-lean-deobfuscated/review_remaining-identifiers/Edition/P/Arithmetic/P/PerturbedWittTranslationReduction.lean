/- Reading edition
Test translated Witt coefficients for submodule membership with dual
linear functionals. Bound monomial evaluations in the filtration and reduce
perturbed evaluations to translated ones modulo the high-index ideal.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittStageCoefficientBoundReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

private def mapCoeffsLinear2 {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeff_map_coeffs2 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (mapCoeffsLinear2 L G).coeff b = L (G.coeff b) := rfl

private theorem coeff_aeval_map_coeffs {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (mapCoeffsLinear2 L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : mapCoeffsLinear2 L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeff_map_coeffs2, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : mapCoeffsLinear2 L (f + g) = mapCoeffsLinear2 L f + mapCoeffsLinear2 L g := by
      ext b
      simp only [coeff_map_coeffs2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem nat_cast_add_witt_var_eq_map {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (CoordPolynomial R fun _ : ι => m + 1)) + wittVariables p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (CoordPolynomial ℤ fun _ : ι => m + 1)) + wittVariables p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [wittVariables, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def integerWittTranslationCoord {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : CoordIndex fun _ : ι => m + 1) : CoordPolynomial ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (CoordPolynomial ℤ fun _ : ι => m + 1)) + wittVariables p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem eval_natCast_add_wittVariables {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : CoordPolynomial R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (CoordPolynomial R fun _ : ι => m + 1)) + wittVariables p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (integerWittTranslationCoord p m a v)) G := by
  simp only [ev, nat_cast_add_witt_var_eq_map (R := R), WittVector.map_coeff]
  rfl

theorem all_coeff_mem_of_translation_bounds : TranslatedWittSubmoduleReduction := by
  intro hPeriodInput hGridPoint p _ m B d K A ι _ _ _ _ _ Z G hB hd hLow hInitialBound γ
  by_contra hγ
  obtain ⟨L, hL, hLMapBot⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have hLVanish : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [hLMapBot, Submodule.mem_bot] at this
  let f : CoordPolynomial K fun _ : ι => m + 1 := mapCoeffsLinear2 L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeff_map_coeffs2 L G
  have key := hPeriodInput hGridPoint p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply hLow
    intro hbAux
    exact (mem_support_iff.mp hb) (by rw [hcoeff, hLVanish _ hbAux])
  · intro a ha c hc
    apply hInitialBound a ha c
    intro hcCond
    rw [mem_support_iff, eval_natCast_add_wittVariables, coeff_aeval_map_coeffs, ← eval_natCast_add_wittVariables] at hc
    exact hc (hLVanish _ hcCond)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

private lemma prod_mem_filtration3 {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : WittMultiIndex fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      evalSpace p K (m + 1) x (indexWeight p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma ev_eq_sum_support {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : CoordPolynomial S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem column_evaluation_filtration_bound : ColumnEvaluationFiltrationBound := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG hBound
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [ev_eq_sum_support]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [ev_eq_sum_support, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hCoeffNe : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (prod_mem_filtration3 (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (prod_mem_filtration3 (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * indexWeight p (1 : ι × κ → ℝ) b + c * indexWeight p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := hBound γ b hCoeffNe
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

theorem tangent_substitution_filtration : BoundedWittTranslationInverse → ActiveKeySubstitutionBound → PerturbedWittJetBound →
    DirectionalSegmentCoeffBound → JacobianThickeningVanishing → TangentSubstitutionFiltration := by
  intro hC hL hO hR hAux p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    hSmall36 hxv hu hCells6 hI hA
  by_cases hkLt5 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have hApplied := hAux p m t k K S σ ν ρ Q x hkLt5 hSmall36 (IsUnit.of_mul_eq_one _ ha')
    subst hApplied
    have h0 : segmentPoint p m x v (0 : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) = 0 := by simp [segmentPoint]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have hTLeK : t ≤ k := Nat.le_of_not_lt hkLt5
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk hTLeK hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        hCells6 hI')
      (fun I' hI' hISub => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ hSmall36
        (fun l => (hxv l).1) hu hg hI' hISub) hI hA

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace PerturbedEquationReduction

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem eval_add_sub_eval_mem_ideal {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B)
    (a h : ι → B) (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

private theorem eval_perturbed_eq_add_translated {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (i : ν) :
    evalWittPolynomial p K (perturbedWittFamily p m x g) (ρ i) = WittVector.map C (evalWittPolynomial p K x (ρ i)) +
      eval₂Hom (WittVector.map C) (wittVariables p (fun _ : σ ⊕ ν => m + 1) S)
        (aeval g (translatedWittCoordinates p ρ x (.inr i))) := by
  set φ := eval₂Hom (WittVector.map (C : S →+* CoordPolynomial S fun _ : σ ⊕ ν => m + 1))
    (wittVariables p (fun _ : σ ⊕ ν => m + 1) S) with hφ
  have key : ∀ P : MvPolynomial (σ ⊕ ν) (WittVector p K),
      evalWittPolynomial p K (perturbedWittFamily p m x g) P = φ (aeval g (aeval (fun l => C (x l) + X l)
        (MvPolynomial.map (WittVector.map (algebraMap K S)) P))) := by
    intro P
    have h := congrArg (fun f => f P) (MvPolynomial.ringHom_ext
      (f := evalWittPolynomial p K (perturbedWittFamily p m x g))
      (g := φ.comp ((aeval g).toRingHom.comp ((aeval (fun l => C (x l) + X l)).toRingHom.comp
        (MvPolynomial.map (WittVector.map (algebraMap K S)))))) ?_ ?_)
    · exact h
    · intro a
      simp only [ArithmeticCore.UniformSelection.WittPolynomialInputs.evalWittPolynomial, coe_eval₂Hom, eval₂_C, RingHom.coe_comp,
        Function.comp_apply, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
        algebraMap_eq, hφ]
      refine WittVector.ext fun n => ?_
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    · intro l
      simp only [ArithmeticCore.UniformSelection.WittPolynomialInputs.evalWittPolynomial, coe_eval₂Hom, eval₂_X, RingHom.coe_comp,
        Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        map_add, aeval_C, algebraMap_eq, hφ, perturbedWittFamily]
      rw [eval₂_add, eval₂_C]
  rw [key]
  simp only [translatedWittCoordinates, Sum.elim_inr, map_sub, aeval_C, algebraMap_eq, hφ, coe_eval₂Hom,
    eval₂_C]
  abel

private theorem coeff_X_zero_of_ne_single {ι R : Type} [CommSemiring R] (i : ι) (I : ι →₀ ℕ)
    (h : Finsupp.single i 1 ≠ I) : (X i : MvPolynomial ι R).coeff I = 0 := by
  classical
  rw [MvPolynomial.coeff_X']
  exact if_neg h

private theorem weight_single_one {ι : Type} (ω : ι → ℤ) (s : ι) :
    Finsupp.weight ω (Finsupp.single s (1 : ℕ)) = ω s := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

private def HasHighIndexCoeffs (p m : ℕ) (Γ T : ℕ) {κ S : Type} [CommRing S]
    (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ highIndexIdeal2 p m Γ T κ S

private theorem eval_has_high_index_of_high_degree (hSub : WittFiltrationCriterion) {Γ T : ℕ} {K S κ : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (hΓ : 2 * m + 2 ≤ Γ)
    (D : MvPolynomial κ (WittVector p S)) (hD : ∀ a ∈ D.support, T < a.degree) :
    HasHighIndexCoeffs p m Γ T (eval₂Hom (WittVector.map C) (wittVariables p (fun _ : κ => m + 1) S) D) := by
  classical
  set Φ : ℤ → Submodule K S := fun n => if 0 ≤ n then ⊤ else ⊥ with hΦ
  set ω : (CoordIndex fun _ : κ => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2) with hω
  have hmono : Monotone Φ := by
    intro a b hab
    simp only [hΦ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  have h1 : (1 : S) ∈ Φ 0 := by simp [hΦ]
  have hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    simp only [hΦ]
    split_ifs with ha hb hab <;> simp_all <;> omega
  obtain ⟨hSubFirst, hSubSecond, -⟩ := hSub p m K S κ Φ ω hmono h1 hmul
  let hasNoNegCoeffs : ℤ → WittVector p (CoordPolynomial S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  have hmem : ∀ {n : ℤ} {s : S}, 0 ≤ n → s ∈ Φ n := fun hn => by simp [hΦ, hn]
  have hMono : ∀ γ γ' a, γ' ≤ γ → hasNoNegCoeffs γ a → hasNoNegCoeffs γ' a := by
    intro γ γ' a h ha j hj I
    refine hmono ?_ (ha j hj I)
    have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left (show γ' - 2 * (j : ℤ) ≤ γ - 2 * j by linarith) hp
    linarith
  have hC : ∀ c : WittVector p S, hasNoNegCoeffs 0 (WittVector.map C c) := by
    intro c j hj I
    rw [WittVector.map_coeff, coeff_C]
    split_ifs with h
    · subst h
      apply hmem
      have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      have hj0 : (0 : ℤ) ≤ j := by positivity
      rw [map_zero]
      nlinarith
    · exact Submodule.zero_mem _
  have hU : ∀ l, hasNoNegCoeffs Γ (wittVariables p (fun _ : κ => m + 1) S l) := by
    intro l j hj I
    simp only [wittVariables, WittVector.coeff_mk]
    split_ifs with hjm
    · by_cases h : Finsupp.single (⟨(l, j), hjm⟩ : CoordIndex fun _ : κ => m + 1) 1 = I
      · subst h
        apply hmem
        exact sub_nonneg.mpr (weight_single_one ω _).ge
      · have h0 : (X (⟨(l, j), hjm⟩ : CoordIndex fun _ : κ => m + 1) : CoordPolynomial S fun _ : κ => m + 1).coeff
            I = 0 := by
          exact coeff_X_zero_of_ne_single _ _ h
        erw [h0]
        exact Submodule.zero_mem _
    · simp
  have hPow : ∀ γ a (n : ℕ), hasNoNegCoeffs γ a → hasNoNegCoeffs ((n : ℤ) * γ) (a ^ n) := by
    intro γ a n ha
    induction n with
    | zero => simpa using hC 1
    | succ n ih =>
      rw [pow_succ]
      have e : ((n + 1 : ℕ) : ℤ) * γ = (n : ℤ) * γ + γ := by push_cast; ring
      rw [e]
      exact hSubSecond _ _ _ _ ih ha
  have hMonomial : ∀ (a : κ →₀ ℕ) (s : WittVector p S), hasNoNegCoeffs ((a.degree : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (wittVariables p (fun _ : κ => m + 1) S) (monomial a s)) := by
    intro a s
    rw [coe_eval₂Hom, eval₂_monomial]
    have hFinsetSum : ∀ t : Finset κ, hasNoNegCoeffs (((∑ l ∈ t, a l : ℕ) : ℤ) * Γ)
        (∏ l ∈ t, wittVariables p (fun _ : κ => m + 1) S l ^ a l) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hC 1
      | insert l t hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl]
        have e : (((a l + ∑ i ∈ t, a i : ℕ) : ℤ) * Γ) =
            (a l : ℤ) * Γ + ((∑ i ∈ t, a i : ℕ) : ℤ) * Γ := by push_cast; ring
        rw [e]
        exact hSubSecond _ _ _ _ (hPow _ _ (a l) (hU l)) ih
    have := hSubSecond _ _ _ _ (hC s) (hFinsetSum a.support)
    rw [zero_add] at this
    exact this
  have hEval : hasNoNegCoeffs (((T + 1 : ℕ) : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (wittVariables p (fun _ : κ => m + 1) S) D) := by
    rw [D.as_sum, map_sum]
    refine Finset.sum_induction _ (hasNoNegCoeffs (((T + 1 : ℕ) : ℤ) * Γ))
        (fun a b ha hb => (hSubFirst _ _ _ ha hb).1)
      ?_ ?_
    · intro j hj I
      simp
    · intro a ha
      refine hMono _ _ _ ?_ (hMonomial a _)
      have := hD a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  intro j hj I hI
  have hImported := hEval j hj I
  have hCoeffNe2 := mem_support_iff.mp hI
  have hnn : 0 ≤ Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j) := by
    by_contra hneg
    have hbot : Φ (Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j)) = ⊥ := by
      simp only [hΦ, hneg, ite_false]
    rw [hbot, Submodule.mem_bot] at hImported
    exact hCoeffNe2 hImported
  have hidx : ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight ω I := by
    simp only [index, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, hω]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hVLt : v.1.2 < m + 1 := v.2
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hGammaGe : (2 * m + 2 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
  have hTNonneg : (0 : ℤ) ≤ T := by positivity
  have hX : (T : ℤ) + 1 ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j := by push_cast; nlinarith
  have hpX := mul_le_mul_of_nonneg_right hpj
      (show (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j by linarith)
  have : (T : ℤ) < index p m Γ I := by rw [hidx]; linarith
  exact_mod_cast this

private theorem add_coeff_sub_mem_high_index_ideal {Γ T : ℕ} {κ S : Type} [CommRing S]
    (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) (hb : HasHighIndexCoeffs p m Γ T b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j ∈ highIndexIdeal2 p m Γ T κ S := by
  set b' : WittVector p (CoordPolynomial S fun _ : κ => m + 1) :=
    WittVector.mk p fun i => if i ≤ m then b.coeff i else 0 with hb'
  have hCoeffEq : (a + b).coeff j = (a + b').coeff j := by
    have h1 : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) b' := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hb', WittVector.coeff_mk]
      simp [show (i : ℕ) ≤ m by omega]
    have h2 : WittVector.truncate (j + 1) (a + b) = WittVector.truncate (j + 1) (a + b') := by
      rw [map_add, map_add, h1]
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h2
    simpa only [WittVector.coeff_truncate] using this
  have h0 : a.coeff j = (a + 0).coeff j := by rw [add_zero]
  rw [hCoeffEq, h0, WittVector.add_coeff, WittVector.add_coeff]
  have hf : Function.uncurry ![a.coeff, b'.coeff] =
      Function.uncurry ![a.coeff, (0 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)).coeff] +
        fun q : Fin 2 × ℕ => if q.1 = 1 then b'.coeff q.2 else 0 := by
    funext ⟨k, i⟩
    fin_cases k <;> simp
  simp only [WittVector.peval, aeval_def]
  rw [hf]
  refine eval_add_sub_eval_mem_ideal _ _ _ _ (fun q => ?_) _
  split_ifs
  · simp only [hb', WittVector.coeff_mk]
    split_ifs with h
    · exact hb _ h
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
private theorem ev_sub_ev_mem_of_coeff_sub_mem {Γ T : ℕ} {K S κ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (a b : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1))
    (h : ∀ i, ∀ j ≤ m, (a i).coeff j - (b i).coeff j ∈ highIndexIdeal2 p m Γ T κ S)
    (M : WittCoordinatePolynomial K (m + 1) ν) :
    ev K _ a M - ev K _ b M ∈ highIndexIdeal2 p m Γ T κ S := by
  have hab : (fun v : CoordIndex fun _ : ν => m + 1 => (a v.1.1).coeff v.1.2) =
      (fun v => (b v.1.1).coeff v.1.2) + fun v =>
          (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2 := by
    funext v; simp
  have key := eval_add_sub_eval_mem_ideal (algebraMap K (CoordPolynomial S fun _ : κ => m + 1))
    (fun v : CoordIndex fun _ : ν => m + 1 => (b v.1.1).coeff v.1.2)
    (fun v => (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2) (highIndexIdeal2 p m Γ T κ S)
    (fun v => h _ _ (Nat.lt_succ_iff.mp v.2)) M
  rw [← hab] at key
  simpa only [ev, aeval_def] using key

end PerturbedEquationReduction

open PerturbedEquationReduction in
theorem perturbed_equation_reduction : PerturbedEquationReduction := by
  intro hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w M hΓ hg
  refine ev_sub_ev_mem_of_coeff_sub_mem _ _ (fun i j hj => ?_) M
  obtain ⟨-, -, hgi, -⟩ := hg (Sum.inr i)
  have hD := eval_has_high_index_of_high_degree (p := p) (K := K) (m := m) (Γ := Γ) (T := T) (κ := σ ⊕ ν) (S := S)
    hSub hΓ _ hgi
  have he : evalWittPolynomial p K (perturbedWittFamily p m x g) (ρ i) =
      (WittVector.map C (evalWittPolynomial p K x (ρ i)) + wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) +
        eval₂Hom (WittVector.map C) (wittVariables p (fun _ : σ ⊕ ν => m + 1) S)
          (aeval g (translatedWittCoordinates p ρ x (.inr i)) - X (.inr i)) := by
    rw [eval_perturbed_eq_add_translated, map_sub]
    simp only [coe_eval₂Hom, eval₂_X]
    ring
  rw [he]
  exact add_coeff_sub_mem_high_index_ideal _ _ hD hj

end ArithmeticCore.FixedDegree2

end
