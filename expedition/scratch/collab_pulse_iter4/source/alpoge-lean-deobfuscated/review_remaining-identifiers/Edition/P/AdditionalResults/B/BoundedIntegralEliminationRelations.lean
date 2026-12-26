/- Reading edition
Combines rational elimination and bounded integer linear dependence to construct integral
polynomial combinations with controlled support, degree and coefficient norm.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.B.BoundedIntegralRelationsViaGramMatrices

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.IntegralElimination2

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

abbrev polyQbar : Type := MvPolynomial (Fin 10) ℚ

abbrev mapRat : TenVarPoly →+* polyQbar := map (Int.castRingHom ℚ)

theorem int_cast_rat_injective : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem injective_restrict : Function.Injective mapRat := map_injective _ int_cast_rat_injective

theorem total_degree_map_rat (p : TenVarPoly) : (mapRat p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ int_cast_rat_injective]

theorem vars_map_rat (p : TenVarPoly) : (mapRat p).vars = p.vars := vars_map_of_injective _ int_cast_rat_injective

theorem is_lead_output_map_rat {w : Fin 10} {N : TenVarPoly} (h : IsLeadingNonconstant w N) : IsLeadingNonconstant w (mapRat N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_rat]; exact h.1.1
  · rw [total_degree_map_rat, coeff_map]; exact fun h' => h.1.2 (int_cast_rat_injective (by simpa using h'))
  · rw [total_degree_map_rat]; exact h.2

theorem total_degree_le_mul_of_left_ne_zero (p q : polyQbar) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem isUnit_of_dvd2 (w : Fin 10) (N R d : polyQbar) (hN : IsLeadingNonconstant w N) (hR : R ≠ 0)
    (hSupportZero5 : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have hNNeZero : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact hNNeZero he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hNNeZero he
  have hFNeZero : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have hDegreeOfRZero : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (hSupportZero5 m hm).le)
  have hDegreeOfDZero : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd hFNeZero] at hDegreeOfRZero; omega
  have hTotalDegreeLeDegreeOf : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have hTotalDegreeMul := totalDegree_mul_of_isDomain hd he0
  rw [← he] at hTotalDegreeMul
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, hDegreeOfDZero, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have hPowDvdPow : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hPowDvdPow
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hPowDvdPow; exact hd hPowDvdPow
  rw [hPowDvdPow]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem rel_prime_of_eliminating_combination (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (hPos13 exists_injective_family_of_distinct_fibers : TenVarPoly) (hN : IsLeadingNonconstant w hPos13)
    (hc : HasEliminatingCombination z hPos13 exists_injective_family_of_distinct_fibers) : IsRelPrime (mapRat hPos13) (mapRat exists_injective_family_of_distinct_fibers) := by
  obtain ⟨A, B, -, -, hNonzero, hBProperty⟩ := hc
  intro d h1 h2
  refine isUnit_of_dvd2 w (mapRat hPos13) (mapRat (A * hPos13 + B * exists_injective_family_of_distinct_fibers)) d (is_lead_output_map_rat hN) ?_ ?_ h1 ?_
  · exact fun h => hNonzero (injective_restrict (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ int_cast_rat_injective] at hm
    by_contra hmw
    have hw : w ∈ (A * hPos13 + B * exists_injective_family_of_distinct_fibers).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := hBProperty hw
    simp [lowerIndexFinset] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def energy (w : Fin 10) : polyQbar →ₐ[ℚ] polyQbar := bind₁ (fun i => if i ≤ w then (X i : polyQbar) else 0)

theorem truncate_vars_eq_of_supported (w : Fin 10) (p : polyQbar) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : energy w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (energy w).toRingHom) (f₂ := RingHom.id polyQbar)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [energy]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [energy, this]

theorem truncate_vars_mem_supported (w : Fin 10) (p : polyQbar) : energy w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : polyQbar) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with hIdxNe3
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact hIdxNe3
  · simp at hj

theorem lower_indices_subset_le_indices (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem exists_bounded_rational_elimination (hInput8 : RationalAuxiliaryPolynomialExists) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (hPos13 exists_injective_family_of_distinct_fibers : TenVarPoly) (hN : IsLeadingNonconstant w hPos13)
    (hDegLe24 : hPos13.totalDegree ≤ δ ^ 14) (hbs : mapRat exists_injective_family_of_distinct_fibers ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (hBounded3 : exists_injective_family_of_distinct_fibers.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (mapRat hPos13) (mapRat exists_injective_family_of_distinct_fibers)) :
    ∃ α β P : polyQbar, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * mapRat hPos13 + β * mapRat exists_injective_family_of_distinct_fibers := by
  classical
  obtain ⟨hNMain, hNAux⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, hPos13.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ hNAux
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hOneLeA : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hValLeNine : w.val ≤ 9 := by have := w.isLt; omega
  have hNSupported : mapRat hPos13 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_map_rat]; intro i hi
    have := hNMain.1 (Finset.mem_coe.mp hi); simpa [indicesLe] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have hEInjective : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → polyQbar := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have hMDegreeBound : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → polyQbar := fun ι => M ι.2 * mapRat exists_injective_family_of_distinct_fibers ^ (ι.1 : ℕ)
  have hPsiDegreeBound : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := hMDegreeBound ι.2
    have h2 : (mapRat exists_injective_family_of_distinct_fibers ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [total_degree_map_rat]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) hBounded3).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial polyQbar := fun j => Polynomial.C (if j = w then mapRat hPos13 else X j)
  have hRelConstCoeff : ∀ j : Fin 10, w.val ≤ j.val → IsLeadingNonconstant j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with hIdxNe3
    · subst hIdxNe3; exact is_lead_output_map_rat ⟨hNMain, hNAux⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [indicesLe]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have hRelPosCoeffDegree : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ upperIndices (n := 10) w.val := by simp [upperIndices]
  have hConstDegreeProdEq : ∏ j ∈ upperIndices (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, total_degree_map_rat, hD]
    · intro j _ hIdxNe3; simp [Rel, hIdxNe3, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have hDegreeProdBound : 1 * (∏ j ∈ upperIndices (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [hConstDegreeProdEq, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hValLeNine)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, hVBound9, A, -, hA⟩ := hInput8 10 w.val 1 0 (11 * a) Rel I Ψ hRelConstCoeff hRelPosCoeffDegree hPsiDegreeBound hDegreeProdBound
  have hAAtZero := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at hAAtZero
  have hSumSupported : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (lower_indices_subset_le_indices w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = energy w ((A w).coeff 0) * mapRat hPos13 := by
    have h1 := congrArg (energy w) (sub_eq_zero.mp hAAtZero)
    rw [truncate_vars_eq_of_supported w _ hSumSupported, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [truncate_vars_eq_of_supported w _ hNSupported]
    · intro j hj hIdxNe3
      have hj' : ¬ j ≤ w := by
        intro hle; apply hIdxNe3; simp [upperIndices] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [hIdxNe3, energy, hj']
    · intro h; exact absurd hwu h
  let ArithmeticCompatibleForms : Polynomial polyQbar := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have hEvalSum : ArithmeticCompatibleForms.eval (mapRat exists_injective_family_of_distinct_fibers) = ∑ ι, v ι • Ψ ι := by
    simp only [ArithmeticCompatibleForms, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have hCoeffSum2 : ∀ j, ArithmeticCompatibleForms.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [ArithmeticCompatibleForms, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hCoeffSupported : ∀ j, ArithmeticCompatibleForms.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [hCoeffSum2]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have hCoeffDegree2 : ∀ j, (ArithmeticCompatibleForms.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [hCoeffSum2]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (hMDegreeBound _)
    · simp
  have hFormNeZero3 : ArithmeticCompatibleForms ≠ 0 := by
    obtain ⟨diffIndex, hValuesNe⟩ := Function.ne_iff.mp hVBound9
    intro hP
    have h1 : (ArithmeticCompatibleForms.coeff (diffIndex.1 : ℕ)).coeff (e diffIndex.2) = v diffIndex := by
      rw [hCoeffSum2, coeff_sum, Finset.sum_eq_single diffIndex]
      · simp [M, coeff_monomial]
      · intro ι _ hNonzero
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro hSndEq; exact hNonzero (Prod.ext (Fin.ext h) (hEInjective hSndEq))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact hValuesNe h1.symm
  obtain ⟨Q, hQ, hNotDvdQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ArithmeticCompatibleForms hFormNeZero3 0
  simp only [map_zero, sub_zero] at hQ hNotDvdQ
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 ArithmeticCompatibleForms = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have hQCoeffShift : ∀ j, Q.coeff j = ArithmeticCompatibleForms.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => hNotDvdQ (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [hQCoeffShift]; exact hCoeffSupported _
  have hCoeffDegLe : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [hQCoeffShift]; exact hCoeffDegree2 _
  have hYE : Q.eval (mapRat exists_injective_family_of_distinct_fibers) = Q.divX.eval (mapRat exists_injective_family_of_distinct_fibers) * mapRat exists_injective_family_of_distinct_fibers + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (mapRat exists_injective_family_of_distinct_fibers)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have hSumFactorization : (∑ ι, v ι • Ψ ι) = mapRat exists_injective_family_of_distinct_fibers ^ r * Q.eval (mapRat exists_injective_family_of_distinct_fibers) := by
    rw [← hEvalSum, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hFirstPolyNeZero : mapRat hPos13 ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [total_degree_map_rat, totalDegree_zero] at this; omega
  have hSecondPolyNeZero : mapRat exists_injective_family_of_distinct_fibers ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain hFirstPolyNeZero hu0
    rw [hu', totalDegree_one, total_degree_map_rat] at this
    omega
  have hdvd : mapRat hPos13 ∣ mapRat exists_injective_family_of_distinct_fibers ^ r * Q.eval (mapRat exists_injective_family_of_distinct_fibers) := ⟨energy w ((A w).coeff 0), by rw [← hSumFactorization, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [hQCoeffShift]; exact supported_mono (lower_indices_subset_le_indices w) (hCoeffSupported _)
  have hQEvalSupported : Q.eval (mapRat exists_injective_family_of_distinct_fibers) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have hDivXEvalSupported : Q.divX.eval (mapRat exists_injective_family_of_distinct_fibers) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have hAlphaSupported : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : mapRat hPos13 * energy w α0 = mapRat hPos13 * α0 := by
      have := congrArg (energy w) hα0
      rw [map_mul, truncate_vars_eq_of_supported w _ hNSupported, truncate_vars_eq_of_supported w _ hQEvalSupported] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ hFirstPolyNeZero h1]; exact truncate_vars_mem_supported w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (hPsiDegreeBound ι))
  have hQEvalDegreeBound : (Q.eval (mapRat exists_injective_family_of_distinct_fibers)).totalDegree ≤ 11 * a := by
    have := total_degree_le_mul_of_left_ne_zero (mapRat exists_injective_family_of_distinct_fibers ^ r) (Q.eval (mapRat exists_injective_family_of_distinct_fibers)) (pow_ne_zero _ hSecondPolyNeZero); rw [← hSumFactorization] at this; omega
  have hAlphaDegree : α0.totalDegree ≤ 11 * a := by
    have := total_degree_le_mul_of_left_ne_zero (mapRat hPos13) α0 hFirstPolyNeZero; rw [← hα0] at this; omega
  have hDivXEvalDegreeBound : (Q.divX.eval (mapRat exists_injective_family_of_distinct_fibers)).totalDegree ≤ 11 * a := by
    have h1 := total_degree_le_mul_of_left_ne_zero (mapRat exists_injective_family_of_distinct_fibers) (Q.divX.eval (mapRat exists_injective_family_of_distinct_fibers)) hSecondPolyNeZero
    have h2 : mapRat exists_injective_family_of_distinct_fibers * Q.divX.eval (mapRat exists_injective_family_of_distinct_fibers) = Q.eval (mapRat exists_injective_family_of_distinct_fibers) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le hQEvalDegreeBound (by omega)))
  have hElevenALeDeltaPow : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have hDLeDeltaPow : D ≤ δ ^ 14 := hD ▸ hDegLe24
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ hDLeDeltaPow)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (mapRat exists_injective_family_of_distinct_fibers), Q.coeff 0, hP0, hPs, hAlphaSupported, neg_mem hDivXEvalSupported, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def coeffFinsupp (f : TenVarPoly) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem coeff_def (f : TenVarPoly) (m : Fin 10 →₀ ℕ) : coeffFinsupp f m = f.coeff m := rfl

theorem coeff_finsupp_norm_eq (f : TenVarPoly) : finsuppCoeffNorm (coeffFinsupp f) = mvPolynomialCoeffNorm f := by
  classical
  unfold finsuppCoeffNorm mvPolynomialCoeffNorm
  have : (coeffFinsupp f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, coeff_def, mem_support_iff]
  rw [this]; rfl

theorem exists_bounded_int_relation {T : Type} [Fintype T] (Φ : T → TenVarPoly) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, mvPolynomialCoeffNorm (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • mapRat (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, hVBound9, hvb, hRelation13⟩ := CyclicIsogenyBounds.G.exists_bounded_integer_relation (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => coeffFinsupp (Φ (e i))) (e.symm t₀) (fun i => by rw [coeff_finsupp_norm_eq]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : polyQbar => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [coeff_def] using this⟩
  refine ⟨fun t => v (e.symm t), hVBound9, fun t => hvb _, ?_⟩
  ext x
  have := hRelation13 x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [coeff_def] using this

theorem support_sum_monomials_subset (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : TenVarPoly).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem coeff_norm_sum_monomials_le2 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    mvPolynomialCoeffNorm (∑ m : s, monomial m.1 (g m) : TenVarPoly) ≤ s.card * B := by
  refine (Bounds20.coeff_norm_sum_le7 _ _).trans ?_
  simp only [Bounds20.coeff_norm_monomial4]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem coeff_sum_monomials_of_mem (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : TenVarPoly).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem totalDegree_le_of_support_subset3 (p : TenVarPoly) (q : polyQbar) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem vars_subset_of_support_subset (p : TenVarPoly) (q : polyQbar) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, hDWitness⟩ := hi
  exact ⟨d, h hd, hDWitness⟩

theorem card_support_le7 (p : polyQbar) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
  classical
  have := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin 10 => Finset.range (Dg + 1))
    (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ)) ?_ ?_
  · simpa [Fintype.card_piFinset] using this
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (monomial_le_degreeOf i (Finset.mem_coe.mp hm)).trans (degreeOf_le_totalDegree p i)
    show m i < Dg + 1
    omega
  · intro m _ m' _ h; exact DFunLike.coe_injective h

theorem sum_coeff_monomial_eq2 (p : polyQbar) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem exists_bounded_integral_combination (α β P : polyQbar) (hPos13 exists_injective_family_of_distinct_fibers : TenVarPoly) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * mapRat hPos13 + β * mapRat exists_injective_family_of_distinct_fibers) (hN : mvPolynomialCoeffNorm hPos13 ≤ 2 ^ h) (hb : mvPolynomialCoeffNorm exists_injective_family_of_distinct_fibers ≤ 2 ^ h) :
    ∃ αi βi Pi : TenVarPoly, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * hPos13 + βi * exists_injective_family_of_distinct_fibers ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        mvPolynomialCoeffNorm αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ mvPolynomialCoeffNorm βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        mvPolynomialCoeffNorm Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨exponent, hμ0⟩ := ne_zero_iff.mp hP0
  have hMuMemSupport : exponent ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → TenVarPoly := Sum.elim (fun m => monomial m.1 1 * hPos13)
    (Sum.elim (fun m => monomial m.1 1 * exists_injective_family_of_distinct_fibers) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, mvPolynomialCoeffNorm (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (Bounds20.coeff_norm_mul_le4 _ _).trans (by rw [Bounds20.coeff_norm_monomial4]; simpa using hN)
    · exact (Bounds20.coeff_norm_mul_le4 _ _).trans (by rw [Bounds20.coeff_norm_monomial4]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, Bounds20.coeff_norm_monomial4]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : polyQbar) (f : TenVarPoly), ∑ m : p.support, p.coeff m.1 • mapRat (monomial m.1 1 * f) = p * mapRat f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, sum_coeff_monomial_eq2]
  have hMonomialSumNegP : ∑ m : P.support, P.coeff m.1 • mapRat (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [sum_coeff_monomial_eq2]
  have hLinearCombinationZero : ∑ t, c t • mapRat (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, hMonomialSumNegP, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨exponent, hMuMemSupport⟩)
  obtain ⟨d, hPowDvdPow, hdb, hVanishing5⟩ := exists_bounded_int_relation Φ c t₀ h hΦ hμ0 hLinearCombinationZero
  let αi : TenVarPoly := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : TenVarPoly := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : TenVarPoly := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : TenVarPoly),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have hMonomialSumNegPi : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : TenVarPoly) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have hLinComb2 : Pi = αi * hPos13 + βi * exists_injective_family_of_distinct_fibers := by
    have := hVanishing5
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, hMonomialSumNegPi] at this
    linear_combination -this
  have hProdNonneg12 : Pi ≠ 0 := by
    intro h0
    have := coeff_sum_monomials_of_mem P.support (fun m => d (Sum.inr (Sum.inr m))) exponent hMuMemSupport
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : TenVarPoly) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact hPowDvdPow this.symm
  refine ⟨αi, βi, Pi, hProdNonneg12, support_sum_monomials_subset _ _, support_sum_monomials_subset _ _, support_sum_monomials_subset _ _, hLinComb2, ?_⟩
  intro n hn
  have hCardTEq : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have hAbsDBound : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [hCardTEq]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (coeff_norm_sum_monomials_le2 _ _ _ fun m => hAbsDBound _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (coeff_norm_sum_monomials_le2 _ _ _ fun m => hAbsDBound _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (coeff_norm_sum_monomials_le2 _ _ _ fun m => hAbsDBound _).trans (Nat.mul_le_mul_right _ (by omega))

theorem mul_two_pow_le_two_pow (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
    n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ (δ ^ 1530) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hN : n ≤ δ ^ 612 := by
    have h1 : δ ^ 61 + 1 ≤ 2 * δ ^ 61 := by have := Nat.one_le_pow 61 δ hδ1; omega
    have h2 : 3 * 2 ^ 10 ≤ δ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 2)
    calc n ≤ 3 * (2 * δ ^ 61) ^ 10 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 3 * 2 ^ 10 * δ ^ 610 := by ring
      _ ≤ δ ^ 2 * δ ^ 610 := Nat.mul_le_mul_right _ h2
      _ = δ ^ 612 := by ring
  have h3 : 2 * δ ^ 892 + n + 1 ≤ δ ^ 893 := by
    have a1 : δ ^ 612 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 := Nat.one_le_pow 892 δ hδ1
    have a3 : δ ^ 892 * 4 ≤ δ ^ 893 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 1530 :=
    calc n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 612 * δ ^ 893 := Nat.mul_le_mul hN h3
      _ = δ ^ 1505 := by ring
      _ ≤ δ ^ 1530 := Nat.pow_le_pow_right hδ1 (by norm_num)
  calc n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ n * 2 ^ (n * (2 * δ ^ 892 + n)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    _ = 2 ^ (n * (2 * δ ^ 892 + n + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (δ ^ 1530) := Nat.pow_le_pow_right (by norm_num) h4

theorem input_bound_le_two_pow_delta892 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    x ≤ 2 ^ (δ ^ 892) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have h1 : δ ^ 14 + 2 ≤ 2 ^ (δ ^ 15) := by
    have a : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have := Nat.one_le_pow 14 δ hδ1
      have b : δ ^ 14 * 1024 ≤ δ ^ 15 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ
      omega
    exact a.trans (Nat.lt_two_pow_self (n := δ ^ 15)).le
  have h2 : (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ (δ ^ 29) := by
    calc (δ ^ 14 + 2) ^ (δ ^ 14) ≤ (2 ^ (δ ^ 15)) ^ (δ ^ 14) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (δ ^ 29) := by rw [← pow_mul, ← pow_add]
  have h3 : δ ^ 312 + δ ^ 29 ≤ δ ^ 892 := by
    have a1 : δ ^ 29 ≤ δ ^ 312 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 : δ ^ 313 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a3 : δ ^ 312 * 2 ≤ δ ^ 313 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc x ≤ 2 ^ (δ ^ 312) * 2 ^ (δ ^ 29) := hx.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (δ ^ 312 + δ ^ 29) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (δ ^ 892) := Nat.pow_le_pow_right (by norm_num) h3

end

end CyclicIsogenyBounds.X.IntegralElimination2

namespace CyclicIsogenyBounds.X

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E CyclicIsogenyBounds.X.IntegralElimination2

theorem homogeneous_ratio_representations (hInput8 : RationalAuxiliaryPolynomialExists) : EliminationStatement2 := by
  intro z δ w hz hδ hPos13 exists_injective_family_of_distinct_fibers hN hDegLe24 hBAux hbv hBounded3 hBoundAux hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : mapRat exists_injective_family_of_distinct_fibers ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_map_rat]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [lowerIndexFinset] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, hAlphaSome, hBetaSome, hAlphaBound, hBetaBound, hCoeffDegLe, hrel⟩ :=
    exists_bounded_rational_elimination hInput8 w δ hδ hPos13 exists_injective_family_of_distinct_fibers hN hDegLe24 hbs hBounded3 (rel_prime_of_eliminating_combination w z hz hPos13 exists_injective_family_of_distinct_fibers hN hc)
  obtain ⟨αi, βi, Pi, hProdNonneg12, hBetaAux15, hPiAux7, hBetaIntAux, hLinComb2, hnorm⟩ :=
    exists_bounded_integral_combination α β P hPos13 exists_injective_family_of_distinct_fibers (δ ^ 892) hP0 hrel (input_bound_le_two_pow_delta892 δ hδ _ hBAux) hBoundAux
  have c1 := card_support_le7 α _ hAlphaBound
  have c2 := card_support_le7 β _ hBetaBound
  have hPDegreeAux := card_support_le7 P _ hCoeffDegLe
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := mul_two_pow_le_two_pow δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have hDeltaPowMono : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have hSupportedOfSubset : ∀ (p : TenVarPoly) (q : polyQbar), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ lowerIndexFinset z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (vars_subset_of_support_subset p q hpq hi))
    have := Fin.le_def.mp this
    simp [lowerIndexFinset]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← hLinComb2]
  refine ⟨hSupportedOfSubset αi α hBetaAux15 hAlphaSome, hSupportedOfSubset βi β hPiAux7 hBetaSome, hProdNonneg12, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (vars_subset_of_support_subset Pi P hBetaIntAux hi))
    have := Fin.lt_def.mp this
    simp [lowerIndexFinset]; omega
  · exact (totalDegree_le_of_support_subset3 αi α hBetaAux15).trans (hAlphaBound.trans hDeltaPowMono)
  · exact (totalDegree_le_of_support_subset3 βi β hPiAux7).trans (hBetaBound.trans hDeltaPowMono)
  · exact (totalDegree_le_of_support_subset3 Pi P hBetaIntAux).trans (hCoeffDegLe.trans hDeltaPowMono)

end CyclicIsogenyBounds.X
