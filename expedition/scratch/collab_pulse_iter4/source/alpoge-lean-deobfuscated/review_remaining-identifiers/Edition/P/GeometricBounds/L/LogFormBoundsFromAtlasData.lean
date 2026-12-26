/- Reading edition
Combines atlas generators, integral elements, valuation inequalities and a choice of
exponents controlling the ε loss to establish the logarithmic forms reduction.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Set ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem nonempty_imported_model_of_finite_extension {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (ImportedModel k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem mem_valuation_subring_of_is_integral10 (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def admissibleScaleGenerators {d n : ℕ} {y : Fin d → K} (A : MonomialChartModel k y n) (t : K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Unit → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.volume3 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.volume3 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => t

private theorem admissible_scale_and_mem_of_generators_mem {d n : ℕ} {y : Fin d → K} (A : MonomialChartModel k y n) (t : K) (R : Subalgebra k K)
    (h : ∀ i, admissibleScaleGenerators A t i ∈ R) : A.AdmissibleScale R ∧ t ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    h (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))⟩

private theorem pow_bound_of_evaluation_and_dominance {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {Y Y' V W L f s c : Γ} {e e' q : ℕ}
    (hY : 1 ≤ Y) (hq : e' ≤ q) (hScaledEq2 : Y ^ (e * q) * f ≤ L ^ (e * q) * W ^ e) (hdom : s * W ≤ Y' ^ e')
    (hY' : Y' ≤ Y) (hV : V ≤ Y) : V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ (c * L) ^ (e * q) := by
  have hYPowNeZero : Y ^ (e * e') ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hY))
  have hsplit : Y ^ (e * q) = Y ^ (e * (q - e')) * Y ^ (e * e') := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hq]
  have h1 : Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') ≤ L ^ (e * q) * Y ^ (e * e') := by
    calc Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') = Y ^ (e * q) * f * s ^ e := by
          rw [hsplit]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ L ^ (e * q) * W ^ e * s ^ e := mul_le_mul_left hScaledEq2 _
      _ = L ^ (e * q) * (s * W) ^ e := by rw [mul_pow, mul_assoc, mul_comm (W ^ e)]
      _ ≤ L ^ (e * q) * (Y ^ e') ^ e := mul_le_mul_right (pow_le_pow_left' (hdom.trans (pow_le_pow_left' hY' _)) _) _
      _ = L ^ (e * q) * Y ^ (e * e') := by rw [← pow_mul, mul_comm e' e]
  have h2 : Y ^ (e * (q - e')) * (f * s ^ e) ≤ L ^ (e * q) := by
    simpa only [mul_inv_cancel_right₀ hYPowNeZero] using mul_le_mul_left h1 (Y ^ (e * e'))⁻¹
  calc V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ Y ^ (e * (q - e')) * (f * s ^ e) * c ^ (e * q) := by
        rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hV _) _) _
    _ ≤ L ^ (e * q) * c ^ (e * q) := mul_le_mul_left h2 _
    _ = (c * L) ^ (e * q) := by rw [mul_pow, mul_comm]

private theorem one_sub_eps_mul_exponent_le (ε : ℝ) (hε : 0 < ε) (e e' : ℕ) :
    (1 - ε) * ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1) : ℕ) : ℝ) ≤ ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e')) : ℕ) := by
  have hle : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
  have hceil : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ⌈ε⁻¹⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
  push_cast [Nat.cast_sub hle]
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have heNonneg : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
  nlinarith [mul_nonneg he heNonneg, mul_nonneg (mul_nonneg he heNonneg) (sub_nonneg.2 hceil), mul_nonneg he hε.le]

theorem log_forms_reduction : LogFormsReduction := by
  intro hDerivationAux hAtlas hBase hGrowth hGroundFamily hRealization hAuxData hConstruction hFormAux hFormHeight hClassFormBounds hPos k K _ _ _ _ n d D y hinj hy0 hy1 hfin ε hε
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((hDerivationAux k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, 1, 1, one_pos, by push_cast; linarith, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0,
      fun a => ?_⟩⟩
    have hy : y a ∈ O := mem_valuation_subring_of_is_integral10 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [placeVolumeSum, Matrix.det_isEmpty] using O.valuation_le_one ⟨y a, hy⟩
  | succ n =>
    have hTrdeg : HasTrdeg2 k K (n + 1) := ⟨_, hb⟩
    have hModelNonempty : Nonempty (ImportedModel k K) := nonempty_imported_model_of_finite_extension y
    obtain ⟨A⟩ := hAtlas k K (n + 1) d y hModelNonempty hTrdeg hinj hy0 hy1
    obtain ⟨indexMap, hScaleEq⟩ := ((hDerivationAux k K (n + 1)).2 A.D).1 (d + 2) y halg
    have hDetNeZero : base_scale_input A.D (y ∘ indexMap) ≠ 0 := (((hDerivationAux k K (n + 1)).2 A.D).2.1 hTrdeg _).1 hScaleEq
    obtain ⟨c, hc⟩ := hBase k K (n + 1) (d + 2) y A hinj
    obtain ⟨R, U, hU, hu⟩ := hRealization k K _ (n + 1) A.affineCoordinates3 A.D (admissibleScaleGenerators A (base_scale_input A.D (y ∘ indexMap))⁻¹) hModelNonempty A.basis A.dual
    obtain ⟨hAdmissible, ht⟩ := admissible_scale_and_mem_of_generators_mem A _ R hu
    have hBaseRelation := hFormAux k K (n + 1) d c y A R U hinj hy0 hy1 hc hAdmissible hU
    obtain ⟨N, hNSpec, T, hcov, hdisc⟩ := hConstruction k K (n + 1) d c y A R U hinj hy0 hy1 hc hAdmissible hU
    have hClassBound := hClassFormBounds (n + 1) d N c (ComplexPoint R) U (ComplexPoint.evalFamily y) (A.lossWeight U c) T _ _ hU.regular8 hBaseRelation.1
      (hBaseRelation.2 N hNSpec T hcov hdisc)
    have hindep := (hAuxData k K (n + 1) R U A.affineCoordinates3 (y ∘ indexMap) A.D hU (fun i => (hAdmissible.2.1 _).1) hDetNeZero ht).1
    obtain ⟨s, e', hs, hdom⟩ := hGrowth k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    have hDenomPos : 0 < e' * (⌈ε⁻¹⌉₊ + 1) + 1 := Nat.succ_pos _
    have hLeDenom : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
    have hPosResult := hPos n d (ComplexPoint R) U (ComplexPoint.evalFamily y) (A.lossWeight U c) indexMap hU.regular8 hU.clopen.isOpen hBaseRelation.1 hindep
      hClassBound ((e' * (⌈ε⁻¹⌉₊ + 1) + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨e, f, he, hf, hScaledEq2⟩ := hFormHeight k K (n + 1) d c y A R U hinj hy0 hy1 hc hAdmissible hU _ hDenomPos hPosResult
    obtain ⟨cc, hcc, hlv⟩ := ((hDerivationAux k K (n + 1)).2 A.D).2.2 D
    refine ⟨e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1), e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e'),
      f * s ^ e * cc ^ (e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1)), Nat.mul_pos he hDenomPos, one_sub_eps_mul_exponent_le ε hε e e',
      mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs)) (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨chartIndex, hChartCover⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := hGroundFamily k K (n + 1) d y (A.ring chartIndex : Set K) (A.z chartIndex) (A.a chartIndex) A.D O hy0 (A.chart2 chartIndex).2
      (fun x hx => hChartCover x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    obtain ⟨maxIndex, -, hamax⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (y a)) Finset.univ_nonempty
    obtain ⟨i, hi⟩ := hScaledEq2 O chartIndex hChartCover maxIndex
    obtain ⟨a', ha'⟩ := hdom i O hO
    have hY : 1 ≤ O.valuation (y maxIndex) := by simpa [hy1] using hamax 1 (Finset.mem_univ _)
    rw [hlv u, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, map_mul]
    simp only [map_mul, map_pow] at hi ha'
    exact pow_bound_of_evaluation_and_dominance hY hLeDenom (by rw [hu2]; exact hi) ha' (hamax a' (Finset.mem_univ _)) (hamax a (Finset.mem_univ _))

end ArithmeticCore.MilnorWood2.ArithmeticModel
