/- Reading edition
Combines complementary local defect formulas with a Lipschitz estimate on valued lattices
to extend the scalar defect formula from generated submodules by density.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart3
import P.Auxiliary.L.LocalMapDefectsAndReduction
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
import P.Auxiliary.S.SubmoduleSystemMembershipBasics
import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness

open scoped ENNReal
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] [DecidableEq ι]

private theorem restrict_scalars_smul_one (b : Basis n R S) (c : S) :
    restrictScalarsMatrix b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [restrictScalarsMatrix, h, Matrix.one_apply]

private theorem expand_scalar_matrix_mul [Fintype ι] (b : Basis n R S) (c c' : S) :
    restrictScalarsMatrix b (c • (1 : Matrix ι ι S)) * restrictScalarsMatrix b (c' • (1 : Matrix ι ι S)) =
      restrictScalarsMatrix b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [restrict_scalars_smul_one, restrict_scalars_smul_one, restrict_scalars_smul_one, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem restrict_scalars_algebra_map_smul_one [Fintype ι] (b : Basis n R S) (r : R) :
    restrictScalarsMatrix b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [restrict_scalars_smul_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 = i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem repr_coe_of_integral_basis (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽) (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem cast_expand_eq_expand_integral_matrix [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : intMatrixCast ℚ (restrictScalarsMatrix ω t) = restrictScalarsMatrix b (toFieldMatrix t) := by
  ext k i
  simp only [intMatrixCast, restrictScalarsMatrix, toFieldMatrix, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, repr_coe_of_integral_basis ω b hb]

end Cast

private theorem map_integral_scalar_matrix {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [toFieldMatrix, h]

private theorem cast_int_scalar_matrix {ι : Type} [DecidableEq ι] (q : ℤ) :
    intMatrixCast ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : ArithmeticModel} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem frobenius_lift_eq_inf_scalar_comap {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.placeImage ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.placeImage ℓ S).comap2 (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.frobeniusLift_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [cast_int_scalar_matrix, SubmoduleModel.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, SubmoduleModel.Sub.comap_one, top_inf_eq,
    AuxiliaryTheory.ArithmeticModel.lift_top2] at h

private theorem local_defect_eq_rel_of_stable {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1) (S : A.M.Sub κ)
    (ht : S.map (intMatrixCast ℚ t) = S) (hs : S.map (intMatrixCast ℚ s) = S) :
    A.localMapDefect ℓ t S = (A.pl ℓ).T.rel (A.placeImage ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have hMapLe : (A.placeImage ℓ S).map t ≤ A.placeImage ℓ S := (A.map_frobenius_lift2 ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.placeImage ℓ S).map s ≤ A.placeImage ℓ S := (A.map_frobenius_lift2 ℓ s S).trans_eq (by rw [hs])
  have hLePow : A.placeImage ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.pure2 ℓ S).1).2.1
  have hMapEq : (A.placeImage ℓ S).map t = A.placeImage ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf hMapLe (SubmoduleModel.Sub.map_mono2 t hLePow)) ?_
    have hc : (A.placeImage ℓ S).comap2 t ≤ (A.placeImage ℓ S).comap2 (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← SubmoduleModel.Sub.comap_comap2]
      exact SubmoduleModel.Sub.comap_mono2 t (SubmoduleModel.Sub.map_le_iff_le_comap2.1 hXs)
    have hInfLe : (A.pl ℓ).T.o.pow κ ⊓ (A.placeImage ℓ S).comap2 t ≤ A.placeImage ℓ S :=
      (inf_le_inf_left _ hc).trans (frobenius_lift_eq_inf_scalar_comap ℓ hq S).ge
    rw [inf_comm, ← SubmoduleModel.Sub.map_inf_comap]
    exact SubmoduleModel.Sub.map_mono2 t hInfLe
  rw [AuxiliaryTheory.ArithmeticModel.localMapDefect, ht]
  refine MeasuredSystem2.rel_eq_of_inf_eq (A.pl ℓ).T.toMeasuredSystem ?_
  rw [inf_eq_right.2 hMapLe, hMapEq]

private theorem local_defect_sum_of_scalar_products {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (htSpec : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (intMatrixCast ℚ t) = S) :
    A.localMapDefect ℓ s S + A.localMapDefect ℓ t S = ENNReal.ofReal (padicValInt ℓ q * FiniteRankModel.size2 S) := by
  have hComapBot : SubmoduleModel.Sub.comap2 (intMatrixCast ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc SubmoduleModel.Sub.comap2 (intMatrixCast ℚ s) ⊥ ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ s) (SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) ⊥) :=
          SubmoduleModel.Sub.comap_mono2 _ bot_le
      _ = SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (t * s)) ⊥ := by
          rw [SubmoduleModel.Sub.comap_comap2]
          congr 1
          ext i j
          simp [intMatrixCast, Matrix.mul_apply]
      _ = ⊥ := by
        rw [htSpec, cast_int_scalar_matrix, SubmoduleModel.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, SubmoduleModel.Sub.comap_one]
  have h := AuxiliaryTheory.ArithmeticModel.extendedLocalDefect_mul_add_rel ℓ s t S
  have hFix : AuxiliaryTheory.ArithmeticModel.mapIntMatrix t S = S := ht
  have hDefectZero : A.localMapDefect ℓ (1 : Matrix κ κ ℤ) S = 0 := AuxiliaryTheory.ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ (Matrix.mul_one 1) S
  have hOneFix : AuxiliaryTheory.ArithmeticModel.mapIntMatrix (1 : Matrix κ κ ℤ) S = S := by
    show S.map (intMatrixCast ℚ 1) = S
    rw [intMatrixCast, Matrix.map_one _ Int.cast_zero Int.cast_one, SubmoduleModel.Sub.map_one2]
  have hk : AuxiliaryTheory.ArithmeticModel.infKer s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [hComapBot, inf_bot_eq]
  rw [hFix, hk, AuxiliaryTheory.ArithmeticModel.lift_bot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hst,
    AuxiliaryTheory.ArithmeticModel.extendedLocalDefect_smul ℓ hq, hDefectZero, zero_add, hOneFix] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [ValuedLattice L]

private theorem abs_sub_le_dist_of_monotone_sum {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * ValuedLattice.dist2 x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * ValuedLattice.dist2 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [ValuedLattice.dist2]
    linarith
  have h₂ : F y - F x ≤ c * ValuedLattice.dist2 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [ValuedLattice.dist2]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem eq_mul_val_of_lipschitz_of_dense {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hWitness : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * ValuedLattice.dist2 x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ ValuedLattice.dist2 x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ ValuedLattice.dist2 x y := (ValuedLattice.abs_val_sub_le_valDist y x).trans_eq (ValuedLattice.valDist_comm y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hWitness])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := ValuedLattice.valDist_nonneg x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ hWitness]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem extend_scalar_defect_by_density : ScalarDefectExtensionByDensity := by
  intro hS2 hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with hqDef
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [hqDef] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [hqDef] using h
  obtain ⟨a', ha'⟩ := hdvd
  have hAPrimeNeZero : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have hWitness : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by simp [hqDef, padicValInt, Int.natAbs_abs]
  set t := restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with htDef
  set s := restrictScalarsMatrix ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hsDef2
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hsDef2, htDef, expand_scalar_matrix_mul, mul_comm, ← ha', hqc, restrict_scalars_algebra_map_smul_one]
  have htSpec : t * s = q • 1 := by
    rw [hsDef2, htDef, expand_scalar_matrix_mul, ← ha', hqc, restrict_scalars_algebra_map_smul_one]
  have hForallC : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (intMatrixCast ℚ (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [cast_expand_eq_expand_integral_matrix ω E.b E.b_eq, map_integral_scalar_matrix, ← E.st.map, SubmoduleModel.Sub.map_smul_of_isUnit hc'.isUnit,
      SubmoduleModel.Sub.map_one2]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.localMapDefect ℓ s (E.st.e ι S) + A.localMapDefect ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * FiniteRankModel.size2 S) := by
    intro S
    rw [local_defect_sum_of_scalar_products ℓ hq hst htSpec _ (hForallC a ha S), E.st.size2, hd, mul_assoc]
  have hTFinite : ∀ S : E.B.M.Sub ι, A.localMapDefect ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hSFinite : ∀ S : E.B.M.Sub ι, A.localMapDefect ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intMatrixCast ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intMatrixCast ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.localMapDefect ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [local_defect_eq_rel_of_stable ℓ hq hwu _ (hu S) (hw' S), local_defect_eq_rel_of_stable ℓ hq hwu _ (hu S') (hw' S')]
    exact MeasuredSystem2.rel_mono_left _ ((A.placeImage ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have hMonoST := hmono hst (hForallC a ha) (hForallC a' hAPrimeNeZero)
  have hMonoTS := hmono htSpec (hForallC a' hAPrimeNeZero) (hForallC a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.localMapDefect ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.localMapDefect ℓ s (E.st.e ι S)).toReal with hG
  have hFMono : Monotone F := fun S S' h => ENNReal.toReal_mono (hTFinite S') (hMonoST h)
  have hGMono : Monotone G := fun S S' h => ENNReal.toReal_mono (hSFinite S') (hMonoTS h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (hSFinite S) (hTFinite S), ENNReal.toReal_ofReal (mul_nonneg hc (FiniteRankModel.dim_nonneg S))] at h
    rw [FiniteRankModel.val_eq_dim, ← h, hF, hG]
    ring
  have hlip := abs_sub_le_dist_of_monotone_sum hFMono hGMono hFG
  have hFEq : ∀ S', E.B.Generated S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg S')),
      FiniteRankModel.val_eq_dim]
  have key := eq_mul_val_of_lipschitz_of_dense hc (Nat.cast_nonneg _) hlip _ hFEq (fun S ε hε => (hS2 A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (hTFinite S)]
  change ENNReal.ofReal (F S) = _
  rw [key, FiniteRankModel.val_eq_dim]

end ArithmeticCore.NumberFields
