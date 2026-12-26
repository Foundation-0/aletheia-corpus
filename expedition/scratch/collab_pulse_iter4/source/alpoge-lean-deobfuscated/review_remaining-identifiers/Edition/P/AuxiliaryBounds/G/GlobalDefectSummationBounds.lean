/- Reading edition
Sums local reduction defects over primes against a global degree quantity and derives
explicit bounds for saturated family heights and for evaluation dimension defects at
bounded integral points.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.E.ExpansionPolynomialHouseBounds
public import P.AuxiliaryBounds.S.ShiftedFamilyHeightBound
public import P.AuxiliaryBounds.S.SaturatedSectionHeightBound
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.F.FrobeniusFamilyScoreInvariance
public import P.AuxiliaryBounds.T.TraceDualBasisCoordinateBounds
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.M.MatrixActionMembershipCalculus
public import P.Auxiliary.C.ConeBoundsViaEliminationChains
public import P.Auxiliary.L.LocalMapDefectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

namespace DefectSummation

theorem evalRow_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (LocalModels.evalRow x e).map φ = LocalModels.evalRow (φ x.1, φ x.2) e := by
  ext i j
  simp [LocalModels.evalRow, map_mul, map_pow]

theorem dim_map_reduction_defect (q : Place2 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.Generated X)
    (t : Matrix κ' κ (𝓞 L)) :
    FiniteRankModel.size2 (X.map (toF t)) - FiniteRankModel.size2 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.matrixBlock q).tau2 t X).toReal := by
  have hle := (h.res q).red_shift_bounds t X
  have hc := (h.res q).mapImage t X
  have hE : h.A.globalMapDefect (reg2 h.ω t) (h.e κ X) ≠ ∞ := ArithmeticModel.matrix_cost_ne_top_of_generated _ (h.generated_e _ hX)
  have hNonzero : (h.matrixBlock q).tau2 t X ≠ ∞ := by
    have h1 := h.base_change3 q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (ArithmeticModel.extendedLocalDefect_ne_top (ℓ := q.1.P) hE) h1
  rw [← (h.res q).dim_red (X.map (toF t))]
  have heq : FiniteRankModel.size2 (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      FiniteRankModel.size2 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [FiniteRankModel.rel_toReal, ValuedLattice.rel, inf_eq_right.2 hle, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  rw [heq]
  exact ENNReal.toReal_mono hNonzero hc

theorem sum_tau_le_global {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.Generated X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (Place2 L)) :
    ∑ q ∈ s, ((h.matrixBlock q).tau2 t X).toReal * h.logPrimeWeight q ≤
      h.A.tau2 (reg2 h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.globalMapDefect (reg2 h.ω t) (h.e κ X) ≠ ∞ := ArithmeticModel.matrix_cost_ne_top_of_generated _ (h.generated_e _ hX)
  have hPrimeFibreSumBound : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.matrixBlock q).tau2 t X).toReal ≤
      h.A.localDefect P (reg2 h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.base_change3 P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have hNonzero : h.A.localMapDefect P (reg2 h.ω t) (h.e κ X) ≠ ∞ := ArithmeticModel.extendedLocalDefect_ne_top (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.matrixBlock q).tau2 t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top hNonzero (le_trans (Finset.single_le_sum (f := fun q => (h.matrixBlock q).tau2 t X)
        (fun _ _ => bot_le) hq) h1)
    rw [ArithmeticModel.localDefect_eq_toReal, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono hNonzero h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hLogPrimeMulNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.localDefect ℓ (reg2 h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [ArithmeticModel.localDefect_eq_toReal]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.matrixBlock q).tau2 t X).toReal * h.logPrimeWeight q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.matrixBlock q).tau2 t X).toReal * h.logPrimeWeight q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.matrixBlock q).tau2 t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.logPrimeWeight, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.localDefect P (reg2 h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact hPrimeFibreSumBound P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.localDefect P (reg2 h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.tau2 (reg2 h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (ArithmeticModel.summable_log_mul_localDefect hE).sum_le_tsum _ (fun ℓ _ => hLogPrimeMulNonneg ℓ)

theorem log_bounds_of_le_twice_radius {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLogTwoLe : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have hTwoLogEq : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have hLogELe : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [hTwoLogEq]; exact Real.log_le_log (by positivity) hsq
  have hLogENonneg : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) hLogELe hLogENonneg (by positivity)

theorem tower_error_le {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hLNonneg : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have hCoeffNNonneg : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg hCoeffNNonneg hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hLNonneg hn2) hCoeffNNonneg
  have hTwoLeCoeffN : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right hTwoLeCoeffN (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have b1 : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have b2 : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hNLNonneg : 0 ≤ n * l := mul_nonneg (by linarith) hLNonneg
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end DefectSummation

namespace DefectSummation

theorem exists_neg_saturated_height_bound2 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.degree2 → -h.normalizedDegreeScore (E.shiftPreimageFamily e e) ≤ scaledExpansionCost h c E Hp := by
  obtain ⟨c1, hc1, hFirstBound⟩ := exists_score_bound_by_shift_span h
  obtain ⟨c2, hSpanConstantBound, hSpan⟩ := exists_generated_height_bound h
  obtain ⟨zeroOffConstant, hc3, hZeroOff⟩ := exists_neg_saturated_height_bound h
  refine ⟨c1 + c2 + 2 * max 1 zeroOffConstant, by linarith [le_max_left (1 : ℝ) zeroOffConstant],
    fun {k} E Hp hHp e he1 heLeTwiceRadius => ?_⟩
  have a1 := hFirstBound E e he1 heLeTwiceRadius
  have a2 := hSpan E e he1 heLeTwiceRadius
  have a3 := hZeroOff E e he1 heLeTwiceRadius
  have hR : (0 : ℝ) ≤ 2 * (E.degree2 : ℝ) + 1 := by positivity
  have hScaledNegBound : (2 * (E.degree2 : ℝ) + 1) * -h.normalizedDegreeScore (E.sectionSubmodule e) ≤ (2 * (E.degree2 : ℝ) + 1) * expansionHeightBound h zeroOffConstant E :=
    mul_le_mul_of_nonneg_left a3 hR
  have hZeroOffEstimate := mul_heightBound_le_scaledCost h (c := zeroOffConstant) E hHp
  have b1 := scaledExpansionCost_one_le h hc1 E hHp
  have b2 := scaledExpansionCost_one_le h hSpanConstantBound E hHp
  rw [← scaledExpansionCost_add_coeff, ← scaledExpansionCost_add_coeff]
  linarith

end DefectSummation

theorem exists_sum_eval_dim_defect_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.degree2 → ∀ s : Finset (Place2 L),
      ∑ q ∈ s, (FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) -
        FiniteRankModel.size2 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.shiftPreimageFamily e e)).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e))) * h.logPrimeWeight q ≤
        scaledExpansionCost h c E Hp := by
  obtain ⟨regularityConstant, hRegularityConstantBound, hreg⟩ := TraceBounds2.exists_coord_matrix_entry_bound h
  obtain ⟨negativityConstant, hNegativityConstantBound, hneg⟩ := DefectSummation.exists_neg_saturated_height_bound2 h
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLogConstNonneg : 0 ≤ Real.log regularityConstant := Real.log_nonneg hRegularityConstantBound
  refine ⟨2 * Real.log regularityConstant + 8 * Real.log (Fintype.card h.D) + 10 + negativityConstant, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 heLeTwiceRadius s => ?_⟩
  have hw : h.W.Generated (E.shiftPreimageFamily e e) := (E.toData2.word_saturatedFamily_and_sections (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := LocalModels.evalRow p e
  have htF : (toF t : Matrix Unit (Fin e) L) = LocalModels.evalRow ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, LocalModels.evalRow]
  have hcol : ∑ q ∈ s, (FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) -
        FiniteRankModel.size2 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.shiftPreimageFamily e e)).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e))) * h.logPrimeWeight q ≤
      h.A.tau2 (reg2 h.ω t) (h.e (Fin e) (E.shiftPreimageFamily e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (DefectSummation.sum_tau_le_global h (E.shiftPreimageFamily e e) hw t s)
    have hwt : 0 ≤ h.logPrimeWeight q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have hMapTEq : t.map q.1.ι = LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e := DefectSummation.evalRow_map _ p e
    have hq := DefectSummation.dim_map_reduction_defect h q (E.shiftPreimageFamily e e) hw t
    rw [htF, hMapTEq] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have hOneLeHp : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have hHouseBound : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, LocalModels.evalRow]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have hRegBound := hreg t _ hHouseBound
  have hBoundPos : 0 < regularityConstant * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have hExtBound := h.toExt.score_kernel_image_bound (E.shiftPreimageFamily e e) hw t hBoundPos hRegBound
  rw [htF] at hExtBound
  have hk : h.W.Generated (E.shiftPreimageFamily e e ⊓ (⊥ : h.W.M.Sub Unit).comap2 (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) :=
    SubmoduleModel.Generated.inf hw (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot _))
  have hK := h.toExt.frobeniusFamilyScore_nonpos _ hk
  have hI := h.toExt.frobeniusFamilyScore_nonpos _ (SubmoduleModel.Generated.map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ FiniteRankModel.size2 (⊤ : h.W.M.Sub Unit) := FiniteRankModel.dim_strictMono.monotone le_top
      _ = 1 := by rw [FiniteRankModel.dim_top, h.W.mass]; simp
  have hLogMulEq : Real.log (regularityConstant * (Hp : ℝ) ^ (e - 1)) = Real.log regularityConstant + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have hLogBoundNonneg : 0 ≤ Real.log (regularityConstant * (Hp : ℝ) ^ (e - 1)) := by
    rw [hLogMulEq]; have := Real.log_nonneg hOneLeHp; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at hExtBound
  push_cast at hExtBound
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hOneLeH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hELeRadius : (e : ℝ) ≤ 2 * E.degree2 := by exact_mod_cast heLeTwiceRadius
  have hOneLeEReal : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, hAuxLogBound⟩ := DefectSummation.log_bounds_of_le_twice_radius hELeRadius hOneLeEReal hRadiusNonneg hOneLeH
  have hFuncBound : sizeLogCost (e + 1) ≤ 2 * ((E.degree2 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1))) := by
    unfold sizeLogCost; push_cast; exact hAuxLogBound
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.degree2 : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have hLogHpNonneg : 0 ≤ Real.log Hp := Real.log_nonneg hOneLeHp
  have hPowLogLe : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.degree2 : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem hLogHpNonneg
  have hMapBound : FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) *
      Real.log (regularityConstant * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (regularityConstant * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg hLogBoundNonneg
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.degree2 : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) hLogCardNonneg
  have hLogSumLe : Real.log regularityConstant + 2 * ((E.degree2 : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.degree2 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)))) +
      4 * ((E.degree2 : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      scaledExpansionCost h (2 * Real.log regularityConstant + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [scaledExpansionCost_eq_mul_bracket]
    unfold expansionHeightCost
    exact DefectSummation.tower_error_le (by linarith) hℓ (sum_expansion_heights_nonneg h E) hLogConstNonneg hLogCardNonneg hLogHpNonneg
  have hX := hneg E Hp hHp e he1 heLeTwiceRadius
  rw [← scaledExpansionCost_add_coeff]
  linarith [hLogMulEq]

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors
