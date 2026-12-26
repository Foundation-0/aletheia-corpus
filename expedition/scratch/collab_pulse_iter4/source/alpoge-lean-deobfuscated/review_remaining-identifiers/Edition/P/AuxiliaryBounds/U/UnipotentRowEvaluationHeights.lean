/- Reading edition
Studies unipotent expansion data with integer shifts. Evaluation rows at (Q,1) and shift
matrices are related to form spans, giving p-adic local defect gains and a log Q dimension
drop estimate.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.AuxiliaryBounds.S.SaturatedGrowthAndLocalDefect
public import P.Auxiliary.G.GradedProductCompatibility
public import P.ZeroEstimates.S.ShiftedSpansAlongLinearFormProducts
public import P.Auxiliary.P.PrimeValuationLogBounds
public import P.Auxiliary.S.SymmetricPowerGenericFiber

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.LocalModels
namespace UnipotentEvaluation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem reg_intCast_smul {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : reg2 ω ((u : 𝓞 L) • t) = u • reg2 ω t := by
  ext p q
  simp only [reg2, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] [IsGalois ℚ L] in
theorem toF_evalRow_cast (Q : ℕ) (n : ℕ) :
    toF (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) n) = LocalModels.evalRow ((Q : L), (1 : L)) n := by
  ext u i
  simp [toF, LocalModels.evalRow]

omit [NumberField L] [IsGalois ℚ L] in
theorem toF_shiftMatrix (α β : 𝓞 L) (n : ℕ) :
    toF (LocalModels.shiftMatrix α β n) = LocalModels.shiftMatrix (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp only [toF, LocalModels.shiftMatrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem intCast_shiftMatrix (α β : ℤ) (n : ℕ) :
    (toCoordPolynomial (LocalModels.shiftMatrix α β n) : Matrix _ _ (𝓞 L)) = LocalModels.shiftMatrix (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [toCoordPolynomial, LocalModels.shiftMatrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem shiftMatrix_neg_eq_add_smul (Q v : ℕ) (n : ℕ) :
    LocalModels.shiftMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      LocalModels.shiftMatrix (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • LocalModels.shiftMatrix (0 : 𝓞 L) 1 n := by
  ext i j
  simp only [LocalModels.shiftMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem data_g_entries_of_unipotent {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.toData2.g v 0 0 = 1 ∧ E.toData2.g v 0 1 = ((v : ℕ) : L) ∧ E.toData2.g v 1 0 = 0 ∧ E.toData2.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp [toF]

theorem isAdapted_scaled_pair {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.toData2.IsAdapted (c * Q, c) := by
  refine ⟨fun h0 => hc (congrArg Prod.snd h0), fun v => ?_⟩
  obtain ⟨hTopLeftEq2, hPairZeroOne, -, -⟩ := data_g_entries_of_unipotent E hg v
  simp only [LocalModels.Data2.ratio_scalar_descends, hTopLeftEq2, hPairZeroOne]
  have hQAddCastNeZero : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at hQAddCastNeZero
  have : 1 * (c * (Q : L)) + ((v : ℕ) : L) * c = c * ((Q : L) + ((v : ℕ) : L)) := by ring
  rw [this]
  exact mul_ne_zero hc hQAddCastNeZero

theorem formSpan_mono {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k) (e : ℕ)
    {m m' : Multiset (Fin k)} (hm : m ≤ m') : formSpan2 D e m e ≤ formSpan2 D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (formSpan_le_cons D (by omega) a)

theorem evalRow_map_formSpan_eq {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.degree2 + 1) {m : Multiset (Fin k)} (hm : m ≤ radiusMultiset E.toData2) :
    (formSpan2 E.toData2 e m e).map (LocalModels.evalRow ((Q : L), (1 : L)) e) =
      (E.sectionSubmodule e).map (LocalModels.evalRow ((Q : L), (1 : L)) e) := by
  have hoff : E.toData2.IsAdapted ((Q : L), 1) := by simpa using isAdapted_scaled_pair E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.toData2.shiftPreimageFamily e e).map (LocalModels.evalRow ((Q : L), (1 : L)) e) =
      (E.sectionSubmodule e).map (LocalModels.evalRow ((Q : L), (1 : L)) e) := by
    rw [← E.toData2.eval_generatedFamily_eq_diagonal e hoff.1, E.toData2.eval_generatedFamily_off_support e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← formSpan_radiusMultiset E.toData2 he]
    exact SubmoduleModel.Sub.map_mono2 _ (formSpan_mono E.toData2 e hm)
  · have := formSpan_mono E.toData2 e (Multiset.zero_le m)
    rw [formSpan_zero] at this
    exact SubmoduleModel.Sub.map_mono2 _ this


theorem commutant_reg_map {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) (S : h.W.M.Sub ι) :
    ArithmeticModel.mapIntMatrix (reg2 h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change SubmoduleModel.Sub.map (intMatrixCast ℚ (reg2 h.ω X)) (h.e ι S) = _
  rw [show intMatrixCast ℚ (reg2 h.ω X) = reg2 h.b (toF X) from (reg_toF_eq_map_intCast h.ω h.b h.b_eq X).symm, h.e_map]

theorem localDefect_padic_step {k : ℕ} (E : h.ExpansionData k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.degree2 + 1) (ℓ : Nat.Primes) (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ radiusMultiset E.toData2) :
    h.A.localMapDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (FiniteRankModel.size2 (h.e _ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))) -
          FiniteRankModel.size2 (h.e _ (formSpan2 E.toData2 (d + 1) m (d + 1)))) ≤
    h.A.localMapDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (formSpan2 E.toData2 (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  obtain ⟨hTopLeftEq2, hPairZeroOne, hVAux, hVSpec⟩ := data_g_entries_of_unipotent E hg v
  obtain ⟨s0, hs0⟩ := IntegralEvaluation.exists_left_inverse_shiftMatrix (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hu : (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  have hX : reg2 h.ω (LocalModels.shiftMatrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • reg2 h.ω (LocalModels.shiftMatrix (0 : 𝓞 L) 1 d) =
      reg2 h.ω (LocalModels.shiftMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [shiftMatrix_neg_eq_add_smul Q v d, reg_add2, reg_intCast_smul, neg_smul, ← sub_eq_add_neg]
  refine ValuationDescent3.padic_drop_le ℓ _ (reg2 h.ω (LocalModels.shiftMatrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (reg2 h.ω (LocalModels.shiftMatrix (0 : 𝓞 L) 1 d)) _ hu (reg2 h.ω (toCoordPolynomial s0)) ?_
    (h.e _ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : LocalModels.shiftMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d = toCoordPolynomial (LocalModels.shiftMatrix (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [intCast_shiftMatrix]; simp
    rw [hX, ← reg_mul, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), reg_one]
  · exact OrderHomClass.mono (h.e _) (formSpan_le_cons E.toData2 (by omega) v)
  · rw [commutant_reg_map, commutant_reg_map, toF_evalRow_cast, evalRow_map_formSpan_eq E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      evalRow_map_formSpan_eq E hg hQ hd hm]
  · rw [hX, commutant_reg_map, toF_shiftMatrix]
    simp only [map_one, map_neg, map_natCast]
    change h.e _ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)) ⊓
      SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show intMatrixCast ℚ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        reg2 h.b (toF (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (reg_toF_eq_map_intCast h.ω h.b h.b_eq _).symm,
      toF_evalRow_cast]
    have hb : SubmoduleModel.Sub.comap2 (reg2 h.b (LocalModels.evalRow ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (SubmoduleModel.Sub.comap2 (LocalModels.evalRow ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.baseCompat2, map_bot]
    rw [hb, ← map_inf]
    congr 1
    have hNegQNegOne : E.toData2.IsAdapted (-(Q : L), -(1 : L)) := by
      simpa using isAdapted_scaled_pair E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)
    have hBc := comap_shiftMatrix_formSpan E.toData2 (α := (1 : L)) (β := -(Q : L)) hNegQNegOne hcard
    rw [comap_evalRow_bot_eq_map_shiftMatrix (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    dsimp only
    rw [← hBc, SubmoduleModel.Sub.map_comap_eq2, inf_comm]
  · rw [commutant_reg_map, toF_shiftMatrix]
    apply OrderHomClass.mono (h.e _)
    simp only [map_one, map_natCast]
    rw [formSpan_cons E.toData2 (d + 1) v m d, hTopLeftEq2, hPairZeroOne]
    exact SubmoduleModel.Sub.map_comap_le2 _ _
  · rw [commutant_reg_map, toF_shiftMatrix]
    apply OrderHomClass.mono (h.e _)
    simp only [map_zero, map_one]
    exact map_shiftMatrix_formSpan_le E.toData2 hcard 0 1


theorem exists_padic_weights_localDefect {k : ℕ} (E : h.ExpansionData k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.degree2 + 1) (m : Multiset (Fin k))
    (hm : m ≤ radiusMultiset E.toData2) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = FiniteRankModel.size2 (h.e _ (formSpan2 E.toData2 (d + 1) m (d + 1))) - FiniteRankModel.size2 (h.e _ (E.sectionSubmodule (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.localMapDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (formSpan2 E.toData2 (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.localMapDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.sectionSubmodule (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_, fun ℓ => ?_⟩
    · simp [formSpan_zero]
    · simp [formSpan_zero]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    have hPairZeroOne := OrderHomClass.mono (h.e (Fin (d + 1)))
      (formSpan_le_cons E.toData2 (e := d + 1) (N := d + 1) (m := m) (by omega) v)
    set Δ : ℝ := FiniteRankModel.size2 (h.e _ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))) -
      FiniteRankModel.size2 (h.e _ (formSpan2 E.toData2 (d + 1) m (d + 1))) with hΔ
    have hDeltaNonneg : 0 ≤ Δ := by rw [hΔ]; linarith [FiniteRankModel.dim_mono hPairZeroOne]
    refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, fun ℓ => ?_⟩
    · show 0 ≤ c w + (if w = v then Δ else 0)
      split_ifs <;> linarith [hc0 w]
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have hValuationBound := localDefect_padic_step h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
          Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc _ ≤ h.A.localMapDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]; exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.localMapDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            rw [add_assoc]
        _ ≤ h.A.localMapDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (formSpan2 E.toData2 (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add hValuationBound le_rfl
        _ ≤ _ := hτ ℓ


theorem log_mul_dim_drop_le_tau {k : ℕ} (E : h.ExpansionData k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.degree2) :
    Real.log Q * (FiniteRankModel.size2 (E.toData2.shiftPreimageFamily e e) - FiniteRankModel.size2 (E.sectionSubmodule e)) ≤
      h.A.tau2 (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.sectionSubmodule e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hd : d + 1 ≤ 2 * E.degree2 + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := exists_padic_weights_localDefect h E hg hQ hd (radiusMultiset E.toData2) le_rfl
  rw [formSpan_radiusMultiset E.toData2 hd, h.eqMap, h.eqMap] at hcs
  rw [formSpan_radiusMultiset E.toData2 hd] at hτ
  have hProductSections : h.W.Generated (E.sectionSubmodule (d + 1)) := by
    unfold LocalModels.Data2.sectionSubmodule
    exact LocalModels.Determinant2.generated_iInf fun v =>
      SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)
  have hw : h.A.Generated (h.e _ (E.sectionSubmodule (d + 1))) := h.generated_e _ hProductSections
  have hE := h.deg.summable (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ hw
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.localDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.sectionSubmodule (d + 1))) := fun ℓ => by
    rw [ArithmeticModel.localDefect_eq_toReal]
    exact (ENNReal.ofReal_le_iff_le_toReal (ArithmeticModel.extendedLocalDefect_ne_top ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := fun v => by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k =>
    (IntegralEvaluation.finite_prime_divisors (hu v)).toFinset with hs
  have hPrimeLogNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [IntegralEvaluation.factor_log_sum_eq (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have h3 : ∑ ℓ ∈ s, Real.log ℓ * h.A.localDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.sectionSubmodule (d + 1))) ≤ h.A.tau2 (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.sectionSubmodule (d + 1))) :=
    Summable.sum_le_tsum s (fun ℓ _ => mul_nonneg (hPrimeLogNonneg ℓ) (by rw [ArithmeticModel.localDefect_eq_toReal]; exact ENNReal.toReal_nonneg))
      (ArithmeticModel.summable_log_mul_localDefect hE)
  have hcard : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.ω.index_nonempty
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard]
  calc Real.log Q * (FiniteRankModel.size2 (E.toData2.shiftPreimageFamily (d + 1) (d + 1)) - FiniteRankModel.size2 (E.sectionSubmodule (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]; ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.localDefect ℓ (reg2 h.ω (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.sectionSubmodule (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (hPrimeLogNonneg ℓ)
    _ ≤ _ := h3

end UnipotentEvaluation
end ZeroEstimates.Field
