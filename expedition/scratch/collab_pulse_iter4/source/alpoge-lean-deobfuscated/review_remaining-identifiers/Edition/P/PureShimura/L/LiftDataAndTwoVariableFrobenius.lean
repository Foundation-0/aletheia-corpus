/- Reading edition
Proves existence of lift data from power-series, projection and bounded fiber inputs, and
proves existence of two-variable Frobenius lifts from power-series lift input alone.
-/

import P.PureShimura.S.StripDataFromPowerSeriesLifts
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
open MvPowerSeries IsLocalRing
theorem lift_data_exists_of_bounds (hOrderAux : PowerSeriesLiftProperties) (cp : UniversalLiftExists) (wt : boundedFiberWitnesses) : LiftDataExists := fun _ => ⟨1, one_pos, fun p e _ _ => by
  have hp := e.v.hp.1
  obtain ⟨-, hFirstWeight, -, hSecondWeight, -⟩ := wt.2 p e
  obtain ⟨⟨φ₁, scale2, -⟩, ignoreExtra, pS, -, uS, hUnit, -⟩ := hOrderAux p 1 e.W e.frobeniusOnValuationRing hp hFirstWeight hSecondWeight
  obtain ⟨O, _, ι, φ, hIotaProp, hPhiProp, cm, ⟨τ, hτ⟩, d1, d2, un⟩ := cp p _ φ₁ (X 0) hp pS.1 (ignoreExtra _ scale2)
  let π : FormalCoordinateData 1 e.W →+* PowerSeries (ResidueField e.W) :=
    (renameEquiv _ finOneEquiv).toRingEquiv.toRingHom.comp (MvPowerSeries.map (residue e.W))
  have πX : π (X 0) = PowerSeries.X := (congrArg _ (map_X _ _)).trans (rename_X _ _)
  have πs : Function.Surjective π := (renameEquiv _ finOneEquiv).surjective.comp fun F => by
    choose c h using fun m => residue_surjective (coeff m F)
    exact ⟨c, MvPowerSeries.ext h⟩
  have hPiZeroIff : ∀ s, π s = 0 ↔ (p : FormalCoordinateData 1 e.W) ∣ s := fun s => ⟨fun h => map_natCast (C (σ := Fin 1) (R := e.W)) p ▸ C_dvd_of_dvd_coeffs fun m =>
    (not_isUnit_iff_p_dvd wt _).1 ((residue_eq_zero_iff _).1 (congrArg (coeff m) ((map_eq_zero_iff _ (renameEquiv _ finOneEquiv).injective).1 h))),
    fun ⟨c, h⟩ => by
      rw [h, map_mul, map_natCast, ← map_natCast (PowerSeries.C.comp (residue e.W)), RingHom.comp_apply,
        (residue_eq_zero_iff _).2 ((not_isUnit_iff_p_dvd wt _).2 dvd_rfl), map_zero, zero_mul]⟩
  let κ := HahnSeries.ofPowerSeries ℤ (ResidueField e.W)
  have p0 : (p : LaurentSeries (ResidueField e.W)) = 0 := by
    rw [← map_natCast (κ.comp π), RingHom.comp_apply, (hPiZeroIff _).2 dvd_rfl, map_zero]
  have x0 : κ PowerSeries.X ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  obtain ⟨ρ, hρ, -⟩ := un (LaurentSeries _) (κ.comp π) (by rw [p0, Ideal.span_singleton_zero]; infer_instance)
    (by rw [RingHom.comp_apply, πX]; exact x0.isUnit)
  have hRhoIota : ∀ s, ρ (ι s) = κ (π s) := RingHom.congr_fun hρ
  have hRhoTau : ρ τ = κ PowerSeries.X := by rw [hτ, hRhoIota, πX]
  have hDvdZero : ∀ y, (p : O) ∣ y → ρ y = 0 := fun _ ⟨c, h⟩ => by rw [h, map_mul, map_natCast, p0, zero_mul]
  have st : IsSaturated2 p ι := fun s h => (hPiZeroIff s).1 (HahnSeries.ofPowerSeries_injective (((hRhoIota s).symm.trans (hDvdZero _ h)).trans (map_zero κ).symm))
  have hZeroDvd : ∀ y, ρ y = 0 → (p : O) ∣ y := fun y h => by
    obtain ⟨a, k, q⟩ := d1 y
    have := hDvdZero _ q
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, hRhoIota, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, hPiZeroIff] at this
    rwa [dvd_sub_left (by simpa only [map_natCast] using map_dvd ι this), ← hτ, (τ.isUnit.pow k).dvd_mul_left] at q
  have sj : Function.Surjective ρ := fun x => by
    obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (ResidueField e.W)) x
    obtain ⟨s, rfl⟩ := πs f
    refine ⟨ι s * τ⁻¹.1 ^ j, mul_right_cancel₀ (pow_ne_zero j x0) (Eq.trans ?_ q.symm)⟩
    rw [← hRhoTau, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one, hRhoIota]; rfl
  choose θ hθ using fun d : ℕ => ((hOrderAux p 1 _ φ₁ hp pS (ignoreExtra _ scale2)).2.2.2.2.1 O _ hIotaProp.2 ι (fun _ => p * τ⁻¹.1 ^ d)
    fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩).exists
  obtain ⟨s, hs, -⟩ := un O (ι.comp (MvPowerSeries.map e.frobeniusOnValuationRing)) hIotaProp.2 (by rw [RingHom.comp_apply, map_X, ← hτ]; exact τ.isUnit)
  have cs : (MvPowerSeries.map e.frobeniusOnValuationRing).comp φ₁ = φ₁.comp (MvPowerSeries.map e.frobeniusOnValuationRing) :=
    (uS _ _ hUnit (C.comp (e.frobeniusOnValuationRing.comp e.frobeniusOnValuationRing)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [scale2.2.2.2], fun i => by simp [scale2.2.2.1]⟩ ⟨RingHom.ext fun x => by simp [scale2.2.2.2], fun i => by
        simp [scale2.2.2.1]⟩
  exact ⟨⟨O, ι, φ₁, φ, τ, ρ, fun d => (θ d).range, ⟨scale2, cm, hτ⟩, ⟨hIotaProp, hPhiProp, (show RingHom.ker ρ = _ from Ideal.ext fun y =>
      (Iff.intro (hZeroDvd y) (hDvdZero y)).trans Ideal.mem_span_singleton.symm) ▸ RingHom.ker_isMaximal_of_surjective ρ sj, st⟩,
    ⟨sj, hDvdZero _ dvd_rfl, hRhoTau.trans (HahnSeries.ofPowerSeries_X ..), fun y => ⟨fun ⟨f, q⟩ => (πs f).imp fun s t => hZeroDvd _ (by
      rw [map_sub, hRhoIota, t, ← q, sub_self]), fun ⟨s, q⟩ => ⟨π s, ((sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (hDvdZero _ q))).trans (hRhoIota s)).symm⟩⟩⟩,
    fun d => ⟨θ d, (hθ d).1, (hθ d).2 0, rfl⟩, s, hs, (un O ((s.comp φ).comp ι) hIotaProp.2 (by
      rw [RingHom.comp_apply, ← hτ]; exact τ.isUnit.map _)).unique rfl (by
        rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, cm, RingHom.comp_assoc, ← cs, RingHom.comp_assoc, cm,
          ← RingHom.comp_assoc _ ι s, hs, RingHom.comp_assoc])⟩⟩⟩
theorem two_variable_frobenius_lift_exists (hOrderAux : PowerSeriesLiftProperties) : TwoVariableFrobeniusLiftExists := fun _ => ⟨1, one_pos, fun p e _ _ r => by
  have hp := e.v.hp.1
  obtain ⟨hFirstWeight, hSecondWeight, hLiftProp, hCoeffMap⟩ := r.scale2.1
  obtain ⟨-, ignoreExtra, pS, -, u1, c1, -⟩ := hOrderAux p 1 e.W e.frobeniusOnValuationRing hp hFirstWeight hSecondWeight
  obtain ⟨-, -, -, -, hFirstCoeff, c2, -⟩ := hOrderAux p 2 e.W e.frobeniusOnValuationRing hp hFirstWeight hSecondWeight
  obtain ⟨-, -, -, -, -, -, -, -, ψ, -, hPsiX, hPsiC⟩ := hOrderAux p 1 _ r.φ₁ hp pS (ignoreExtra _ r.scale2.1)
  let ε := (MvPowerSeries.finSuccEquiv e.W 1).toRingEquiv
  have hEpsC : ∀ c, ε (C c) = .C (C c) := finSuccEquiv_C
  have ε0 : ε (X 0) = .X := finSuccEquiv_X_zero
  have hEpsX1 : ε (X 1) = .C (X 0) := finSuccEquiv_X_succ 0
  let φ₂ := ε.symm.toRingHom.comp (ψ.comp ε.toRingHom)
  have h2 : ∀ F, ε (φ₂ F) = ψ (ε F) := fun F => ε.apply_symm_apply _
  have hPhiXPow : ∀ i, φ₂ (X i) = X i ^ p := Fin.forall_fin_two.2 ⟨ε.injective (by rw [h2, map_pow, ε0, hPsiX]),
    ε.injective (by rw [h2, map_pow, hEpsX1, hPsiC, hLiftProp, map_pow])⟩
  have hPhiC : ∀ x, φ₂ (C x) = C (e.frobeniusOnValuationRing x) := fun x => ε.injective (by rw [h2, hEpsC, hEpsC, hPsiC, hCoeffMap])
  have m1 : ∀ i k : Fin 2, (if i = k then 0 else X 0 : FormalCoordinateData 1 e.W) ∈ Ideal.span (Set.range X) := fun i k => by
    split_ifs
    exacts [zero_mem _, Ideal.subset_span ⟨0, rfl⟩]
  choose horizontalPoints complexAdjoint secondVariable using fun i => (hFirstCoeff _ _ c1 C _ (m1 i)).exists
  choose pr hPrCompC hPrX using fun j : Fin 2 => (u1 _ _ c2 C (fun _ => X j.rev) fun _ => Ideal.subset_span (Set.mem_range_self _)).exists
  have hFixC : ∀ i x, horizontalPoints i (C x) = C x := fun i => RingHom.congr_fun (complexAdjoint i)
  have hPrFixC : ∀ i x, pr i (C x) = C x := fun i => RingHom.congr_fun (hPrCompC i)
  have a0 : PowerSeries.constantCoeff.comp ε.toRingHom = horizontalPoints 0 := (hFirstCoeff _ _ c1 C _ (m1 0)).unique
    ⟨RingHom.ext fun x => by simp [hEpsC], Fin.forall_fin_two.2 ⟨by simp [ε0], by simp [hEpsX1]⟩⟩ ⟨complexAdjoint 0, secondVariable 0⟩
  refine ⟨φ₂, horizontalPoints, pr, (PowerSeries.map r.ι).comp ε.toRingHom, ⟨hFirstWeight, hSecondWeight, hPhiXPow, hPhiC⟩, fun F ⟨G, q⟩ => ?_,
    RingHom.ext fun F => by rw [← a0]; rfl, fun c => by simp [hEpsC], fun φ' x c => RingHom.ext fun F => ?_, fun i => ⟨?_, ?_, hPrCompC i, fun j => ?_⟩⟩
  · have : C (p : FormalCoordinateData 1 e.W) ∣ (ε F : MvPowerSeries Unit _) := C_dvd_of_dvd_coeffs fun m => r.of_boundedStrip.2.2.2 _ ⟨coeff m G, (congrArg (coeff m) q).trans (by
      rw [← map_natCast (C (σ := Unit) (R := r.O)) p]; exact coeff_C_mul m G _)⟩
    rw [map_natCast] at this
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd ε.symm this
  · change φ' (PowerSeries.map r.ι (ε F)) = PowerSeries.map r.ι (ε (φ₂ F))
    rw [h2]
    refine sub_eq_zero.1 (eq_zero_of_infinitely_divisible (z := PowerSeries.X) inferInstance
      (fun G => φ' (PowerSeries.map r.ι G) - PowerSeries.map r.ι (ψ G)) (fun G => ⟨PowerSeries.X ^ (p - 1), .mk fun n => PowerSeries.coeff (n + 1) G, ?_⟩) _)
    rw [mul_pow_sub_one hp.ne_zero]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, x, c, hPsiX, hPsiC,
      show ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) from RingHom.congr_fun r.scale2.2.1, add_sub_add_right_eq_sub, ← mul_sub]
  · refine (hFirstCoeff _ _ c1 (C.comp e.frobeniusOnValuationRing) _ fun k => Ideal.pow_mem_of_mem _ (m1 i k) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [hFixC, hCoeffMap], fun k => ?_⟩ ⟨RingHom.ext fun x => by simp [hFixC, hPhiC], fun k => by simp only [RingHom.comp_apply, hPhiXPow, map_pow, secondVariable]⟩
    rw [RingHom.comp_apply, secondVariable]
    split_ifs
    exacts [by rw [map_zero, zero_pow hp.ne_zero], hLiftProp 0]
  · refine (hFirstCoeff _ ⊥ inferInstance (RingHom.id _) (fun _ => 0) fun _ => rfl).unique ⟨RingHom.ext fun x => by simp [hFixC], fun k => ?_⟩
      ⟨RingHom.ext fun x => by simp, fun k => by simp⟩
    rw [RingHom.comp_apply, secondVariable]
    split_ifs <;> simp
  · refine (u1 _ _ c1 C (fun _ => if i = j.rev then 0 else X 0) fun _ => m1 _ _).unique
      ⟨RingHom.ext fun x => by simp [hFixC, hPrFixC], fun k => by rw [RingHom.comp_apply, hPrX, secondVariable]⟩ ⟨?_, fun k => ?_⟩
    · split_ifs
      exacts [rfl, RingHom.ext fun x => by simp]
    · obtain rfl := Subsingleton.elim k 0
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
end PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
