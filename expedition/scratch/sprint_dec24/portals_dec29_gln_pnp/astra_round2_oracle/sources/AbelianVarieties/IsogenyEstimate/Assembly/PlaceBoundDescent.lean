import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence
import AbelianVarieties.IsogenyEstimate.Assembly.RadicalBoundFromPlaces
import AbelianVarieties.IsogenyEstimate.Assembly.TorsionGaloisInvariance
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame
import AbelianVarieties.IsogenyEstimate.LegendreCurve.UnitSubgroup
import AbelianVarieties.IsogenyEstimate.LegendreCurve.GammaFieldValuation
import AbelianVarieties.IsogenyEstimate.Velu.GammaHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.PlaceBoundDescent

open NumberField IsDedekindDomain

noncomputable section

section AddVal

variable {E : Type} [Field E] [NumberField E]

open Classical in
def finitePlaceAddVal (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have hvxy : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log hvxy hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log hvxy hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem finitePlaceAddVal_apply (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    finitePlaceAddVal w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [finitePlaceAddVal, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem exists_over (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hne : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, hne⟩, hlo⟩

theorem finitePlaceAddVal_algebraMap (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    finitePlaceAddVal w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [finitePlaceAddVal_apply w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem ram_pos (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end AddVal

end

end IsogenyEstimate.F.PlaceBoundDescent

namespace IsogenyEstimate.F.PlaceBoundDescent

open IsogenyEstimate IsogenyEstimate.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem finitePlaceAbs_eq_zpow {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.finitePlaceAbs v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have hv : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ hv]
  have : (WithZero.unzero hv).toAdd = WithZero.log (v.valuation F x) := by
    revert hv
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem core_place (hC5 : IsogenyEstimate.C.C5) (hC6b : IsogenyEstimate.C.C6b) (hC6c : IsogenyEstimate.C.C6c) (hV6b : V.V6b) (hVM : IsogenyEstimate.F.VeluCommutesFieldMap)
    {F L Om' : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field Om'] [CharZero Om'] [DecidableEq Om'] (φ : L →+* Om') (ψ : F →+* Om')
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (lamF : F) (h0 : lamF ≠ 0) (h1 : lamF ≠ 1) (lL : L) (hlL : algebraMap F L lamF = lL)
    (N : ℕ) (hN : 0 < N)
    (TL : (Leg lL).toAffine.Point) (hTL : addOrderOf TL = N)
    (m : (Leg lL).toAffine.Point →+ (Leg (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (Leg lL).toAffine.Nonsingular x y),
        ∃ h' : (Leg (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (hDn : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (KernelXPolynomial (φ lL) (AddSubgroup.zmultiples ((N / n) • m TL))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (hv2 : v.valuation F (2 * (N : F)) = 1)
    (hvl : v.valuation F lamF < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.gam (φ lL) (AddSubgroup.zmultiples ((N / α) • m TL)) ∧
      Core.finitePlaceAbs v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      hgt γ ≤ 2 * hgt lamF + 20 * Real.log (2 * N) := by
  have hinjF : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have hl0 : lL ≠ 0 := by rw [← hlL]; exact (_root_.map_ne_zero _).mpr h0
  have hl1 : lL ≠ 1 := fun h => h1 (hinjF (by rw [hlL, h, map_one]))
  set CL := AddSubgroup.zmultiples TL with hCL
  have hcardCL : Nat.card CL = N := by rw [hCL, Nat.card_zmultiples, hTL]
  have : Finite CL := Nat.finite_of_card_ne_zero (by omega)
  have hordCL : ord lL CL = N := hcardCL
  have hmapCL : CL.map m = AddSubgroup.zmultiples (m TL) := by
    rw [hCL, AddMonoidHom.map_zmultiples]
  have hordm : addOrderOf (m TL) = N := by rw [addOrderOf_injective m hm TL, hTL]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have hmemSubfieldOfExists : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have hcoeffMemFull : ∀ i, (KernelXPolynomial lL CL).coeff i ∈ K0 := by
    intro i
    apply hmemSubfieldOfExists
    obtain ⟨c, hc⟩ := hDn N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← hmapCL, (hVM L Om' φ lL m hms CL).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := exists_over (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have hepos : 0 < e := ram_pos v w
  have hvl0 : v.valuation F lamF ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hlogneg : WithZero.log (v.valuation F lamF) < 0 := by
    have := (WithZero.log_lt_log hvl0 one_ne_zero).mpr hvl
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F lamF))).toNat with ho
  have hoZ : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F lamF)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have hopos : 0 < o := by omega
  have hwl : finitePlaceAddVal w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← hlL, finitePlaceAddVal_algebraMap v w h0]
    congr 1
    push_cast
    rw [hoZ]
  have h2N : finitePlaceAddVal w (2 * (ord lL CL : L)) = 0 := by
    have h2 : (2 * (ord lL CL : L)) = algebraMap F L (2 * (N : F)) := by
      rw [hordCL, map_mul, map_natCast, map_ofNat]
    have h2ne : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, finitePlaceAddVal_algebraMap v w h2ne, hv2]
    simp
  have hdiv : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, finitePlaceAddVal w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, finitePlaceAddVal_algebraMap v w hf⟩
  obtain ⟨C0, hyp101, he0, hineq⟩ := hC5 L (finitePlaceAddVal w) lL hl0 hl1 CL K0 e (e * o) h2N hwl
    (Nat.mul_pos hepos hopos) ⟨lamF, hlL⟩ hcoeffMemFull hdiv
  have hsubgroupLe : C0 ≤ CL := fun T hT => ((hyp101 T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective hsubgroupLe)
  set α := Nat.card C0 with hα
  have hαpos : 0 < α := Nat.card_pos
  have hαN : α ∣ N := hcardCL ▸ AddSubgroup.card_dvd_of_le hsubgroupLe
  have hNle : N ≤ 4 * o * α ^ 2 := by
    rw [hordCL] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this hepos
  have hmapC0 : C0.map m = AddSubgroup.zmultiples ((N / α) • m TL) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m TL) := hmapCL ▸ AddSubgroup.map_mono hsubgroupLe
    have := le_zmultiples_eq (m TL) N hordm hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have hyp322 := hVM L Om' φ lL m hms C0
  have hcoeffMemSub : ∀ i, (KernelXPolynomial lL C0).coeff i ∈ K0 := by
    intro i
    apply hmemSubfieldOfExists
    obtain ⟨c, hc⟩ := hDn α hαN i
    refine ⟨c, ?_⟩
    rw [hc, ← hmapC0, hyp322.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := hC6b L lL hl0 hl1 C0 he0 K0 ⟨lamF, hlL⟩ hcoeffMemSub
  have hwgam := hC6c L (finitePlaceAddVal w) lL hl0 hl1 C0 (by
    intro T hT
    rcases ((hyp101 T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at hwgam
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at hwgam
    exact WithTop.top_ne_coe (by rw [hwgam]; rfl)
  rw [← hγ, finitePlaceAddVal_algebraMap v w hγ0] at hwgam
  have hordC0 : ord lL C0 = α := rfl
  rw [hordC0, ← WithTop.coe_nsmul, WithTop.coe_inj] at hwgam
  have hval : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [hwgam]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast hepos.ne') h3
  refine ⟨α, hαN, γ, hγ0, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← hyp322.2.2.2, hmapC0]
  · rw [finitePlaceAbs_eq_zpow v hγ0]
    have hNv : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le hNv
    have hlog : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [hlog, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast hNle
      have ho1 : (1 : ℝ) ≤ o := by exact_mod_cast hopos
      push_cast
      nlinarith
    linarith
  · have hh := hV6b L lL hl0 hl1 C0 he0
    have hlh : hgt lL = hgt lamF := by rw [← hlL]; exact IsogenyEstimate.G.htBridge_hb2 F L _ lamF
    rw [← hγ, IsogenyEstimate.G.htBridge_hb2 F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast hαpos
    have hαN' : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN hαN
    have : Real.log (2 * (ord lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [hordC0]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end IsogenyEstimate.F.PlaceBoundDescent

namespace IsogenyEstimate.F.PlaceBoundDescent

open IsogenyEstimate IsogenyEstimate.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem fr_lam_ne_zero {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have h20 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero h20 (frame_e_one_sub_e_zero_ne_zero_of_charZero fr)

theorem fr_lam_ne_one {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := frame_e_one_sub_e_zero_ne_zero_of_charZero fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem val_eq_one_of_finitePlaceAbs {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.finitePlaceAbs v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem val_lt_one_of_finitePlaceAbs {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.finitePlaceAbs v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem finitePlaceAbs_gam_le_of_descent (hLf : IsogenyEstimate.F.TorsionFieldDescent) (hC1a : IsogenyEstimate.C.C1a) (hFrameMapsToLegendre : IsogenyEstimate.C.FrameMapsToLegendre) (hKernelPolyCoeffInTwoTorsionField : KernelPolyCoeffInTwoTorsionField)
    (hC5 : IsogenyEstimate.C.C5) (hC6b : IsogenyEstimate.C.C6b) (hC6c : IsogenyEstimate.C.C6c) (hV6b : V.V6b) (hVM : IsogenyEstimate.F.VeluCommutesFieldMap)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : Pt W) (hS : Setting W N T) (fr : Frame W) (fr' : Frame W)
    (hfr' : fr' ∈ ({fr, fr.swapZeroOneFrame, fr.swapOneTwoFrame} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (TwoTorsionField W))) (h2N : Core.finitePlaceAbs v (2 * (N : TwoTorsionField W)) = 1)
    (hlam : Core.finitePlaceAbs v fr'.lamInTwoTorsionField < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α) ∈ TwoTorsionField W,
      V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α) ≠ 0 ∧
      Core.finitePlaceAbs v (⟨V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α), hγ⟩ : TwoTorsionField W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        hgt (V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α)) ≤ 2 * hgt fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := hLf K W N T hS fr
  obtain ⟨hl, TL, hTLord, hx, hy⟩ := hfr fr' hfr'
  let _ : NumberField (FrameNormalClosure fr T) := hNF
  let ι : TwoTorsionField W →+* FrameNormalClosure fr T :=
    (algebraMap (TwoTorsionField W) (AlgebraicClosure K)).codRestrict (FrameNormalClosure fr T) (fun x => hsub x x.2)
  let _ : Algebra (TwoTorsionField W) (FrameNormalClosure fr T) := ι.toAlgebra
  let φ : FrameNormalClosure fr T →+* AlgebraicClosure K := algebraMap (FrameNormalClosure fr T) (AlgebraicClosure K)
  let ψ : TwoTorsionField W →+* AlgebraicClosure K := algebraMap (TwoTorsionField W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (TwoTorsionField W) (FrameNormalClosure fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (FrameNormalClosure fr T) (ι x)
  have hN : 0 < N := hS.1
  have hadd : ∀ P Q : Pt W, fr'.pt (P + Q) = fr'.pt P + fr'.pt Q := (hFrameMapsToLegendre K W fr').2.1
  let ptH : Pt W →+ (Leg fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.pt hadd
  have hptinj : Function.Injective fr'.pt := (hFrameMapsToLegendre K W fr').2.2.1
  have hordpt : addOrderOf (fr'.pt T) = N := by
    have := addOrderOf_injective ptH hptinj T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := hC1a (FrameNormalClosure fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have hmT : m TL = fr'.pt T := by
    have hordm : addOrderOf (m TL) = N := by rw [addOrderOf_injective m hm TL, hTLord]
    revert hx hy hordm
    rcases TL with _ | ⟨x, y, hxy⟩
    · intro _ _ hordm
      change addOrderOf (m 0) = N at hordm
      change m 0 = fr'.pt T
      rw [map_zero] at hordm ⊢
      have hN1 : N = 1 := by rw [← hordm, addOrderOf_zero]
      rw [hN1] at hordpt
      exact (AddMonoid.addOrderOf_eq_one_iff.mp hordpt).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy hordpt
      rcases fr'.pt T with _ | ⟨x', y', hxy'⟩
      · intro hordpt _ _
        exfalso
        change addOrderOf (0 : (Leg fr'.lam).toAffine.Point) = N at hordpt
        rw [addOrderOf_zero] at hordpt
        rw [← hordpt] at hTLord
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp hTLord)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have hCn : ∀ n, fr'.CyclicSubgroupTorsion N T n = AddSubgroup.zmultiples ((N / n) • m TL) := by
    intro n
    rw [hmT]
    show AddSubgroup.zmultiples (fr'.pt ((N / n) • T)) = _
    rw [show fr'.pt ((N / n) • T) = ptH ((N / n) • T) from rfl, map_nsmul]
    rfl
  have hDn : ∀ n, n ∣ N → ∀ i, ∃ c : TwoTorsionField W, ψ c =
      (KernelXPolynomial (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m TL))).coeff i := by
    intro n hn i
    have := hKernelPolyCoeffInTwoTorsionField K W N T hS fr' n hn i
    rw [hCn n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have hlL : algebraMap (TwoTorsionField W) (FrameNormalClosure fr T) fr'.lamInTwoTorsionField = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.lamInTwoTorsionField ≠ 0 := fun h => fr_lam_ne_zero fr' (congrArg Subtype.val h)
  have h1 : fr'.lamInTwoTorsionField ≠ 1 := fun h => fr_lam_ne_one fr' (congrArg Subtype.val h)
  obtain ⟨α, hαN, γ, hγ0, hψγ, habs, hh⟩ := core_place hC5 hC6b hC6c hV6b hVM φ ψ hψ
    fr'.lamInTwoTorsionField h0 h1 ⟨fr'.lam, hl⟩ hlL N hN TL hTLord m hm hms hDn v
    (val_eq_one_of_finitePlaceAbs v h2N) (val_lt_one_of_finitePlaceAbs v hlam)
  have descentField2 : V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α) = ψ γ := by rw [hCn α, hψγ]; rfl
  have hmem : V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α) ∈ TwoTorsionField W := by rw [descentField2]; exact γ.2
  refine ⟨α, hαN, hmem, ?_, ?_, ?_⟩
  · rw [descentField2]; exact (_root_.map_ne_zero ψ).mpr hγ0
  · have : (⟨V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α), hmem⟩ : TwoTorsionField W) = γ := Subtype.ext descentField2
    rw [this]; exact habs
  · rw [descentField2, IsogenyEstimate.G.htBridge_hb2 (TwoTorsionField W) (AlgebraicClosure K) ψ, ← logHeight_lamInTwoTorsionField]
    exact hh

end

end IsogenyEstimate.F.PlaceBoundDescent

namespace IsogenyEstimate.F

open IsogenyEstimate NumberField IsDedekindDomain

theorem placeBound_of_torsionFieldDescent (hLf : TorsionFieldDescent) (hVM : VeluCommutesFieldMap) : F1a := by
  intro K _ _ W _ N T hS fr fr' hfr' v h2 hl
  obtain ⟨α, hαN, hγ, hγ0, habs, hh⟩ := PlaceBoundDescent.finitePlaceAbs_gam_le_of_descent hLf IsogenyEstimate.C.legendre_fieldMap_injective_addHom IsogenyEstimate.C.frameMapsToLegendre_holds
    IsogenyEstimate.F.kernelPolyCoeffInTwoTorsionField_holds IsogenyEstimate.C.C5_holds IsogenyEstimate.C.C6b_holds IsogenyEstimate.C.C6c_holds IsogenyEstimate.V.gamma_height_bound hVM
    K W N T hS fr fr' hfr' v h2 hl
  exact ⟨α, hαN, hγ0, hγ, habs, hh⟩

theorem legendreRadicalBound_of_placeBound : F1b := by
  intro hF1a _ _ _ _ _ _ _
  refine PlaceBoundDescent.legendreRadicalBound_of_frame_places_bound (PlaceBoundDescent.frame_places_bound_of_placeBound ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, hαN, hγ0, hγ, habs, hh⟩ := hF1a K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, hαN, hγ, hγ0, habs, hh⟩

theorem legendreRadicalBound_of_torsionFieldDescent (hLf : TorsionFieldDescent) (hVM : VeluCommutesFieldMap) : LegendreRadicalBound :=
  PlaceBoundDescent.legendreRadicalBound_of_frame_places_bound (PlaceBoundDescent.frame_places_bound_of_placeBound (fun K _ _ W _ N T hS fr v h2 hl =>
    PlaceBoundDescent.finitePlaceAbs_gam_le_of_descent hLf IsogenyEstimate.C.legendre_fieldMap_injective_addHom IsogenyEstimate.C.frameMapsToLegendre_holds IsogenyEstimate.F.kernelPolyCoeffInTwoTorsionField_holds
      IsogenyEstimate.C.C5_holds IsogenyEstimate.C.C6b_holds IsogenyEstimate.C.C6c_holds IsogenyEstimate.V.gamma_height_bound hVM
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end IsogenyEstimate.F
