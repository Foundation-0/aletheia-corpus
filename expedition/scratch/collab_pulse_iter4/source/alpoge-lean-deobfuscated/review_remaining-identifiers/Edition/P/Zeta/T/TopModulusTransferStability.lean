/- Reading edition
Proves reduction nondegeneracy and extension admissibility at the top modulus, then bounds
the distance between transferred gathers of two top-modulus variables whose prime-power
reductions agree outside small measure.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.G.GatheredPointLiftStability
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.LiftToTopModulus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_apply_eq_int_cast2 (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, Quantitative2.Setup2.galoisIntegerLift, repr_integerLift]

theorem nondegenerate_pair_reduce_top (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : SampleDomain → ResidueVector E.w.D E.top) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 (pair2 Y H)) :
    Uniform2 (pair2 (E.upper_companion r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let copySumMap : ResidueVector E.w.D E.top →+ ResidueVector E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have hCopySumMapSurjective : Function.Surjective copySumMap := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : ResidueVector E.w.D E.top × ResidueVector E.w.D (E.complementModulus r) →+ ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.complementModulus r) :=
    copySumMap.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := hCopySumMapSurjective y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := Uniform2.comp h (uniform_fibers_surjective_add_hom f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.upper_companion r Y o j = ZMod.cast (Y o j)
  rw [reduction_apply_eq_int_cast2, ZMod.cast_eq_val, Int.cast_natCast]

theorem nondegenerate_replace_high_digits (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : SampleDomain → ResidueVector E.w.D E.top) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 (pair2 Y H)) :
    Uniform2 (E.liftWithHigh r Y H) := by
  have hp := nondegenerate_pair_reduce_top E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.complementModulus r = N →
      Uniform2 (fun o (j : E.w.D) => ((((E.upper_companion r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (RealizationSystem.liftWithHigh (E.upper_companion r Y) H hp).1
  exact key E.top (by simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem isAdmissibleExtension_top (E : ZeroDensityData2 L) (hE : E.withinBounds 7) {m r : ℕ} (hs : E.AdmissibleModulus m r E.top) : IsAdmissibleExtension E.w E.sc m E.top := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeT10 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hW := E.width_params_exist.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT10) hW.2.2.1
  have hlo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ hOneLeT10)) hW.2.2.2.1
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [ZeroDensityData2.Υ, Nat.cast_pow]; exact E.hLoLower
  have hOneLeUpsilonCast : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hLoLeUpsilonSq : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ hlo (by norm_num)
    have a2 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ hOneLeUpsilonCast (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · exact (mul_le_mul_of_nonneg_left hLoLeUpsilonSq hY).trans hs.1
    · have : E.sc.Y ^ m * E.sc.lo ≤ 0 := by nlinarith
      exact this.trans (Nat.cast_nonneg _)
  · have hPPowCardLeZ : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hPPowCardLeZ
    have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [ZeroDensityData2.top, Nat.cast_pow, Real.log_pow]
    have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hOneLeZ (by norm_num)
    have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.hundred_le]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans hLogZLe) (by positivity) (by positivity)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hE.2.1

theorem top_modulus_transfer_dist_le : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.AdmissibleModulus m r E.top → ∀ δ : ℝ, E.highDigitStable m r δ a → ∀ (Y Y' : SampleDomain → ResidueVector E.w.D E.top), Uniform2 Y → Uniform2 Y' →
        prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r Y' o) ≤ E.sc.τ / 4 →
        dist (E.restrictedGather a E.top Y) (E.restrictedGather a E.top Y') ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 7, ?_⟩
  intro E hE m r a hm hRCondition hmn ha hr hs δ hT Y Y' hY hY' hres
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeT10 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hrLeCeilZFifth : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have hZCubeLeFifth : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    exact_mod_cast hr.trans (hZCubeLeFifth.trans (Nat.le_ceil _))
  obtain ⟨H, hH, hind⟩ := RealizationSystem.exists_nondegenerate_indep_family (fun i : Fin 2 => ![Y, Y'] i)
    (fun i => by fin_cases i; exacts [hY.1, hY'.1]) (ResidueVector E.w.D (E.complementModulus r))
  have hEachYFromPair : ∀ i : Fin 2, determinedBy (![Y, Y'] i) (fun o (i' : Fin 2) => ![Y, Y'] i' o) :=
    fun i ω ω' h => congrFun h i
  have hYHPairNondegenerate : Uniform2 (pair2 Y H) := TowerApproximation.nondegenerate_pair_linear_forms hY hH (Indep.mono hind (hEachYFromPair 0) (TowerApproximation.factors_through_self H))
  have hNondegYPrimePair : Uniform2 (pair2 Y' H) :=
    TowerApproximation.nondegenerate_pair_linear_forms hY' hH (Indep.mono hind (hEachYFromPair 1) (TowerApproximation.factors_through_self H))
  have h1 := hT hs Y H hYHPairNondegenerate
  have h2 := hT hs Y' H hNondegYPrimePair
  have hU := nondegenerate_replace_high_digits E r hrLeCeilZFifth Y H hYHPairNondegenerate
  have hU' := nondegenerate_replace_high_digits E r hrLeCeilZFifth Y' H hNondegYPrimePair
  have hsub : prob (fun o => E.w.galoisIntegerLift 1 (E.liftWithHigh r Y H) o ≠ E.w.galoisIntegerLift 1 (E.liftWithHigh r Y' H) o) ≤
      prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r Y' o) :=
    TowerApproximation.prob_mono (fun o hOutputsNe heq => hOutputsNe (by
      have hx : E.liftWithHigh r Y H o = E.liftWithHigh r Y' H o := by
        funext j
        show ((((E.upper_companion r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top) =
          ((((E.upper_companion r Y' o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top)
        rw [heq]
      show lift2 (E.w.galoisConjugateBasis 1) (E.liftWithHigh r Y H o) = lift2 (E.w.galoisConjugateBasis 1) (E.liftWithHigh r Y' H o)
      rw [hx]))
  have hMismatchLeHalfTau : prob (fun o => E.w.galoisIntegerLift 1 (E.liftWithHigh r Y H) o ≠ E.w.galoisIntegerLift 1 (E.liftWithHigh r Y' H) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.tauPos]
  have hAdmissible : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hm, hmn, E.g, E.width_params_exist, E.hAdmit, ha⟩
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hadm := isAdmissibleExtension_top E (hE.mono (by omega)) hs
  have hPairEstimate := E.ℛ.dist_gather_le_of_lifts_close hc1 hAdmissible hadm hadm hU hU' hMismatchLeHalfTau
  have he : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hcR : k + 2 ≤ E.depth6 := le_trans (by omega) hE.1
    have hScaleTPos : 0 < E.sc.T := by linarith
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT10 hcR)) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hZT k)
  have hmid : dist (E.restrictedGather a E.top (E.liftWithHigh r Y H)) (E.restrictedGather a E.top (E.liftWithHigh r Y' H)) ≤ E.sc.e * E.sc.T ^ 2 :=
    (E.S.res.reduceFiltration_dist_le _ _).trans hPairEstimate
  calc dist (E.restrictedGather a E.top Y) (E.restrictedGather a E.top Y')
      ≤ dist (E.restrictedGather a E.top Y) (E.restrictedGather a E.top (E.liftWithHigh r Y H)) +
          dist (E.restrictedGather a E.top (E.liftWithHigh r Y H)) (E.restrictedGather a E.top (E.liftWithHigh r Y' H)) +
          dist (E.restrictedGather a E.top (E.liftWithHigh r Y' H)) (E.restrictedGather a E.top Y') := dist_triangle4 _ _ _ _
    _ ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
        rw [dist_comm (E.restrictedGather a E.top (E.liftWithHigh r Y' H))]
        linarith

end ZetaTheory.ZeroDensityData2.LiftToTopModulus

end
