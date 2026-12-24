/- Reading edition
Uses digit injectivity to establish nondegeneracy for a negative lift and its translated
pair, and bounds the exceptional set for integer-lift subtraction by τ/8.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.D.DominatedProfileSignedShiftStability
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.ZeroEstimates.M.ModularDigitCarryEstimates
public import P.ZeroEstimates.S.ShearPerturbationConeNormBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.PerturbationTransfer
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem digits_eq_of_combined_eq {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem upper_companion_val_cast (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (Y : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.galoisConjugateBasis 1).repr (lift2 (E.w.galoisConjugateBasis 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [repr_integerLift]
  exact Int.cast_natCast _

theorem error_mul_T_sq_le_inv_pow (k : ℕ) : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
  refine ⟨k + 2, fun E hE => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_T]
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hZLeT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hTPowLeTPow : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hcR
  have hTPos : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 := by
        gcongr
        exact he.trans (inv_anti₀ (by positivity) hTPowLeTPow)
    _ = (E.sc.T ^ k)⁻¹ := by
        rw [pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZLeT k)

theorem nondegenerate_translated_neg_lift_pair (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (hReEq4 : r ≤ e)
    (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (hU : Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    Uniform2 (pair2 (E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.addLiftedResidues X Y)) (E.addLiftedResidues X Y)) := by
  have hPowRNeZero : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hReEq4]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hReEq4
  have hPowRDvdProduct : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right hdvd _
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  let g' : ZMod (E.P ^ e * E.Υ ^ 2) →+* ZMod (E.P ^ r) := ZMod.castHom hPowRDvdProduct (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let reduceCoords : ResidueVector E.w.D (E.P ^ e) →+ ResidueVector E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have hCopySumMapSurjective : Function.Surjective reduceCoords := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let productMap : ((ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → ResidueVector E.w.D (E.P ^ e))) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)).prod
      (((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _))
  have hMapSurjective : Function.Surjective productMap := by
    rintro ⟨x, y, h⟩
    exact ⟨((x, y, 0, 0), h), by simp [productMap]⟩
  have h0 := Uniform2.comp hU (uniform_fibers_surjective_add_hom productMap hMapSurjective)
  let ψ : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    fun q => (fun j => q.1 j + (((q.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)), q.2.1, q.2.2)
  have hψ : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ he
    simp only [ψ, Prod.mk.injEq] at he
    obtain ⟨hx, rfl, rfl⟩ := he
    have : x = x' := funext fun j => add_right_cancel (congrFun hx j)
    subst this
    rfl
  have h1 := Uniform2.comp h0 (uniform_fibers_equiv (Equiv.ofBijective ψ hψ))
  let f2 : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →+
      ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (AddMonoidHom.id _).prodMap (reduceCoords.prodMap (AddMonoidHom.id _))
  have hf2 : Function.Surjective f2 := by
    rintro ⟨x, y, h⟩
    obtain ⟨y', hy'⟩ := hCopySumMapSurjective y
    exact ⟨(x, y', h), by simp [f2, hy']⟩
  have h2 := Uniform2.comp h1 (uniform_fibers_surjective_add_hom f2 hf2)
  let φ : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) := fun q =>
    (fun j => (((q.2.1 j - g' (q.1 j)).val + E.P ^ r * (q.2.2 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.1)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, z, h⟩ ⟨u', z', h'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨hw, rfl⟩ := he
      have key : ∀ j, z j - g' (u j) = z' j - g' (u j) ∧ h j = h' j := fun j =>
        digits_eq_of_combined_eq hN (add_right_cancel (congrFun hw j))
      have hz : z = z' := funext fun j => sub_left_inj.mp (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h3 := Uniform2.comp h2 (uniform_fibers_equiv (Equiv.ofBijective φ hφ))
  convert h3 using 1
  funext ω
  refine Prod.ext ?_ rfl
  funext j
  show (((E.upper_companion r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j) - g' (X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)))).val + E.P ^ r * (H' ω j).val : ℕ) :
        ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  congr 4
  rw [upper_companion_val_cast, map_add, map_natCast]
  simp only [g, g', ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [show (((-X ω j).val : ℕ) : ZMod (E.P ^ r)) = ZMod.cast (-X ω j) from (ZMod.cast_eq_val _).symm,
    ZMod.cast_neg hPowRDvdProduct, ZMod.cast_eq_val]
  ring

theorem nondegenerate_neg_lift (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (hReEq4 : r ≤ e)
    (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (hU : Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    Uniform2 (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) := by
  have : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hdvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hReEq4) _
  let f : ((ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → ResidueVector E.w.D (E.P ^ e))) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (-((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    exact ⟨((-y, 0, 0, 0), v), by simp [f]⟩
  have hu := Uniform2.comp hU (uniform_fibers_surjective_add_hom f hf)
  have hNegPairNondegenerate : Uniform2 (pair2 (fun ω j => -X ω j) H') := by
    convert hu using 1
    funext ω
    rfl
  have hp := ModulusAssembly.nondegenerate_pair_reduce_left2 E r hdvd _ H' hNegPairNondegenerate
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      Uniform2 (fun o (j : E.w.D) => ((((E.upper_companion r (fun ω j => -X ω j) o j).val + E.P ^ r * (H' o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (RealizationSystem.liftWithHigh (E.upper_companion r (fun ω j => -X ω j)) H' hp).1
  exact key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hReEq4])

theorem integer_lift_sub_exception_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ (e : ℕ) (W : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4))
    (U : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)), Uniform2 W →
    prob (fun o => E.w.galoisIntegerLift 1 W o ≠ E.w.galoisIntegerLift 1 (E.addLiftedResidues W U) o + (-1) * E.w.galoisIntegerLift 1 U o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e W U hW => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hQ : E.P ^ e * E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneLeUpsilon (by norm_num))
  have hUpsilonPowSplit : E.P ^ e * E.Υ ^ 4 = E.P ^ e * E.Υ ^ 2 * E.Υ ^ 2 := by ring
  have himp : ∀ o, E.w.galoisIntegerLift 1 W o ≠ E.w.galoisIntegerLift 1 (E.addLiftedResidues W U) o + (-1) * E.w.galoisIntegerLift 1 U o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have hSumValEq : ∀ j, (E.addLiftedResidues W U o j).val = (W o j).val + (U o j).val := by
      intro j
      have h1 := hno j (Finset.mem_univ _)
      have h2 := ZMod.val_lt (U o j)
      simp only [ZeroDensityData2.addLiftedResidues]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (U o j).val < E.P ^ e * E.Υ ^ 4),
        Nat.mod_eq_of_lt (by omega)]
    simp only [Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, hSumValEq, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (ZeroEstimates.FrameShift.prob_mono10 himp).trans ?_
  refine (ZeroEstimates.Field.PairEstimates2.prob_exists_finset_le_sum _ _).trans ?_
  have hj : ∀ j, prob (fun o => E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val) ≤
      ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) := by
    intro j
    have hWCoordNondegenerate : Uniform2 (fun o => W o j) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 4)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have := Uniform2.comp hW (uniform_fibers_surjective_add_hom _ hs)
      convert this using 1
      funext o
      rfl
    have := ZeroEstimates.FrameShift.prob_le_val_le hWCoordNondegenerate (E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2)
    rwa [Nat.sub_sub_self hQ] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.width_params_exist.1
  obtain ⟨-, -, hTPowLeBeta, hBetaAux, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hc1 : 1 ≤ E.depth6 := le_trans (by norm_num) hcR
  have hTLeBeta : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) hTPowLeBeta
  have hBetaPos : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hBetaAux
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    simp only [ZeroDensityData2.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.primeBound
    have hPowLe := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have hZLeT2 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have hModulusPos : (0 : ℝ) < ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : 0 < E.P ^ e * E.Υ ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hUpsilonPos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast hOneLeUpsilon
  have hModulusRatioEq : ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    have hc : ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 := by
      rw [hUpsilonPowSplit]
      push_cast
      ring
    rw [hc]
    field_simp
  rw [hModulusRatioEq]
  have hOneLeBetaMulT : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hBetaTFourthLeUpsilonSq : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hOneLeTauMulBeta : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (1 / (E.Υ : ℝ) ^ 2) ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) hBetaTFourthLeUpsilonSq
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hOneLeTauMulBeta (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

end ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.PerturbationTransfer

end
