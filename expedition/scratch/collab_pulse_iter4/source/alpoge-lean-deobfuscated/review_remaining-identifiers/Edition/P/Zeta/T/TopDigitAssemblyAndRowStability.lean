/- Reading edition
Proves that assembling low and high digits preserves nondegeneracy, computes the integer
lift, and derives row approximation and stabilizer invariance for assembled copies.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.G.GatheredPointLiftStability
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ExistenceBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dualCore_lt_two_pow {P r K a b : ℕ} (hP : 0 < P) (hr : r ≤ K) (ha : a < P ^ r) (hb : b < P ^ (K - r)) :
    a + P ^ r * b < P ^ K := by
  have hpos : 0 < P ^ r := pow_pos hP r
  calc a + P ^ r * b < P ^ r + P ^ r * b := by omega
    _ = P ^ r * (b + 1) := by ring
    _ ≤ P ^ r * P ^ (K - r) := Nat.mul_le_mul_left _ hb
    _ = P ^ K := by rw [← pow_add, Nat.add_sub_cancel' hr]

theorem exponent_le_ceil_pow_five (E : ZeroDensityData2 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZCubeLeFifth : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  exact_mod_cast (hr.trans hZCubeLeFifth).trans (Nat.le_ceil _)

theorem upper_companion_self (E : ZeroDensityData2 L) (r : ℕ) (X : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (o : SampleDomain) : E.upper_companion r X o = X o :=
  coordReduce_integerLift (E.w.galoisConjugateBasis 1) (X o)

theorem assemble_digits_eq (E : ZeroDensityData2 L) (r : ℕ) {q'' : ℕ} (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r))
    (H : SampleDomain → ResidueVector E.w.D q'') (N : ℕ) :
    E.liftWithHighMod r Ê H N = fun ω j => (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N) := by
  funext ω j
  simp only [ZeroDensityData2.liftWithHighMod, upper_companion_self]

def combineDigits (E : ZeroDensityData2 L) (r : ℕ) : ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.complementModulus r) → ResidueVector E.w.D E.top :=
  fun x j => (((x.1 j).val + E.P ^ r * (x.2 j).val : ℕ) : ZMod E.top)

theorem assembled_value_lt_top (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (a : ZMod (E.P ^ r)) (b : ZMod (E.complementModulus r)) :
    a.val + E.P ^ r * b.val < E.top :=
  dualCore_lt_two_pow E.p.1.P.prop.pos hr a.val_lt b.val_lt

theorem combine_digits_bijective (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) :
    Function.Bijective (combineDigits E r) := by
  have hpos : 0 < E.P ^ r := pow_pos E.p.1.P.prop.pos r
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have key : ∀ j, (x j).val = (x' j).val ∧ (y j).val = (y' j).val := by
      intro j
      have h1 := congrArg ZMod.val (congrFun hxy j)
      simp only [combineDigits] at h1
      rw [ZMod.val_cast_of_lt (assembled_value_lt_top E hr _ _), ZMod.val_cast_of_lt (assembled_value_lt_top E hr _ _)] at h1
      have hm := congrArg (· % E.P ^ r) h1
      have hd := congrArg (· / E.P ^ r) h1
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (x j).val_lt, Nat.mod_eq_of_lt (x' j).val_lt,
        Nat.div_eq_of_lt (x j).val_lt, Nat.div_eq_of_lt (x' j).val_lt, zero_add] at hm hd
      exact ⟨hm, hd⟩
    refine Prod.ext (funext fun j => ZMod.val_injective _ (key j).1) (funext fun j => ZMod.val_injective _ (key j).2)
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    simp only [ResidueVector, Nat.card_prod, Nat.card_fun, Nat.card_zmod, ZeroDensityData2.complementModulus, ZeroDensityData2.top]
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hr]

theorem nondegenerate_assemble_top (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) {Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)}
    {H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)} (h : Uniform2 (fun ω => (Ê ω, H ω))) : Uniform2 (E.liftWithHighMod r Ê H E.top) := by
  have h1 := Locality.nondegenerate_comp_equiv h (Equiv.ofBijective _ (combine_digits_bijective E hr))
  rw [assemble_digits_eq]
  exact h1

theorem galois_integer_lift_assemble_top (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r))
    (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (o : SampleDomain) :
    E.w.galoisIntegerLift 1 (E.liftWithHighMod r Ê H E.top) o = E.w.galoisIntegerLift 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H o := by
  rw [assemble_digits_eq]
  show ZeroEstimates.Field.lift2 _ _ = ZeroEstimates.Field.lift2 _ _ + _ * ZeroEstimates.Field.lift2 _ _
  simp only [ZeroEstimates.Field.lift2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_cast_of_lt (assembled_value_lt_top E hr _ _)]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem dist_rows_le_of_lift_agreement : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r))
      (A : SampleDomain → ResidueVector E.w.D E.top), E.SizeParams m a E.top → (r : ℝ) ≤ E.Z ^ 3 →
      Uniform2 (fun ω => (Ê ω, H ω)) → Uniform2 A →
      prob (fun ω => E.w.galoisIntegerLift 1 A ω ≠ E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H ω) ≤ E.sc.τ / 4 →
      dist (E.restrictedGather a E.top A) (E.restrictedGather a E.top (E.liftWithHighMod r Ê H E.top)) ≤ (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m r a Ê H A hConstantCase2 hr hDetNondeg hA hpr
  have hBase40 := exponent_le_ceil_pow_five E hr
  have hX' := nondegenerate_assemble_top E hBase40 hDetNondeg
  have ha : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hConstantCase2.1, hConstantCase2.2.1, E.g, E.width_params_exist, E.hAdmit, hConstantCase2.2.2.2.1⟩
  have hq : IsAdmissibleExtension E.w E.sc m E.top := hConstantCase2.2.2.2.2
  have hc : 1 ≤ E.depth6 := le_trans (by norm_num) hE.1
  have hMismatchLeHalfTau : prob (fun o => E.w.galoisIntegerLift 1 A o ≠ E.w.galoisIntegerLift 1 (E.liftWithHighMod r Ê H E.top) o) ≤ E.sc.τ / 2 := by
    rw [Locality.prob_congr (B := fun o => E.w.galoisIntegerLift 1 A o ≠ E.w.galoisIntegerLift 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) *
      E.w.galoisIntegerLift 1 H o) fun o => by rw [galois_integer_lift_assemble_top E hBase40]]
    linarith [E.sc.tauPos]
  have hd := ZetaTheory.RealizationSystem.dist_gather_le_of_lifts_close E.ℛ hc ha hq hq hA hX' hMismatchLeHalfTau
  have hT : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have he : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ :=
    E.width_params_exist.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hE.1))
  calc dist (E.restrictedGather a E.top A) (E.restrictedGather a E.top (E.liftWithHighMod r Ê H E.top))
      ≤ dist (E.ℛ.evalOrZero a E.top A) (E.ℛ.evalOrZero a E.top (E.liftWithHighMod r Ê H E.top)) := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _
    _ ≤ E.sc.e * E.sc.T ^ 2 := hd
    _ ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E.sc.T ^ 2)⁻¹ := by field_simp

theorem fixed_box : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H₁ H₂ : SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      E.SizeParams m a E.top → (r : ℝ) ≤ E.Z ^ 3 → Uniform2 (fun ω => (Ê ω, H₁ ω, H₂ ω)) →
      Invariant2 (fun ω => (Ê ω, H₁ ω, H₂ ω))
        (E.restrictedGather a E.top (E.liftWithHighMod r Ê H₁ E.top) ⊞₂ E.restrictedGather a E.top (E.liftWithHighMod r Ê H₂ E.top)) := by
  refine ⟨1, ?_⟩
  intro E _ m r a Ê H₁ H₂ hConstantCase2 hr hU g hg
  have hBase40 := exponent_le_ceil_pow_five E hr
  have ha : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hConstantCase2.1, hConstantCase2.2.1, E.g, E.width_params_exist, E.hAdmit, hConstantCase2.2.2.2.1⟩
  have hq : IsAdmissibleExtension E.w E.sc m E.top := hConstantCase2.2.2.2.2
  obtain ⟨hEHatNondegenerate, hH, hI⟩ := (nondegenerate_pair_iff (E := Ê) (E' := pair2 H₁ H₂)).mp hU
  have hDetNondeg : ∀ {H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)}, determinedBy H (pair2 H₁ H₂) → Uniform2 H →
      Uniform2 (fun ω => (Ê ω, H ω)) := fun hf hu =>
    (nondegenerate_pair_iff (E := Ê)).mpr ⟨hEHatNondegenerate, hu, hI.mono (Locality.factors_through_self Ê) hf⟩
  have hX₁ := nondegenerate_assemble_top E hBase40 (hDetNondeg (Locality.fst_factors_through_pair H₁ H₂) (Locality.nondegenerate_fst_of_pair hH))
  have hX₂ := nondegenerate_assemble_top E hBase40 (hDetNondeg (Locality.snd_factors_through_pair H₁ H₂) (Locality.nondegenerate_snd_of_pair hH))
  have hcomp : ∀ ω, Ê (g.1.symm ω) = Ê ω ∧ H₁ (g.1.symm ω) = H₁ ω ∧ H₂ (g.1.symm ω) = H₂ ω := by
    intro ω
    have h1 := congrFun hg ω
    simp only [rename2, Function.comp_apply, Prod.mk.injEq] at h1
    exact h1
  have hOfInvariant : ∀ {H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)}, (∀ ω, H (g.1.symm ω) = H ω) →
      rename2 g (E.liftWithHighMod r Ê H E.top) = E.liftWithHighMod r Ê H E.top := by
    intro H hHInvariant
    rw [assemble_digits_eq]
    funext ω
    simp only [rename2, Function.comp_apply]
    rw [(hcomp ω).1, hHInvariant ω]
  have hf₁ := E.ℛ.fix (E.liftWithHighMod r Ê H₁ E.top) ha hq hX₁ g (hOfInvariant fun ω => (hcomp ω).2.1)
  have hf₂ := E.ℛ.fix (E.liftWithHighMod r Ê H₂ E.top) ha hq hX₂ g (hOfInvariant fun ω => (hcomp ω).2.2)
  show g • (E.S.reduce2 _ ⊞₂ E.S.reduce2 _) = E.S.reduce2 _ ⊞₂ E.S.reduce2 _
  rw [smul_box2, ← ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming E.S g, ← ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming E.S g, hf₁, hf₂]

end ZetaTheory.ZeroDensityData2.ExistenceBounds

end
