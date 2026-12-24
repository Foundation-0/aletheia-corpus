/- Reading edition
Proves an integer lift identity when coordinate sums stay below the modulus and bounds the
exceptional disagreement by τ divided by eight.
-/

module

public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.L.LiftedMatrixPairNondegeneracy
public import P.ZeroEstimates.M.ModularDigitCarryEstimates
public import P.Zeta.M.ModularBoundaryAndQuotientBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MatrixLiftCarryBounds

namespace NoCarryIdentity

theorem card_mul_pow_div_upsilon_le (E : ZeroDensityData2 L) {κ : ℕ} (hWithinBounds4 : E.withinBounds (κ + 2)) :
    (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) ≤ E.sc.τ / 8 := by
  have hcR : κ + 2 ≤ E.depth6 := hWithinBounds4.1
  have hZT : E.Z ^ (κ + 2) ≤ E.sc.T := hWithinBounds4.2.1
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hW := E.width_params_exist.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) hW.2.2.1
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hBetaTSqLeLo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo :=
    (pow_le_pow_right₀ hOneLeBetaT (by omega : 2 ≤ E.depth6)).trans hW.2.2.2.1
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [ZeroDensityData2.Υ, Nat.cast_pow]; exact E.hLoLower
  have hBetaTFourthLeUpsilon : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) := by
    have h1 : ((E.g.β * E.sc.T) ^ 2) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hBetaTSqLeLo 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ _ := h1.trans hLoSqLeUpsilon
  have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hBetaPos : 0 < E.g.β := by linarith
  have hUpsilonPos2 : (0 : ℝ) < E.Υ := lt_of_lt_of_le (by positivity) hBetaTFourthLeUpsilon
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.primeBound) _
    exact_mod_cast (h1.le.trans h2)
  have hZLeT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hOneLeZ (by omega : κ + 2 ≠ 0)).trans hZT
  have hCardDLeT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZLeT
  have hZPowKappaLeT : E.Z ^ κ ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ (by omega : κ ≤ κ + 2)).trans hZT
  have hEightLeT : (8 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_T]
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ κ := by positivity
  have key : 8 * ((Fintype.card E.w.D : ℝ) * E.Z ^ κ) ≤ E.sc.τ * E.Υ := by
    have a1 : (Fintype.card E.w.D : ℝ) * E.Z ^ κ ≤ E.sc.T * E.sc.T := mul_le_mul hCardDLeT hZPowKappaLeT hZPowNonneg (by linarith)
    have a2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.Υ :=
      mul_le_mul hInvBetaLeTau hBetaTFourthLeUpsilon (by positivity) (le_trans (by positivity) hInvBetaLeTau)
    have a3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by field_simp
    have hOneLeBetaCube : (1 : ℝ) ≤ E.g.β ^ 3 := one_le_pow₀ hβ
    have hTFourthLeScaled : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) hOneLeBetaCube
    have hEightMulTTLeTFourth : 8 * (E.sc.T * E.sc.T) ≤ E.sc.T ^ 4 := by
      have t2 : (64 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
      have hSqBoundMulTSq := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ E.sc.T ^ 2)
      have hTFourthEqSqMulSq : E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 := by ring
      have hTMulTEqSq : E.sc.T * E.sc.T = E.sc.T ^ 2 := by ring
      rw [hTFourthEqSqMulSq, hTMulTEqSq]
      nlinarith
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ hUpsilonPos2 (by norm_num)]
  nlinarith

theorem integer_lift_matrix_add_of_no_carry (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)
    (hqBound4 : ∀ i j, G i j = 0 ∨ G i j = 1) {copyCount3 : ι → ℕ} [∀ i, NeZero (copyCount3 i)]
    (Y : ι → SampleDomain → ResidueVector E.w.D E.top) (X' : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (i : ι) (ω : SampleDomain)
    (h : ∀ c, (Y i ω c).val + ∑ l, copyCount3 l < E.top) :
    E.w.galoisIntegerLift 1 (Moduli.shiftByMatrix E G Y X' i) ω =
      1 * E.w.galoisIntegerLift 1 (Y i) ω + ∑ l, (G i l : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (X' l ω) := by
  have hIntValEq : ∀ c, ((Moduli.shiftByMatrix E G Y X' i ω c).val : ℤ) =
      ((Y i ω c).val : ℤ) + ∑ l, G i l * ((X' l ω c).val : ℤ) := by
    intro c
    have hle : ∑ l, (G i l).toNat * (X' l ω c).val ≤ ∑ l, copyCount3 l := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases hqBound4 i l with hg | hg
      · simp [hg]
      · simp only [hg, Int.toNat_one, one_mul]
        exact (ZMod.val_lt _).le
    have hn : (Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val < E.top := by
      have := h c
      omega
    have hs : Moduli.shiftByMatrix E G Y X' i ω c =
        (((Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val : ℕ) : ZMod E.top) := by
      unfold Moduli.shiftByMatrix
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases hqBound4 i l with hg | hg <;> simp [hg]
    rw [hs, ZMod.val_natCast_of_lt hn]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hqBound4 i l with hg | hg <;> simp [hg]
  simp only [ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, hIntValEq, add_smul, Finset.sum_add_distrib, one_mul,
    Finset.sum_smul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, zsmul_eq_mul]

end NoCarryIdentity

theorem matrix_lift_disagreement_le : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (copyCount3 multiplicity2 : ι → ℕ) [∀ i, NeZero (copyCount3 i)]
      [∀ i, NeZero (multiplicity2 i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i))
      (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ copyCount3 i) → (∀ i, E.P ^ r ∣ multiplicity2 i) → (∀ i, multiplicity2 i * E.Υ ≤ copyCount3 i) → (∀ i, copyCount3 i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      ∀ i, prob (fun o => E.w.galoisIntegerLift 1 (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H)
          (fun l => Moduli.subCastVal (X l) (D l)) i) o ≠
          1 * E.w.galoisIntegerLift 1 (Moduli.hGApprox E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (Moduli.subCastVal (X l) (D l) o)) ≤ E.sc.τ / 8 := by
  intro κ
  refine ⟨κ + 2, ?_⟩
  intro E hE ι _ _ r G copyCount3 multiplicity2 _ _ X D H hcard hr hqBound4 hDetAux hRestriction hPD hqAux8 hqX hU i
  classical
  have hEAux := NoCarryIdentity.card_mul_pow_div_upsilon_le E hE
  have hFamilyAux := LiftedPairNondegeneracy.nondegenerate_lifted_difference_pair E r G copyCount3 multiplicity2 X D H hr hDetAux hPD hU
  have hL : Uniform2 (fun ω i => Moduli.hGApprox E G r D H i ω) := (nondegenerate_pair_iff.1 hFamilyAux).1
  have hNondegenerateAtI : Uniform2 (Moduli.hGApprox E G r D H i) :=
    ((nondegenerate_family_iff (E := fun i ω => Moduli.hGApprox E G r D H i ω)).1 hL).1 i
  have hLc : ∀ c : E.w.D, Uniform2 (fun ω => Moduli.hGApprox E G r D H i ω c) := fun c =>
    ((nondegenerate_family_iff (E := fun c ω => Moduli.hGApprox E G r D H i ω c)).1 hNondegenerateAtI).1 c
  set K : ℕ := ∑ l, copyCount3 l with hKEqSum
  have hPointwiseCondition : ∀ ω, (E.w.galoisIntegerLift 1 (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H)
      (fun l => Moduli.subCastVal (X l) (D l)) i) ω ≠
        1 * E.w.galoisIntegerLift 1 (Moduli.hGApprox E G r D H i) ω +
          ∑ l, (G i l : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (Moduli.subCastVal (X l) (D l) ω)) →
      ∃ c : E.w.D, E.top - K ≤ (Moduli.hGApprox E G r D H i ω c).val := by
    intro ω hOmega
    by_contra hno
    push_neg at hno
    apply hOmega
    refine NoCarryIdentity.integer_lift_matrix_add_of_no_carry E G hqBound4 (Moduli.hGApprox E G r D H) (fun l => Moduli.subCastVal (X l) (D l)) i ω
      fun c => ?_
    have := hno c
    omega
  have htop : (0 : ℝ) < E.top := by
    have : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hUpsilonPos2 : (0 : ℝ) < E.Υ := by
    have : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hKDivTopLe : (K : ℝ) / E.top ≤ E.Z ^ κ / E.Υ := by
    have h1 : (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := by
      have h2 : ∀ l, (copyCount3 l : ℝ) * E.Υ ≤ E.top := fun l => by exact_mod_cast hqX l
      calc (K : ℝ) * E.Υ = ∑ l, (copyCount3 l : ℝ) * E.Υ := by rw [hKEqSum]; push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ _l : ι, (E.top : ℝ) := Finset.sum_le_sum fun l _ => h2 l
        _ = Fintype.card ι * E.top := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ htop hUpsilonPos2]
    calc (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := h1
      _ ≤ E.Z ^ κ * E.top := mul_le_mul_of_nonneg_right hcard htop.le
  calc _ ≤ prob (fun ω => ∃ c : E.w.D, E.top - K ≤ (Moduli.hGApprox E G r D H i ω c).val) :=
        FiniteProbability.prob_mono hPointwiseCondition
    _ ≤ ∑ c : E.w.D, prob (fun ω => E.top - K ≤ (Moduli.hGApprox E G r D H i ω c).val) :=
        ZetaTheory.GridApproximation.ModularBoundaryEstimates.measure_finset_exists_le_sum _
    _ ≤ ∑ _c : E.w.D, (K : ℝ) / E.top := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (ZeroEstimates.FrameShift.prob_le_val_le (hLc c) _).trans ?_
        refine div_le_div_of_nonneg_right ?_ htop.le
        exact_mod_cast (by omega : E.top - (E.top - K) ≤ K)
    _ = (Fintype.card E.w.D : ℝ) * ((K : ℝ) / E.top) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) :=
        mul_le_mul_of_nonneg_left hKDivTopLe (Nat.cast_nonneg _)
    _ ≤ E.sc.τ / 8 := hEAux

end MatrixLiftCarryBounds

end ZetaTheory.ZeroDensityData2

end
