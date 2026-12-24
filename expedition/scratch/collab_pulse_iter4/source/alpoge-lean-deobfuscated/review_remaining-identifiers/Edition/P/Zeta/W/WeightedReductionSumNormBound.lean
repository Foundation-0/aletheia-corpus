/- Reading edition
Combines modulus-admissibility entropy bounds and inverse-power error estimates to prove
an asymptotic norm-squared upper bound for a weighted reduction sum at an admissible
modulus.
-/

module

public import P.Zeta.W.WeightedTruncSumComparison
public import P.Zeta.R.ResidueRoundingApproximation
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.G.GridGlueAndEntropyErrorEstimates
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduce_eq_cast_val (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) :
    E.upper_companion r X o = fun c => (((X o c).val : ℤ) : ZMod (E.P ^ r)) := by
  funext c
  simp only [ZeroDensityData2.upper_companion, ZeroEstimates.Field.coordReduce, Quantitative2.Setup2.galoisIntegerLift]
  rw [Quantitative2.Setup2.repr_integerLift2 E.w]

theorem measure_mono8 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

theorem pow_two_mul_le_of_admissible (E : ZeroDensityData2 L) {m r q : ℕ} (hq : E.IsAdmissibleModulus3 m (2 * r) q) : E.P ^ (2 * r) ≤ q := by
  have h1 := hq.2.1
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
  exact_mod_cast (Nat.le_mul_of_pos_right _ h3).trans (by exact_mod_cast h1)

theorem basis_log_pow_two_mul_le_T (E : ZeroDensityData2 L) {m r q : ℕ} (hAdmissible41 : IsAdmissibleExtension E.w E.sc m q) (hq : E.IsAdmissibleModulus3 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((2 * r : ℕ) * Real.log (E.P : ℝ)) ≤ E.sc.T := by
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
  have h1 : ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ q := by exact_mod_cast pow_two_mul_le_of_admissible E hq
  have h2 : Real.log ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hAdmissible41.2

theorem log_card_copy_sum_le2 (E : ZeroDensityData2 L) {m r q j : ℕ} (hj : j < r) (hAdmissible41 : IsAdmissibleExtension E.w E.sc m q)
    (hq : E.IsAdmissibleModulus3 m (2 * r) q) : Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ (j + 1)))) ≤ E.sc.T := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  simp only [ZeroEstimates.Field.ResidueVector, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  refine le_trans ?_ (basis_log_pow_two_mul_le_T E hAdmissible41 hq)
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * r)
  push_cast at hj'
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hl) (by positivity)

theorem card_mul_pow_div_le_inv_pow (k : ℕ) (E : ZeroDensityData2 L) (hE : E.withinBounds (4 * k + 20)) {m r q : ℕ} (hq : E.IsAdmissibleModulus3 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := by linarith
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hW := E.width_params_exist.1.2
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := hW.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := hW.2.2.2.1
  have hOneLeBeta3 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT5) hTPowLeBeta
  have hTPowLeLo : E.sc.T ^ (4 * k + 20) ≤ E.sc.lo := by
    calc E.sc.T ^ (4 * k + 20) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT5 hcR
      _ ≤ (E.g.β * E.sc.T) ^ E.depth6 := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ E.sc.lo := hlo
  have hOneLeLo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ hOneLeT5) hTPowLeLo
  have hLoLeUpsilon : E.sc.lo ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    simp only [ZeroDensityData2.Υ]
    push_cast
    nlinarith
  have hZLeT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast (E.p.1.P).prop.two_le
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
    exact h5.trans E.pow_le
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 ≤ q := by
    have h1 := hq.2.1
    have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right hP0 (by omega)
    have h3 : E.P ^ r * E.Υ ^ 4 ≤ q := le_trans (Nat.mul_le_mul_right _ h2) (by exact_mod_cast h1)
    exact_mod_cast h3
  have hPowPos : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero) _
    exact_mod_cast this
  have hOneLeUpsilon : (1 : ℝ) ≤ E.Υ := hOneLeLo.trans hLoLeUpsilon
  have hTPowLeUpsilonPow : E.sc.T ^ (4 * k + 20) ≤ (E.Υ : ℝ) ^ 4 :=
    (hTPowLeLo.trans hLoLeUpsilon).trans (le_self_pow₀ hOneLeUpsilon (by norm_num))
  have hQPos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  rw [div_le_iff₀ hQPos]
  have hTPowPos : (0 : ℝ) < E.sc.T ^ (4 * (k + 3) + 4) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hTPowPos]
  have e1 : E.sc.T ^ (4 * k + 20) = E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4 := by
    rw [← pow_add]; ring_nf
  have hTLeTPowFour : E.sc.T ≤ E.sc.T ^ 4 := le_self_pow₀ hOneLeT5 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4)
      ≤ E.sc.T * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4) := by gcongr; exact hd.trans hZLeT
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4) := by
        have h := mul_le_mul_of_nonneg_left hTLeTPowFour (mul_pos hPowPos hTPowPos).le
        linarith [h]
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 := by rw [← e1]; gcongr
    _ ≤ q := hq'

theorem quadratic_error_le_beta_sq_mul_inv_pow (k : ℕ) (E : ZeroDensityData2 L) (hE : E.withinBounds (4 * k + 20)) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ E.sc.T * (E.A : ℝ) ^ 2) (hDeltaNonneg : 0 ≤ δ) (hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8) :
    (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_T]
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZLeT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hOneLeBeta3 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT5) E.width_params_exist.1.2.2.2.1
  have hACoe : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hANonneg : (0 : ℝ) ≤ E.A := E.A.2
  have hsB : Real.sqrt B ≤ E.sc.T * E.A := by
    rw [Real.sqrt_le_left]
    · nlinarith [mul_le_mul_of_nonneg_right hOneLeT5 (sq_nonneg (E.A : ℝ))]
    · positivity
  have hDeltaLeT : δ ≤ E.sc.T := by
    have : (E.sc.T ^ (k + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)
    linarith
  have h1 : (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ := by
    have hADeltaNonneg : 0 ≤ (E.A : ℝ) * δ := mul_nonneg hANonneg hDeltaNonneg
    have : 2 * Real.sqrt B + E.A * δ ≤ 3 * (E.sc.T * E.A) := by nlinarith
    nlinarith
  have hTPowPos2 : (0 : ℝ) < E.sc.T ^ (k + 3) := by positivity
  have hZPowPos : (0 : ℝ) < E.Z ^ k := by positivity
  have h2 : 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  refine h1.trans (h2.trans ?_)
  rw [hACoe]
  have hZPowLeTPow : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := pow_le_pow_left₀ (by linarith) hZLeT _
  rw [show 3 * E.sc.T * (E.g.β * E.Z) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) =
      E.g.β ^ 2 * (3 * E.sc.T * E.Z ^ 2 / (8 * E.sc.T ^ (k + 3))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hZPowPos]
  have e2 : E.sc.T ^ (k + 3) = E.sc.T * E.sc.T ^ (k + 2) := by ring
  have hZPowMul : E.Z ^ 2 * E.Z ^ k = E.Z ^ (k + 2) := by ring
  rw [e2]
  nlinarith [hZPowLeTPow, mul_le_mul_of_nonneg_left hZPowLeTPow (by linarith : (0 : ℝ) ≤ E.sc.T)]

theorem card_mul_log_mul_sum_sq_le (E : ZeroDensityData2 L) {m r q : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) (hA : ∀ j, σ j ≤ E.A)
    (h0 : ∀ j, r ≤ j → σ j = 0) (hAdmissible41 : IsAdmissibleExtension E.w E.sc m q) (hq : E.IsAdmissibleModulus3 m (2 * r) q) :
    Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.sc.T * (E.A : ℝ) ^ 2 := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hs : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ r * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ _j ∈ Finset.range r, (E.A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hSigmaNonneg4 : 0 ≤ σ j := by
            have := hσ (le_of_lt (Finset.mem_range.1 hj))
            rw [h0 r le_rfl] at this
            exact this
          exact pow_le_pow_left₀ hSigmaNonneg4 (hA j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := basis_log_pow_two_mul_le_T E hAdmissible41 hq
  push_cast at ht
  have hx : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r := by positivity
  have he : (Fintype.card E.w.D : ℝ) * (2 * r * Real.log (E.P : ℝ)) =
      2 * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r) := by ring
  have hr : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r ≤ E.sc.T := by linarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2
      ≤ Fintype.card E.w.D * Real.log (E.P : ℝ) * (r * (E.A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Fintype.card E.w.D * Real.log (E.P : ℝ) * r) * (E.A : ℝ) ^ 2 := by ring
    _ ≤ E.sc.T * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem reduction_sum_norm_sq_le : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * r) q →
      Uniform2 X →
      norm2 (E.piSuffixProd σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨4 * k + 20, fun E hE m r q _ σ X hσ hA h0 hAdmissible41 hq hX => ?_⟩
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ hP0⟩
  have hHundredLeT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hk : E.P ^ r ≤ q := by
    have h1 := hq.2.1
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP0) (by omega)
    have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right _ h3)).trans (by exact_mod_cast h1)
  have hNondegenerate : Uniform2 fun o (_ : Unit) => X o :=
    DigitPartitionGeometry.nondegenerate_comp_bijective hX (Equiv.funUnique Unit (ResidueVector E.w.D q)).symm.bijective
  obtain ⟨Ê, hExtension, hpr⟩ := ResidueRounding.exists_balanced_approximants (ι := Unit) (E.P ^ r) (fun _ => q)
    (fun _ => X) (fun _ => hk) hNondegenerate
  set V := Ê () with hVDef
  have hV : Uniform2 V := ((nondegenerate_family_iff (E := Ê)).1 hExtension).1 ()
  set τ : ℝ := (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q with hTauDef2
  set τ' : ℝ := (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ with hTauDef
  have hTauNonneg : 0 ≤ τ := by positivity
  have hTauLeTau : τ ≤ τ' := card_mul_pow_div_le_inv_pow k E hE hq
  have hMismatchLeTau2 : prob (fun o => E.upper_companion r X o ≠ V o) ≤ τ := by
    refine le_trans (le_of_eq ?_) (hpr ())
    simp only [reduce_eq_cast_val E r X, ne_comm, hVDef]
  have hTauPrimeLeQuarter : τ' ≤ 1 / 4 := by
    rw [hTauDef]
    have : (4 : ℝ) ≤ E.sc.T ^ (4 * (k + 3) + 4) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set δ := 2 * entropyScale (τ + τ') E.sc.T with hDeltaEq8
  have hBound := ScaleLemmas2.four_mul_error_le_inv (c₁ := k + 3) hHundredLeT hTauNonneg hTauLeTau hTauDef
  have hDeltaNonneg : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8 := by rw [hDeltaEq8]; linarith
  have hdist : ∀ j < r, dist (partitionValue E.w.W (E.upper_companion (j + 1) X)) (partitionValue E.w.W (truncModPow E (j + 1) V)) ≤ δ := by
    intro j hj
    have e := reduce_eq_truncModPow_reduce E (Nat.succ_le_of_lt hj) X
    have hLocUpper : Loc (E.upper_companion (j + 1) X) := by
      have e' : E.upper_companion (j + 1) X = (fun x c => (((x c).val : ℤ) : ZMod (E.P ^ (j + 1)))) ∘ X :=
        funext fun o => reduce_eq_cast_val E (j + 1) X o
      rw [e']
      exact Loc.comp hX.1 _
    have hLocReduced : Loc (truncModPow E (j + 1) V) := Loc.comp hV.1 (fun v c => reduce2 E.P (j + 1) (v c))
    have hMismatchBound3 : prob (fun o => E.upper_companion (j + 1) X o ≠ truncModPow E (j + 1) V o) ≤ τ + τ' := by
      refine (measure_mono8 fun o ho h => ho ?_).trans (hMismatchLeTau2.trans (by linarith))
      rw [e]
      unfold truncModPow
      rw [h]
    exact partition_dist_le_of_disagreement E.w.W hLocUpper hLocReduced hMismatchBound3 (by linarith) (log_card_copy_sum_le2 E hj hAdmissible41 hq)
  have hDistBound := norm_sq_low_digits_sum_le_of_dist E σ X V hσ h0 hA hV hDeltaNonneg hdist
  refine hDistBound.trans ((add_le_add_iff_left _).2 ?_)
  exact quadratic_error_le_beta_sq_mul_inv_pow k E hE (by positivity) (card_mul_log_mul_sum_sq_le E σ hσ hA h0 hAdmissible41 hq) hDeltaNonneg hδ

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

end
