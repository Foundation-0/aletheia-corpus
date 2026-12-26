/- Reading edition
Shows that small p-power torsion points moved into a subgroup by Galois elements fixing
the retraction data land in that subgroup after scaling by n times a power of p.
-/

module
public import P.Consequences.V.ValuationBoundsForPolynomialRetractions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
open MvPolynomial ReductionTorsionBoundReduction

theorem card_toFinset_le_of_encard_le {Γ : Type} {s : Set Γ} (hs : s.Finite) {N : ℕ} (h : s.encard ≤ N) :
    hs.toFinset.card ≤ N := by
  rw [hs.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem scaled_mem_of_galois_fixed_torsion {S : ProductCompatibility} {O : ValuationSubring S.E} (R : PolynomialRetraction S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (hValLt17 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (hSegment2 : finiteValueGroupSegment O p I) (w : S.G.RationalPoint2 S.E) (a : ℕ) (hG : w ∈ R.G₀) (hw : R.Small2 w)
        (hpa : p ^ a • w = 0)
    (hτ : ∀ τ ∈ I, S.act2 τ w - w ∈ R.S₀) : (R.n * p ^ hSegment2.toFinset.card) • w ∈ R.S₀ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_nat_cast_le_one3 O t)) hValLt17
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.RationalPoint2 S.E := fun i => p ^ i • w with hLiftEq
  have hXMem : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.Small2 (X i) := fun i => (GaussianRayAgreement.Small2.shift_nsmul _ hw _).1
  have hXSucc : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [hLiftEq, pow_succ, smul_smul, mul_comm]
  have hActionMem : ∀ i, ∀ τ ∈ I, S.act2 τ (X i) - X i ∈ R.S₀ := fun i τ hTauMem => by
    simp only [hLiftEq, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ hTauMem) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, hLiftEq]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.energySize (X i) with hVDef
  have hn : ∀ i, R.energySize (R.n • X i) = R.energySize (X i) := fun i => R.retract_size_nsmul_eq_of_periodic (hXs i) (hXMem i) hj
      (hper i)
  have hVSucc : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.retract_size_double_nsmul_le (hXs i) (hXMem i) p
    rw [← hXSucc, hn (i + 1)] at h
    exact h
  have hVLt : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.energySize_le_size (hXs i) (hXMem i)) (hXs i).size_lt_one2
  have hVStrictDecr : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (hVSucc i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt hValLt17 (hVLt i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using hVSucc i) zero_le
  have hVZero : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have hXZero : X i = 0 := by
      simp only [hLiftEq]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul,
          hpa,
        smul_zero]
    simp only [hVDef, hXZero, R.retract_size_zero]
  have hpValNe : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have hpValLe : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push Not at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.le_retract_size_double_nsmul (hXs (i + k)) (hXMem (i + k)) p (hn (i + k)) ih.2
        rw [← hXSucc, hn (i + k + 1)] at hl
        refine ⟨fun hMem => ?_, lt_trans (hVStrictDecr _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (hMem ▸ hl) zero_le
        rcases mul_eq_zero.1 this with h | h
        · exact hpValNe h
        · exact ih.1 h
    exact (key a).1 (hVZero (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨hpValLe i h0, (hVLt i).le, R.exists_fixedPoint_of_bounded_orbit I hI (hXs i) (hXMem i) (hActionMem i)⟩
  have hK := eq_zero_of_finite_strict_descent V _ hSegment2 hmem hVStrictDecr hz
  set K := hSegment2.toFinset.card
  have hps := R.retract_small_and_size_le (hXs K) (hXMem K)
  have h0 : R.energy (X K) = 0 := GaussianRayAgreement.Small2.eq_zero_of_size_eq_zero _ hps.1 hK
  have h := (R.retract_has_and_sub_nsmul_mem (hXs K) (hXMem K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
