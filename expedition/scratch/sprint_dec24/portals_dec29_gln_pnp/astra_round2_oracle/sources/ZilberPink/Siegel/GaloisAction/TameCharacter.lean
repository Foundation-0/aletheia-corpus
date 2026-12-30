import ZilberPink.Siegel.GaloisAction.Part02

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MarkingGaloisAction
open Matrix Complex SiegelZilberPink.P1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelZilberPink.SiegelHeightBound SiegelZilberPink.ThetaNullArithmetic

theorem unip_pow {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have e3 := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at e3
  exact ⟨m, hm, e3⟩

def IsSymplecticMod (K : ℕ) (h : Mat g ℤ) : Prop := Cong K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def CommutesWithTensorMod (K : ℕ) (v : MatrixTensorSquare₂ g ℤ) (h : Mat g ℤ) : Prop :=
  ∀ A B, Cong K (h * A) (B * h) → Cong K (h * app v A) (app v B * h)

theorem exists_rd_inverse_of_sy {K : ℕ} {h : Mat g ℤ} (s : IsSymplecticMod K h) : ∃ h', rd K h' * rd K h = 1 ∧ rd K h * rd K h' = 1 := by
  have : rd K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * rd K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, P1.cong_iff.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem isSymplecticMod_pow {K : ℕ} {h : Mat g ℤ} (s : IsSymplecticMod K h) (n : ℕ) : IsSymplecticMod K (h ^ n) := by
  induction n with
  | zero => simpa [IsSymplecticMod] using cong_refl K _
  | succ n ih =>
    have := cong_trans (cong_mul (cong_mul (cong_refl K hᵀ) ih) (cong_refl K h)) s
    rw [IsSymplecticMod, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem cm_cong {K : ℕ} {v : MatrixTensorSquare₂ g ℤ} {h h' : Mat g ℤ} (c : Cong K h h') (m : CommutesWithTensorMod K v h) : CommutesWithTensorMod K v h' := by
  simp only [CommutesWithTensorMod, P1.cong_iff, map_mul] at *
  rwa [← c]
theorem cm_pow {K : ℕ} {v : MatrixTensorSquare₂ g ℤ} {h : Mat g ℤ} (s : IsSymplecticMod K h) (m : CommutesWithTensorMod K v h) (n : ℕ) : CommutesWithTensorMod K v (h ^ n) := by
  obtain ⟨h', i1, i2⟩ := exists_rd_inverse_of_sy s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact app_cong v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [P1.cong_iff, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (rd K h'), i1, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, i2, mul_one]
theorem app_add (v : MatrixTensorSquare₂ g ℤ) (A B : Mat g ℤ) (e : ℤ) : app v (A + e • B) = app v A + e • app v B := by
  ext i j
  simp only [app, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem app_adT (x A : Mat g ℤ) : app (adT x) A = x * A - A * x := by
  have k : ∀ a b : Mat g ℤ, app (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [app, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have k1 := k x 1
  have k2 := k 1 x
  rw [transpose_one, mul_one] at k1
  rw [one_mul] at k2
  rw [← k1, ← k2]
  ext i j
  simp only [app, adT, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem lin {l : ℕ} (l0 : 0 < l) {P Q X Y : Mat g ℤ} (c : Cong (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : DvdEntries l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem nl_of_sy_of_commutesWithTensorMod {l : ℕ} (l0 : 0 < l) {v : MatrixTensorSquare₂ g ℤ} {N : Mat g ℤ} (s : IsSymplecticMod (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : CommutesWithTensorMod (2 * l * l) v (1 + (2 * l : ℤ) • N)) : IsSkewCommutingMod l v N := by
  refine ⟨lin l0 s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, dv_sub_of_cong_app fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [app_mul, app_mul, app_adT, app_adT]
    refine lin l0 this (Y := -(app v (N * A - A * N) * N)) ?_
    rw [app_add]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem isAlgebraic_iterate_and_valuation_sub_lt_one {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : Ine O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem iter_eig {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem tame {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : Ine O σ) {l : ℕ} (lp : l.Prime)
    (vl : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (Ua : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (D0 : 0 < D) (hv : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd D0.ne' l lp.ne_one
  have pe : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t pe
  have r0 : r ≠ 0 := by rintro rfl; exact t0 (zero_pow pe.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ r0).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have m2 : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have μ0 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at m2
  have ve : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, vl, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [r0]), ← pow_left_inj₀ zero_le' zero_le' pe.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, hv, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have i1 := (isAlgebraic_iterate_and_valuation_sub_lt_one h ((Ua.pow s).mul ((ta.of_pow pe).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU i1
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, iter_eig (apply_eq_self_of_ine_of_pow_eq_one h ve m2) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at i1
  have i2 := root_one O.valuation ve (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, m2, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) i1
  rw [div_eq_one_iff_eq (by simp [μ0])] at i2
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) m2 ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ μ0, div_eq_one_iff_eq (zpow_ne_zero _ μ0), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← i2]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end SiegelZilberPink.MarkingGaloisAction
