import PCurvature.Frobenius.Divisibility
import PCurvature.Basic.Denominators.DividedDerivatives

namespace PCurvatureTheory.Frob.Primes
open Polynomial Matrix
open scoped PowerSeries
variable {F O ι : Type} [Field F] [NumberField F] [CommRing O] [Fintype ι] [DecidableEq ι] {p M E : ℕ}

theorem exists_nabla (S : Sys O ι) : ∃ N : Matrix ι ι O⟦X⟧ →+ Matrix ι ι O⟦X⟧,
    (∀ a b, N (a * b) = a * N b + a.map (PowerSeries.derivative (R := O)) * b) ∧
    ∀ n i j, (higher S.q S.A n i j : O⟦X⟧) = (S.q : O⟦X⟧) ^ n * N^[n] 1 i j := by
  obtain ⟨u, hu⟩ := S.isUnit_coe_q.exists_left_inv
  let A := S.A.map fun a : O[X] => (a : O⟦X⟧)
  let N : Matrix ι ι O⟦X⟧ →+ Matrix ι ι O⟦X⟧ := (PowerSeries.derivative (R := O)).toAddMonoidHom.mapMatrix + .mulRight (u • A)
  have hN (H) : N H = H.map (PowerSeries.derivative (R := O)) + H * u • A := rfl
  refine ⟨N, fun a b => by rw [hN, hN, Fund.deriv_mul, mul_add, mul_assoc]; abel, fun n i j => ?_⟩
  induction n generalizing j with
  | zero => by_cases e : i = j <;> simp [higher, one_apply, e]
  | succ n ih =>
    have e : ((∑ k, higher S.q S.A n i k * S.A k j : O[X]) : O⟦X⟧) = (S.q : O⟦X⟧) ^ n * (N^[n] 1 * A) i j := by
      rw [← coeToPowerSeries.ringHom_apply, map_sum]
      simp [A, ih, mul_apply, Finset.mul_sum, mul_assoc]
    have c : ((n : O[X]) : O⟦X⟧) = n := map_natCast coeToPowerSeries.ringHom n
    simp only [Fund.higher_succ_apply, Function.iterate_succ_apply', hN, Matrix.add_apply, Matrix.smul_apply, map_apply,
      smul_eq_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, ← PowerSeries.derivative_coe, ih, e, c, Matrix.mul_smul, Derivation.leibniz]
    linear_combination N^[n] 1 i j * Fund.leibniz_pow (PowerSeries.derivative (R := O)) (by simp) S.q n -
      (S.q : O⟦X⟧) ^ n * (N^[n] 1 * A) i j * hu

theorem dvd_coe {n : ℕ} {f : O[X]} : (n : O⟦X⟧) ∣ f ↔ (n : O[X]) ∣ f := by
  rw [← map_natCast PowerSeries.C, C_dvd_series, ← map_natCast C, C_dvd_iff_dvd_coeff]; simp

theorem pow_dvd (h : Adic O p) (S : Sys O ι) {n a b : ℕ} (hn : p ^ (a + b) ∣ n.factorial)
    (k : ∀ m ≤ n, ∀ i j, (m.factorial : O[X]) ∣ p ^ a * higher S.q S.A m i j) (m : ℕ) (i j : ι) :
    (p : O[X]) ^ (b * (m / n)) ∣ higher S.q S.A m i j := by
  have := h.domain
  obtain ⟨N, hN, eq⟩ := exists_nabla S
  have step (H i j) : (p : O⟦X⟧) ^ b ∣ N^[n] H i j := by
    rw [← mul_dvd_mul_iff_left (pow_ne_zero a h.prime_series.ne_zero), ← pow_add, ← Nat.cast_pow, ← mul_one H,
      Den.leibniz _ N hN, Matrix.sum_apply, Finset.mul_sum]
    refine (Nat.cast_dvd_cast hn).trans (Finset.dvd_sum fun ⟨s, t⟩ e => ?_)
    obtain rfl : s + t = n := by simpa using e
    have d (l) : (s.factorial : O⟦X⟧) ∣ (fun H : Matrix ι ι O⟦X⟧ => H.map (PowerSeries.derivative (R := O)))^[s] H i l :=
      ⟨Den.hasse s (H i l), by
        rw [← nsmul_eq_mul, ← Den.iterate_eq_hasse]
        exact Function.Semiconj.iterate_right (f := fun H : Matrix ι ι O⟦X⟧ => H i l) (fun _ => rfl) s H⟩
    have d' (l) : (t.factorial : O⟦X⟧) ∣ p ^ a * N^[t] 1 l j := by
      rw [← (S.isUnit_coe_q.pow t).dvd_mul_left, mul_left_comm, ← eq]
      simpa only [map_natCast, map_mul, map_pow, coeToPowerSeries.ringHom_apply] using _root_.map_dvd coeToPowerSeries.ringHom (k t (by omega) l j)
    simp only [Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.mul_sum]
    refine Finset.dvd_sum fun l _ => ?_
    rw [← Nat.add_choose_mul_factorial_mul_factorial, ← Nat.choose_symm_add]
    convert mul_dvd_mul_left ((s + t).choose s : O⟦X⟧) (mul_dvd_mul (d l) (d' l)) using 1 <;> push_cast <;> ring
  have (c : ℕ) (H) : ∃ G, N^[n * c] H = p ^ (b * c) • G := by
    induction c generalizing H with
    | zero => exact ⟨H, by simp⟩
    | succ c ih =>
      choose G hG using step H
      obtain ⟨G', hG'⟩ := ih (.of G)
      have : N^[n] H = p ^ b • .of G := Matrix.ext fun i j => by rw [hG, Matrix.smul_apply]; simp
      exact ⟨G', by rw [Nat.mul_succ, Function.iterate_add_apply, this, iterate_map_nsmul, hG']; module⟩
  obtain ⟨G, hG⟩ := this (m / n) (N^[m % n] 1)
  rw [← Function.iterate_add_apply, Nat.div_add_mod] at hG
  rw [← Nat.cast_pow, ← dvd_coe, eq, hG, Matrix.smul_apply, mul_smul_comm, nsmul_eq_mul]
  exact dvd_mul_right ..

theorem wide (h : Adic O p) {T : Sys O ι} {u : ℕ} (hE : 0 < E) (hu : 0 < u) (hp : 2 * E < p)
    (k : ∀ m ≤ 2 * E * p * u, ∀ i j, (m.factorial : O[X]) ∣ p ^ u * higher T.q (-T.Aᵀ) m i j) : Wide p T E := by
  have p0 := h.prime.pos
  obtain ⟨b, hb⟩ : ∃ b, 2 * E * u = u + b := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨2 * u + b, fun m i j => ?_⟩
  have d := pow_dvd h ⟨T.q, -T.Aᵀ, T.unit⟩ (b := b) (by
    have := Fact.mk h.prime
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), show 2 * E * p * u = p * (2 * E * u) by ring, padicValNat_factorial_mul]; omega) k m i j
  have f : (m.factorial : O[X]) ∣ p ^ (m / (p - 1)) := by simpa using _root_.map_dvd C (h.factorial_dvd m)
  refine f.trans (.trans ?_ (mul_dvd_mul_left _ d))
  have lo := Nat.mul_div_le m (2 * E * p * u)
  have hi := Nat.lt_mul_div_succ m (b := 2 * E * p * u) (by positivity)
  generalize m / (2 * E * p * u) = c at lo hi ⊢
  have l₁ : 2 * u * c ≤ m / (E * p) := (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith)
  have l₂ : m / (p - 1) ≤ (2 * u + b) * (c + 1) := Nat.div_le_of_le_mul (hi.le.trans (by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.2 p0
    rw [← mul_assoc, Nat.add_sub_cancel, show 2 * u + b = u + 2 * E * u by omega]
    exact Nat.mul_le_mul_right _ (by nlinarith)))
  rw [← pow_add]
  exact pow_dvd_pow _ (by linarith)

theorem local_dvd (h : Adic O p) (f : away F M →+* O) {T : Sys (away F M) ι} {D m a : ℕ} {i j : ι} (hD : D ≠ 0) (ha : D.factorization p ≤ a)
    (k : ∀ l, IsIntegral ℤ (D * (higher (T.map (away F M).subtype).q (-(T.map (away F M).subtype).Aᵀ) m i j).coeff l / m.factorial)) :
    (m.factorial : O[X]) ∣ p ^ a * higher (T.map f).q (-(T.map f).Aᵀ) m i j := by
  have e {R : Type} [CommRing R] (f : away F M →+* R) : higher (T.map f).q (-(T.map f).Aᵀ) m i j = (higher T.q (-T.Aᵀ) m i j).map f := by
    rw [← map_apply (f := Polynomial.map f), ← higher_map]; congr 1; ext1; simp [Sys.map]
  have : C (m.factorial : away F M) ∣ D * higher T.q (-T.Aᵀ) m i j := (C_dvd_iff_dvd_coeff ..).2 fun l =>
    ⟨⟨_, 0, by rw [pow_zero, one_mul]; exact k l⟩, Subtype.ext (by simp [e, mul_div_cancel₀, m.factorial_ne_zero])⟩
  have d := (h.associated hD).symm.dvd.trans (pow_dvd_pow _ (Nat.factorization_def _ h.prime ▸ ha))
  rw [e]
  exact .trans (by simpa using Polynomial.map_dvd f this) (mul_dvd_mul_right (a := (D : O[X])) (by simpa using _root_.map_dvd C d) _)

end PCurvatureTheory.Frob.Primes
