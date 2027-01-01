import Ising.Shared.Foundations.Prelude

/-!
# The denominator congruence `Q(X)^{2μ_p} ≡ Q(X²)^{μ_p} (mod 2^p)`

Stage AL, part 3: `manuscript/cubic_ising_ams.tex`, Lemma `mod:lem-denominator`
(tex 2480-2507). With `μ_p = 2^{p-1}` (`cubAL_mu p`) and `Q(X²) = Q(X_1², …, X_d²)`
(`MvPolynomial.expand 2 Q`):

* `cubAL_denominator_dvd`: `2^p` divides `Q^{2μ_p} - Q(X²)^{μ_p}` in `ℤ[X]`;
* `cubAL_denominator_congr`: the same congruence as an equality after reduction to
  `ZMod (2^p)[X]`;
* `cubAL_den_sq`: for `D = Q^{μ_p}` reduced modulo `2^p`, `D(X)^2 = D(X²)` in `ZMod (2^p)[X]`
  (the form used in the proof of Theorem `mod:thm-rational`).

The paper's proof estimates `v_2(2^j binom(2^{p-1}, j))`. Here the congruence is obtained by
squaring `p - 1` times the congruence `Q(X)^2 ≡ Q(X²) (mod 2)`, using that `a ≡ b (mod 2^k)`
with `k ≥ 1` implies `a^2 ≡ b^2 (mod 2^{k+1})`. The hypothesis `Q(0) = 1` of the paper is not
needed, and `p = 0` is allowed (with `μ_0 = 2^0 = 1`, the modulus `2^0 = 1` makes the statement
trivial).
-/

set_option autoImplicit false

namespace Ising3D

/-- The exponent `μ_p = 2^{p-1}` of Lemma `mod:lem-denominator` (tex 2482). -/
def cubAL_mu (p : ℕ) : ℕ :=
  2 ^ (p - 1)

/-- `μ_p` is positive. -/
theorem cubAL_mu_pos (p : ℕ) : 0 < cubAL_mu p :=
  Nat.pow_pos (by norm_num)

/-- In a commutative ring, `2^k ∣ a - b` with `k ≥ 1` implies `2^{k+1} ∣ a^2 - b^2`. -/
theorem cubAL_two_pow_dvd_sq_sub {A : Type*} [CommRing A] {a b : A} {k : ℕ} (hk : 1 ≤ k)
    (h : (2 : A) ^ k ∣ a - b) : (2 : A) ^ (k + 1) ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ha : a = b + 2 ^ (j + 1) * c := by rw [← hc]; ring
  refine ⟨c * (b + 2 ^ j * c), ?_⟩
  rw [ha]
  ring

/-- In a commutative ring, `2 ∣ a - b` implies `2^{j+1} ∣ a^{2^j} - b^{2^j}`. -/
theorem cubAL_two_pow_dvd_pow_sub {A : Type*} [CommRing A] {a b : A} (h : (2 : A) ∣ a - b)
    (j : ℕ) : (2 : A) ^ (j + 1) ∣ a ^ 2 ^ j - b ^ 2 ^ j := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := cubAL_two_pow_dvd_sq_sub (by omega) ih
    rwa [← pow_mul, ← pow_mul, ← pow_succ] at this

/-- Modulo two, `Q(X)^2 ≡ Q(X²)`: `2` divides `Q^2 - Q(X²)` in `ℤ[X]`. -/
theorem cubAL_two_dvd_sq_sub_expand {σ : Type*} (Q : MvPolynomial σ ℤ) :
    (2 : MvPolynomial σ ℤ) ∣ Q ^ 2 - MvPolynomial.expand 2 Q := by
  have h := (MvPolynomial.C_dvd_iff_zmod 2 (Q ^ 2 - MvPolynomial.expand 2 Q)).2 (by
    rw [map_sub, map_pow, MvPolynomial.map_expand, MvPolynomial.expand_zmod, sub_self])
  simpa using h

/-- Integral form of Lemma `mod:lem-denominator` (tex 2480-2507): `2^p` divides
`Q(X)^{2μ_p} - Q(X_1², …, X_d²)^{μ_p}` in `ℤ[X]`, where `μ_p = 2^{p-1}`. -/
theorem cubAL_denominator_dvd {σ : Type*} (Q : MvPolynomial σ ℤ) (p : ℕ) :
    (2 : MvPolynomial σ ℤ) ^ p ∣
      Q ^ (2 * cubAL_mu p) - (MvPolynomial.expand 2 Q) ^ cubAL_mu p := by
  rcases p with _ | j
  · simp
  · have h := cubAL_two_pow_dvd_pow_sub (cubAL_two_dvd_sq_sub_expand Q) j
    simpa [cubAL_mu, pow_mul] using h

/-- The congruence of Lemma `mod:lem-denominator` (tex 2480-2507):
`Q(X)^{2μ_p} ≡ Q(X_1², …, X_d²)^{μ_p}`
modulo `2^p`, as an equality of the reductions in `ZMod (2^p)[X]`. -/
theorem cubAL_denominator_congr {σ : Type*} (Q : MvPolynomial σ ℤ) (p : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (Q ^ (2 * cubAL_mu p)) =
      MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p)))
        ((MvPolynomial.expand 2 Q) ^ cubAL_mu p) := by
  rw [← sub_eq_zero, ← map_sub, ← MvPolynomial.C_dvd_iff_zmod]
  simpa using cubAL_denominator_dvd Q p

/-- For `D = Q^{μ_p}` reduced modulo `2^p`, `D(X)^2 = D(X²)` in `ZMod (2^p)[X]`
(proof of Theorem `mod:thm-rational`, tex 2533-2534). -/
theorem cubAL_den_sq {σ : Type*} (Q : MvPolynomial σ ℤ) (p : ℕ) :
    (MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (Q ^ cubAL_mu p)) ^ 2 =
      MvPolynomial.expand 2
        (MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (Q ^ cubAL_mu p)) := by
  rw [← map_pow, ← pow_mul, mul_comm, cubAL_denominator_congr, ← MvPolynomial.map_expand,
    map_pow, map_pow, map_pow]

end Ising3D
