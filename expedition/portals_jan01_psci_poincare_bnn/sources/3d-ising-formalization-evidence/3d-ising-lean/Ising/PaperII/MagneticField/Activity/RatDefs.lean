import Ising.PaperII.MagneticField.Activity.Full

/-!
# Stage ExAO, third run: the integers `I_n = b^{2n} B_n(a/b)` of a rational activity

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4106-4111
(inventory J129): "For a rational physical activity `y = a/b ∈ (0,1)` with `b > 0` odd, this
gives a direct one-input residue machine for the integer `I_n = b^{2n} B_n(a/b)`."

* `exAO_I a b n : ℤ`, the integer `b^{2n} B_n(a/b)`, defined without division as the
  homogenisation `Σ_{k ≤ 2n} [y^k] B_n · a^k b^{2n-k}` (`deg B_n ≤ 2n`);
* `exAO_I_eq`: in every commutative ring `R` and for every `t ∈ R` with `b t = a`,
  `I_n = b^{2n} B_n(t)`; the special cases `exAO_I_rat`, `exAO_I_real` (`t = a/b`, the paper's
  definition) and `exAO_I_zmod` (`R = ℤ/2^p`, `t` an integer with `b t ≡ a`);
* `exAO_tRep a b p`, the least nonnegative integer `t` with `b t ≡ a (mod 2^p)` for odd `b`
  (the residue of the 2-adic integer `a/b` modulo `2^p`), and `exAO_I_zmod_tRep`:
  `I_n ≡ b^{2n} B_n(t) (mod 2^p)`, the product of the periodic multiplier `b^{2n}` and a
  2-adic specialisation of Theorem field:affine-dichotomy (b);
* `exAO_I_isAuto`: for odd `b` and every `p` the sequence `n ↦ I_n mod 2^p` is automatic.

Nothing is evaluated: every statement is for all `a, b, n, p`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- The integer `I_n = b^{2n} B_n(a/b)` of the paper (tex 4106), for integers `a, b`: since
`deg B_n ≤ 2n` it is the value at `(a, b)` of the homogenisation of `B_n` in degree `2n`,
`I_n = Σ_{k=0}^{2n} ([y^k] B_n) a^k b^{2n-k}`. That this is `b^{2n} B_n(a/b)` is
`exAO_I_rat` / `exAO_I_real`. -/
noncomputable def exAO_I (a b : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2 * n + 1), (exAE_B n).coeff k * a ^ k * b ^ (2 * n - k)

/-- **`I_n = b^{2n} B_n(t)` whenever `b t = a`**, in every commutative ring `R`: the image of
the integer `I_n` in `R` is `b^{2n} B_n(t)` for every `t ∈ R` with `b t = a`. -/
theorem exAO_I_eq (R : Type*) [CommRing R] (a b : ℤ) (n : ℕ) (t : R)
    (ht : ((b : ℤ) : R) * t = ((a : ℤ) : R)) :
    ((exAO_I a b n : ℤ) : R) = ((b : ℤ) : R) ^ (2 * n) * aeval t (exAE_B n) := by
  have hdeg : (exAE_B n).natDegree < 2 * n + 1 := Nat.lt_succ_of_le (exAO_B_natDegree_le n)
  rw [aeval_eq_sum_range' hdeg, exAO_I, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : k ≤ 2 * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpow : ((b : ℤ) : R) ^ (2 * n) = ((b : ℤ) : R) ^ (2 * n - k) * ((b : ℤ) : R) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk2]
  rw [zsmul_eq_mul, hpow, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, ← ht, mul_pow]
  ring

/-- **The paper's definition of `I_n`** (tex 4106): for `b ≠ 0`, `I_n = b^{2n} B_n(a/b)` as a
rational number. -/
theorem exAO_I_rat (a b : ℤ) (hb : b ≠ 0) (n : ℕ) :
    ((exAO_I a b n : ℤ) : ℚ) = (b : ℚ) ^ (2 * n) * aeval ((a : ℚ) / (b : ℚ)) (exAE_B n) :=
  exAO_I_eq ℚ a b n _ (mul_div_cancel₀ _ (Int.cast_ne_zero.2 hb))

/-- The paper's definition of `I_n` over the reals: for `b ≠ 0`, `I_n = b^{2n} B_n(a/b)`. -/
theorem exAO_I_real (a b : ℤ) (hb : b ≠ 0) (n : ℕ) :
    ((exAO_I a b n : ℤ) : ℝ) = (b : ℝ) ^ (2 * n) * aeval ((a : ℝ) / (b : ℝ)) (exAE_B n) :=
  exAO_I_eq ℝ a b n _ (mul_div_cancel₀ _ (Int.cast_ne_zero.2 hb))

/-- `I_n` modulo `2^p` (any modulus, in fact any `p`): if `t` is an integer with
`b t ≡ a (mod 2^p)`, then `I_n ≡ b^{2n} B_n(t) (mod 2^p)`. -/
theorem exAO_I_zmod (a b : ℤ) (p n : ℕ) (t : ℤ)
    (ht : ((b : ℤ) : ZMod (2 ^ p)) * ((t : ℤ) : ZMod (2 ^ p)) = ((a : ℤ) : ZMod (2 ^ p))) :
    ((exAO_I a b n : ℤ) : ZMod (2 ^ p)) =
      ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n) * ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)) := by
  rw [exAO_aeval_intCast]
  exact exAO_I_eq (ZMod (2 ^ p)) a b n _ ht

/-- An odd integer is a unit modulo `2^p`. -/
theorem exAO_odd_isUnit (b : ℤ) (hb : Odd b) (p : ℕ) : IsUnit ((b : ℤ) : ZMod (2 ^ p)) :=
  IsUnit.of_pow_eq_one (exAO_odd_pow_two_pow b hb p) (by positivity)

/-- For odd `b`, `b · b⁻¹ = 1` in `ℤ/2^p`. -/
theorem exAO_odd_mul_inv (b : ℤ) (hb : Odd b) (p : ℕ) :
    ((b : ℤ) : ZMod (2 ^ p)) * ((b : ℤ) : ZMod (2 ^ p))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (exAO_odd_isUnit b hb p)

/-- The residue of the 2-adic integer `a/b` (`b` odd) modulo `2^p`, as the least nonnegative
integer `t` with `b t ≡ a (mod 2^p)`: the representative of `a b⁻¹ ∈ ℤ/2^p`. -/
def exAO_tRep (a b : ℤ) (p : ℕ) : ℤ :=
  (((((a : ℤ) : ZMod (2 ^ p)) * ((b : ℤ) : ZMod (2 ^ p))⁻¹).val : ℕ) : ℤ)

/-- The image of `exAO_tRep a b p` in `ℤ/2^p` is `a b⁻¹`. -/
theorem exAO_tRep_cast (a b : ℤ) (p : ℕ) :
    ((exAO_tRep a b p : ℤ) : ZMod (2 ^ p)) =
      ((a : ℤ) : ZMod (2 ^ p)) * ((b : ℤ) : ZMod (2 ^ p))⁻¹ := by
  rw [exAO_tRep, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- For odd `b`, `b · t ≡ a (mod 2^p)` for `t = exAO_tRep a b p`. -/
theorem exAO_tRep_spec (a b : ℤ) (hb : Odd b) (p : ℕ) :
    ((b : ℤ) : ZMod (2 ^ p)) * ((exAO_tRep a b p : ℤ) : ZMod (2 ^ p)) =
      ((a : ℤ) : ZMod (2 ^ p)) := by
  rw [exAO_tRep_cast, mul_comm ((a : ℤ) : ZMod (2 ^ p)), ← mul_assoc, exAO_odd_mul_inv b hb p,
    one_mul]

/-- **`I_n` modulo `2^p` is the periodic multiplier times a 2-adic specialisation** (paper
tex 4106 and 4141): for odd `b`, `I_n ≡ b^{2n} B_n(t) (mod 2^p)` with `t = exAO_tRep a b p`
the residue of `a/b` modulo `2^p`. -/
theorem exAO_I_zmod_tRep (a b : ℤ) (hb : Odd b) (p n : ℕ) :
    ((exAO_I a b n : ℤ) : ZMod (2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n) *
      ((aeval (exAO_tRep a b p) (exAE_B n) : ℤ) : ZMod (2 ^ p)) :=
  exAO_I_zmod a b p n _ (exAO_tRep_spec a b hb p)

/-- **For odd `b` the sequence `n ↦ I_n mod 2^p` is automatic** (paper tex 4106-4111,
inventory J129): it is the product of the periodic sequence `b^{2n}` and of the automatic
sequence `n ↦ B_n(t) mod 2^p`. (The explicit system is `exAO_ISys` in `ExAOMachine.lean`.) -/
theorem exAO_I_isAuto (a b : ℤ) (hb : Odd b) (p : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) := by
  have h := cubAL_isAuto_map₂ (fun x y : ZMod (2 ^ p) ↦ x * y) (exAO_odd_sq_pow_isAuto b hb p)
    (exAO_specialization (exAO_tRep a b p) p)
  have e : (fun x : Fin 1 → ℕ ↦
      cubAL_ofSeq (fun n : ℕ ↦ ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n)) x *
      cubAL_ofSeq (fun n : ℕ ↦ ((aeval (exAO_tRep a b p) (exAE_B n) : ℤ) : ZMod (2 ^ p))) x) =
      cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p)) := by
    funext x
    simp only [cubAL_ofSeq]
    rw [exAO_I_zmod_tRep a b hb p]
  rw [e] at h
  exact h

end Ising3D
