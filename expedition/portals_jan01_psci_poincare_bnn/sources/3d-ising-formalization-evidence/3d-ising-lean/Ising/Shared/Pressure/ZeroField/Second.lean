import Ising.Shared.Pressure.ZeroField.Definitions
import Ising.Shared.Criticality.InfraredBounds.Torus

/-!
# Zero-field reductions, stage Z5: the second elimination (RG-SECOND-v1)

* `zeroField_code_unique`: on a torus with `12 ∣ L`, every odd site has exactly one neighbour
  in the kernel of the modular code `φ(x) = x₁ + 3x₂ + 5x₃ mod 12`.
* `zeroField_Wsecond_eq`: the message form
  `W_K = 2 Π A_K(H_i) cosh(Σ b_K(H_i))` of the second-stage block weight.

Auxiliary statements: additivity of the code (`zeroField_sec_phi_add`, `zeroField_sec_phi_sub`),
its values on the unit vectors (`zeroField_sec_phi_unit`), oddness of the code on odd sites
(`zeroField_sec_phi_odd`), the finite check in `ℤ/12` (`zeroField_sec_residue`), and the
per-factor message form `2cosh(K(h ± 1)) = A_K(h) e^{± b_K(h)}` (`zeroField_sec_factor`).
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ## The modular code -/

/-- The modular code is additive. -/
theorem zeroField_sec_phi_add (L : ℕ) (h : 12 ∣ L) (x z : InfraSite L) :
    zeroField_phi L h (x + z) = zeroField_phi L h x + zeroField_phi L h z := by
  simp only [zeroField_phi, Pi.add_apply]
  rw [← map_add]
  congr 1
  ring

/-- The modular code is compatible with subtraction. -/
theorem zeroField_sec_phi_sub (L : ℕ) (h : 12 ∣ L) (x z : InfraSite L) :
    zeroField_phi L h (x - z) = zeroField_phi L h x - zeroField_phi L h z := by
  have := zeroField_sec_phi_add L h (x - z) z
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-- The code values of the unit vectors: `φ(e₀) = 1`, `φ(e₁) = 3`, `φ(e₂) = 5`. -/
theorem zeroField_sec_phi_unit (L : ℕ) (h : 12 ∣ L) (i : Fin 3) :
    zeroField_phi L h (infraUnit L i) = (![1, 3, 5] : Fin 3 → ZMod 12) i := by
  fin_cases i
  · have a : infraUnit L 0 0 = 1 := infraUnit_apply_self L 0
    have b : infraUnit L 0 1 = 0 := infraUnit_apply_ne L (by decide)
    have c : infraUnit L 0 2 = 0 := infraUnit_apply_ne L (by decide)
    show ZMod.castHom h (ZMod 12) (infraUnit L 0 0 + 3 * infraUnit L 0 1 + 5 * infraUnit L 0 2) = 1
    rw [a, b, c]
    simp only [mul_zero, add_zero, map_one]
  · have a : infraUnit L 1 0 = 0 := infraUnit_apply_ne L (by decide)
    have b : infraUnit L 1 1 = 1 := infraUnit_apply_self L 1
    have c : infraUnit L 1 2 = 0 := infraUnit_apply_ne L (by decide)
    show ZMod.castHom h (ZMod 12) (infraUnit L 1 0 + 3 * infraUnit L 1 1 + 5 * infraUnit L 1 2) = 3
    rw [a, b, c]
    simp only [mul_zero, add_zero, zero_add, mul_one, map_ofNat]
  · have a : infraUnit L 2 0 = 0 := infraUnit_apply_ne L (by decide)
    have b : infraUnit L 2 1 = 0 := infraUnit_apply_ne L (by decide)
    have c : infraUnit L 2 2 = 1 := infraUnit_apply_self L 2
    show ZMod.castHom h (ZMod 12) (infraUnit L 2 0 + 3 * infraUnit L 2 1 + 5 * infraUnit L 2 2) = 5
    rw [a, b, c]
    simp only [mul_zero, add_zero, zero_add, mul_one, map_ofNat]

/-- Finite check in `ℤ/12`: for an odd residue `r` exactly one of the six increments
`±1, ±3, ±5` (ordered `+1, -1, +3, -3, +5, -5`) cancels `r`. -/
theorem zeroField_sec_residue :
    ∀ r : ZMod 12, ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2) r ≠ 0 →
      ∃! k : Fin 6, r + (if k.val % 2 = 0 then (![1, 3, 5] : Fin 3 → ZMod 12) ⟨k.val / 2, by omega⟩
        else -(![1, 3, 5] : Fin 3 → ZMod 12) ⟨k.val / 2, by omega⟩) = 0 := by
  unfold ExistsUnique
  decide

/-- The code value of an odd site is an odd residue: its image in `ℤ/2` is not zero. -/
theorem zeroField_sec_phi_odd (L : ℕ) [NeZero L] (h : 12 ∣ L) (y : InfraSite L)
    (hy : y ∉ zeroField_evenSites L) :
    ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2) (zeroField_phi L h y) ≠ 0 := by
  have h2 : 2 ∣ L := Dvd.dvd.trans (by norm_num) h
  have hcomp : (ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2)).comp (ZMod.castHom h (ZMod 12)) =
      ZMod.castHom h2 (ZMod 2) := Subsingleton.elim _ _
  have hval : ∀ a : ZMod L, ZMod.castHom h2 (ZMod 2) a = ((a.val : ℕ) : ZMod 2) := fun a ↦ by
    rw [ZMod.castHom_apply, ZMod.natCast_val]
  have h3 : (3 : ZMod 2) = 1 := by decide
  have h5 : (5 : ZMod 2) = 1 := by decide
  have hodd : ¬ Even (∑ i, (y i).val) := by
    simpa [zeroField_evenSites] using hy
  have key : ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2) (zeroField_phi L h y) =
      ((∑ i, (y i).val : ℕ) : ZMod 2) := by
    unfold zeroField_phi
    rw [← RingHom.comp_apply, hcomp, map_add, map_add, map_mul, map_mul, map_ofNat, map_ofNat,
      h3, h5, one_mul, one_mul, hval, hval, hval, Fin.sum_univ_three]
    push_cast
    rfl
  rw [key]
  exact fun h0 ↦ hodd (ZMod.natCast_eq_zero_iff_even.1 h0)

/-- **(code)** every odd site has exactly one neighbour with `φ = 0`. -/
theorem zeroField_code_unique (L : ℕ) [NeZero L] (h : 12 ∣ L) (y : InfraSite L)
    (hy : y ∉ zeroField_evenSites L) :
    ∃! k : Fin 6, zeroField_phi L h (if k.val % 2 = 0 then y + infraUnit L ⟨k.val / 2, by omega⟩
      else y - infraUnit L ⟨k.val / 2, by omega⟩) = 0 := by
  have key : ∀ k : Fin 6, zeroField_phi L h (if k.val % 2 = 0 then
      y + infraUnit L ⟨k.val / 2, by omega⟩ else y - infraUnit L ⟨k.val / 2, by omega⟩) =
      zeroField_phi L h y + (if k.val % 2 = 0 then
        (![1, 3, 5] : Fin 3 → ZMod 12) ⟨k.val / 2, by omega⟩
        else -(![1, 3, 5] : Fin 3 → ZMod 12) ⟨k.val / 2, by omega⟩) := by
    intro k
    split_ifs
    · rw [zeroField_sec_phi_add, zeroField_sec_phi_unit]
    · rw [zeroField_sec_phi_sub, zeroField_sec_phi_unit, sub_eq_add_neg]
  refine (existsUnique_congr fun k ↦ ?_).mpr
    (zeroField_sec_residue _ (zeroField_sec_phi_odd L h y hy))
  rw [key k]

/-! ## The message form of the block weight -/

/-- Abstract message split: for `p, q > 0`, `2p = √(4pq) e^{b}` and `2q = √(4pq) e^{-b}` with
`b = log √(p/q)`. -/
theorem zeroField_sec_split {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    2 * p = Real.sqrt (4 * p * q) * Real.exp (Real.log (Real.sqrt (p / q))) ∧
      2 * q = Real.sqrt (4 * p * q) * Real.exp (-Real.log (Real.sqrt (p / q))) := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hA : Real.sqrt (4 * p * q) = 2 * Real.sqrt p * Real.sqrt q := by
    have h4 : 4 * p * q = (2 * Real.sqrt p * Real.sqrt q) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, hq2]
      ring
    rw [h4]
    exact Real.sqrt_sq (by positivity)
  have hr : Real.sqrt (p / q) = Real.sqrt p / Real.sqrt q := Real.sqrt_div hp.le q
  have hr0 : 0 < Real.sqrt (p / q) := Real.sqrt_pos.2 (div_pos hp hq)
  rw [Real.exp_neg, Real.exp_log hr0, hA, hr]
  constructor
  · field_simp
    rw [hp2]
  · field_simp
    rw [hq2]

/-- Per-factor message form: `2cosh(K(h ± 1)) = A_K(h) e^{± b_K(h)}`,
`A_K(h) = √(2cosh 2Kh + 2cosh 2K)`, `b_K(h) = artanh(tanh K tanh Kh)`. -/
theorem zeroField_sec_factor (K h : ℝ) :
    2 * Real.cosh (K * (h + 1)) =
        Real.sqrt (2 * Real.cosh (2 * K * h) + 2 * Real.cosh (2 * K)) *
          Real.exp (Real.artanh (Real.tanh K * Real.tanh (K * h))) ∧
      2 * Real.cosh (K * (h - 1)) =
        Real.sqrt (2 * Real.cosh (2 * K * h) + 2 * Real.cosh (2 * K)) *
          Real.exp (-Real.artanh (Real.tanh K * Real.tanh (K * h))) := by
  have hp0 : 0 < Real.cosh (K * (h + 1)) := Real.cosh_pos _
  have hq0 : 0 < Real.cosh (K * (h - 1)) := Real.cosh_pos _
  have hc1 : 0 < Real.cosh K := Real.cosh_pos _
  have hc2 : 0 < Real.cosh (K * h) := Real.cosh_pos _
  have hpe : Real.cosh (K * (h + 1)) =
      Real.cosh (K * h) * Real.cosh K + Real.sinh (K * h) * Real.sinh K := by
    rw [mul_add, mul_one, Real.cosh_add]
  have hqe : Real.cosh (K * (h - 1)) =
      Real.cosh (K * h) * Real.cosh K - Real.sinh (K * h) * Real.sinh K := by
    rw [mul_sub, mul_one, Real.cosh_sub]
  have hA : 2 * Real.cosh (2 * K * h) + 2 * Real.cosh (2 * K) =
      4 * Real.cosh (K * (h + 1)) * Real.cosh (K * (h - 1)) := by
    rw [show 2 * K * h = 2 * (K * h) by ring, Real.cosh_two_mul, Real.cosh_two_mul, hpe, hqe]
    linear_combination (2 - 4 * Real.cosh K ^ 2) * Real.cosh_sq (K * h) +
      (2 - 4 * (Real.sinh (K * h) ^ 2 + 1)) * Real.cosh_sq K
  have hx : (1 + Real.tanh K * Real.tanh (K * h)) / (1 - Real.tanh K * Real.tanh (K * h)) =
      Real.cosh (K * (h + 1)) / Real.cosh (K * (h - 1)) := by
    have hq1 : Real.cosh (K * h) * Real.cosh K - Real.sinh (K * h) * Real.sinh K ≠ 0 := by
      rw [← hqe]
      exact hq0.ne'
    have hq2 : Real.cosh K * Real.cosh (K * h) - Real.sinh K * Real.sinh (K * h) ≠ 0 := by
      rw [mul_comm (Real.cosh K), mul_comm (Real.sinh K)]
      exact hq1
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hpe, hqe]
    field_simp
  have hb : Real.artanh (Real.tanh K * Real.tanh (K * h)) =
      Real.log (Real.sqrt (Real.cosh (K * (h + 1)) / Real.cosh (K * (h - 1)))) := by
    rw [Real.artanh, hx]
  rw [hA, hb]
  exact zeroField_sec_split hp0 hq0

/-- **(message form)** `W_K = 2 Π A_K(H_i) cosh(Σ b_K(H_i))`, `A_K(h) = √(2cosh 2Kh + 2cosh 2K)`,
`b_K(h) = atanh(tanh K tanh Kh)`, every real `K`, `H`. -/
theorem zeroField_Wsecond_eq (K : ℝ) (H : Fin 6 → ℝ) :
    zeroField_Wsecond K H =
      2 * (∏ i, Real.sqrt (2 * Real.cosh (2 * K * H i) + 2 * Real.cosh (2 * K))) *
        Real.cosh (∑ i, Real.artanh (Real.tanh K * Real.tanh (K * H i))) := by
  have h1 : ∏ i, 2 * Real.cosh (K * (H i + 1)) =
      (∏ i, Real.sqrt (2 * Real.cosh (2 * K * H i) + 2 * Real.cosh (2 * K))) *
        Real.exp (∑ i, Real.artanh (Real.tanh K * Real.tanh (K * H i))) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (zeroField_sec_factor K (H i)).1
  have h2 : ∏ i, 2 * Real.cosh (K * (H i - 1)) =
      (∏ i, Real.sqrt (2 * Real.cosh (2 * K * H i) + 2 * Real.cosh (2 * K))) *
        Real.exp (-∑ i, Real.artanh (Real.tanh K * Real.tanh (K * H i))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (zeroField_sec_factor K (H i)).2
  rw [zeroField_Wsecond, h1, h2,
    Real.cosh_eq (∑ i, Real.artanh (Real.tanh K * Real.tanh (K * H i)))]
  ring

end

end Ising3D
