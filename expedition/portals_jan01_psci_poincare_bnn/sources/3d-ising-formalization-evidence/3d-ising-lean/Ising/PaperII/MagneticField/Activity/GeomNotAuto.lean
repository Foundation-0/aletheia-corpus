import Ising.PaperII.MagneticField.Activity.GeomParity
import Ising.PaperII.Automata.AffineSums.Main

/-!
# Stage ExAO: the density array is not jointly 2-automatic (tex 4128)

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4128
(inventory J132): "By (field:exposed), the nonzero parity support has finite fibers, but for
odd `ℓ` contains `(6ℓ², ℓ³)`, with unbounded ratio. Thus the density array in `(w, ζ)` is not
jointly 2-automatic modulo two, and reduction modulo two excludes it at every higher binary
precision."

The array is `(m, n) ↦ c_{m,n}` on `ℕ²` (index `0` is the thermal order `m`, the power of
`w`; index `1` is the field order `n`, the power of `ζ`), and "jointly 2-automatic" is the
finiteness of the binary kernel, `cubAL_IsAuto`. The generic pumping lemma is stage ExAD
(`exAD_not_isAuto_of_unbounded`, `exAD_not_isAuto_of_map`); its two inputs are
`exAO_parity_fibre_finite` (support law) and `exAO_parity_unbounded` (parity of the exposed
coefficients at the odd sides `ℓ = 14C + 1`).

Final statements: `exAO_density_not_auto_two` (modulo two), `exAO_density_not_auto` (modulo
`2^p`, `p ≥ 1`), `exAO_density_not_auto_int` (the integer array).
-/

set_option autoImplicit false

namespace Ising3D

/-- The nonzero parity support of the density array has finite fibres over the first index:
`c_{m,n}` is even (indeed zero) for `n > m³`. -/
theorem exAO_parity_fibre_finite (m : ℕ) :
    {n : ℕ | ((exAO_c m n : ℤ) : ZMod 2) ≠ 0}.Finite := by
  refine (Set.finite_Iic (m ^ 3)).subset fun n hn ↦ ?_
  rw [Set.mem_Iic]
  by_contra hlt
  rw [not_le] at hlt
  apply hn
  have hsq : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  rw [exAO_support m n (by omega), Int.cast_zero]

/-- The nonzero parity support of the density array has unbounded ratio `n / (m + 1)`: for
every `C` it contains the point `(6ℓ², ℓ³)` with the odd side `ℓ = 14C + 1`, and
`C (6ℓ² + 1) < ℓ³`. -/
theorem exAO_parity_unbounded (C : ℕ) :
    ∃ z : Fin 2 → ℕ, ((exAO_c (z 0) (z 1) : ℤ) : ZMod 2) ≠ 0 ∧ C * (z 0 + 1) < z 1 := by
  refine ⟨![6 * (14 * C + 1) ^ 2, (14 * C + 1) ^ 3], ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [exAO_exposed_odd (14 * C + 1) ⟨7 * C, by ring⟩]
    exact one_ne_zero
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : 1 ≤ (14 * C + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : (14 * C + 1) ^ 3 = 14 * (C * (14 * C + 1) ^ 2) + (14 * C + 1) ^ 2 := by ring
    have h3 : C ≤ C * (14 * C + 1) ^ 2 := Nat.le_mul_of_pos_right C (by omega)
    have h4 : C * (6 * (14 * C + 1) ^ 2 + 1) = 6 * (C * (14 * C + 1) ^ 2) + C := by ring
    omega

/-- **The density array is not jointly 2-automatic modulo two** (paper tex 4128, inventory
J132): the array `(m, n) ↦ c_{m,n} mod 2` has an infinite binary kernel. -/
theorem exAO_density_not_auto_two :
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod 2)) :=
  exAD_not_isAuto_of_unbounded _ (fun m ↦ exAO_parity_fibre_finite m) exAO_parity_unbounded

/-- **The density array is not jointly 2-automatic at any binary precision** (paper tex 4128,
inventory J132; plan name `exAO_density_not_auto`): for every `p ≥ 1` the array
`(m, n) ↦ c_{m,n} mod 2^p` has an infinite binary kernel, because its reduction modulo two
has. -/
theorem exAO_density_not_auto (p : ℕ) (hp : 1 ≤ p) :
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod (2 ^ p))) := by
  have hdvd : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
  refine exAD_not_isAuto_of_map (ZMod.castHom hdvd (ZMod 2)) _ (fun m ↦ ?_) (fun C ↦ ?_)
  · simp only [map_intCast]
    exact exAO_parity_fibre_finite m
  · obtain ⟨z, hz, hlt⟩ := exAO_parity_unbounded C
    exact ⟨z, by simpa only [map_intCast] using hz, hlt⟩

/-- The integer density array `(m, n) ↦ c_{m,n}` has an infinite binary kernel (same reduction
modulo two). -/
theorem exAO_density_not_auto_int :
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ exAO_c (z 0) (z 1)) :=
  exAD_not_isAuto_of_map (fun x : ℤ ↦ (x : ZMod 2)) _
    (fun m ↦ exAO_parity_fibre_finite m) exAO_parity_unbounded

end Ising3D
