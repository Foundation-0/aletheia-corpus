import Ising.PaperII.ClosedForms.Automaticity.Log

/-!
# Stage NoGoE (leaf): the interacting part `F_int` is `2`-automatic modulo every `2^k`

`F_int = F₃ - F_pf` (`noGoD_Fint`) is the part of the isotropic zero-field series of the cubic
lattice that is not the Onsager-type term `½ TM log det 𝒜`. Stage NoGoD shows
`F_int ∈ 2 ℤ_(2)⟦z⟧` (`noGoD_Fint_two`). This file proves that for every `k` the sequence of
residues `n ↦ [zⁿ] F_int mod 2^k` has a finite binary kernel.

* `noGoE_shift_formula`: by the normal form `noGoE_normal_form` and the inverse of
  `L_n³ = (2n + 3)³` modulo `2^k` (`cubAO_Linv`), the residue of `[zⁿ] z F_int` is
  `L_n^{-3} ∑_{1 ≤ l ≤ 2k} res((-1)^(l+1) 2^l / l) · div_l([zⁿ] z B_{k+1}^l mod 2^(k+l))`.
* `noGoE_shift_isAuto`: each sequence `n ↦ [zⁿ] z B_{k+1}^l mod 2^(k+l)` is automatic
  (`noGoE_pow_isAuto`), the exact division and the multiplication by a constant are output maps,
  `n ↦ L_n^{-3}` is periodic, and automatic sequences are closed under finite sums and
  products.
* `noGoE_Fint_autoMod`: the shift `n ↦ n + 1` (`noGoC_isAuto_shift`) removes the factor `z`.

Only existence of finite kernels is proved; no automaton is written down and no bound on the
number of states is claimed.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The coefficients of `z F_int` lie in `ℤ_(2)`. -/
theorem noGoE_shift_mem (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * noGoD_Fint) ∈ noGoC_Z2 := by
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_X_mul]
    exact Subring.zero_mem _
  · rw [PowerSeries.coeff_succ_X_mul]
    exact noGoE_mem_of_twoDvd (noGoD_Fint_two m)

/-- The residue of `L_n³`, `L_n = 2n + 3`, is the cube of the residue of `L_n`. -/
theorem noGoE_res_L (k n : ℕ) :
    noGoC_res k (((2 * n + 3 : ℕ) : ℚ) ^ 3) = ((2 * n + 3 : ℕ) : ZMod (2 ^ k)) ^ 3 := by
  have h := noGoC_res_intCast k (((2 * n + 3 : ℕ) : ℤ) ^ 3)
  push_cast at h ⊢
  exact h

/-- The residue of `[zⁿ] z F_int` modulo `2^k`: the normal form of `noGoE_normal_form`
multiplied by the periodic factor `L_n^{-3} mod 2^k`. -/
theorem noGoE_shift_formula (k n : ℕ) :
    noGoC_res k (PowerSeries.coeff n (PowerSeries.X * noGoD_Fint)) =
      cubAO_Linv k n * ∑ l ∈ Icc 1 (2 * k), noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) *
        noGoE_div k l ((PowerSeries.coeff n
          (PowerSeries.X * cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) (k + 1) ^ l) : ℤ) :
            ZMod (2 ^ (k + l))) := by
  have hL : ((2 * n + 3 : ℕ) : ℚ) ^ 3 ∈ noGoC_Z2 :=
    Subring.pow_mem _ (natCast_mem noGoC_Z2 (2 * n + 3)) 3
  rw [← noGoE_normal_form k n, noGoC_res_mul k hL (noGoE_shift_mem n), noGoE_res_L,
    ← mul_assoc, mul_comm (cubAO_Linv k n), cubAO_L_mul_Linv, one_mul]

/-- `n ↦ [zⁿ] z F_int mod 2^k` is automatic. -/
theorem noGoE_shift_isAuto (k : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦
      noGoC_res k (PowerSeries.coeff n (PowerSeries.X * noGoD_Fint))) := by
  have h1 : cubAL_IsAuto (cubAL_ofSeq (cubAO_Linv k)) :=
    cubAL_isAuto_of_gen _ _ (cubAO_LinvSys_gen k)
  have h2 : ∀ l ∈ Icc 1 (2 * k), cubAL_IsAuto (cubAL_ofSeq fun n ↦
      noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) *
        noGoE_div k l ((PowerSeries.coeff n
          (PowerSeries.X * cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) (k + 1) ^ l) : ℤ) :
            ZMod (2 ^ (k + l)))) := fun l _ ↦
    cubAL_isAuto_comp
      (fun x : ZMod (2 ^ (k + l)) ↦ noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) * noGoE_div k l x)
      (noGoE_pow_isAuto (k + 1) l (k + l))
  have h3 := cubAL_isAuto_finset_sum (Icc 1 (2 * k)) _ h2
  have h4 := cubAL_isAuto_map₂ (fun x y : ZMod (2 ^ k) ↦ x * y) h1 h3
  convert h4 using 1
  funext x
  simp only [cubAL_ofSeq, Finset.sum_apply]
  exact noGoE_shift_formula k (x 0)

/-- `n ↦ [zⁿ] F_int mod 2^k` is automatic. -/
theorem noGoE_Fint_isAuto (k : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦ noGoC_res k (PowerSeries.coeff n noGoD_Fint)) := by
  have h := noGoC_isAuto_shift _ (noGoE_shift_isAuto k)
  simpa only [PowerSeries.coeff_succ_X_mul] using h

/-- **The interacting part is `2`-integral and `2`-automatic modulo every power of two.** -/
theorem noGoE_Fint_autoMod : noGoC_AutoMod fun n ↦ PowerSeries.coeff n noGoD_Fint :=
  ⟨fun n ↦ noGoE_mem_of_twoDvd (noGoD_Fint_two n), noGoE_Fint_isAuto⟩

end Ising3D
