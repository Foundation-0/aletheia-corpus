import Ising.PaperII.ClosedForms.Automaticity.Pow
import Ising.PaperII.ClosedForms.Frobenius.Log
import Ising.PaperII.ClosedForms.Decomposition.Stab

/-!
# Stage NoGoE, part 2: the normal form of `[zⁿ] z log S_L` modulo `2^k`

Let `L = 2n + 3` and `S_L = Haf W_L / Pf A_L = 1 + 2c`, `c ∈ z ℤ⟦z⟧` (`noGoD_S_two`). Stage NoGoD
gives `[z^m] log S_L = L³ [z^m] F_int` for `2m < L` (`noGoD_log_S`), and stage NoGoC gives, modulo
`2^k`, `[z^m] log(1 + 2c) = ∑_{1 ≤ l ≤ 2k} ((-1)^(l+1) 2^l / l) [z^m] c^l`
(`noGoC_log_one_add_two`).

The marked identity modulo `2^(k+1)` (`cubAJ_ratio_mod`) gives `S_L ≡ 1 + B_{k+1}` with
`B_{k+1} = 2 c_{k+1}` (`cubAJ_B_two_mul`), hence `c ≡ c_{k+1} (mod 2^k)` (`noGoE_half_congr`) and
`[z^m] c^l ≡ [z^m] c_{k+1}^l (mod 2^k)` (`noGoC_coeff_pow_congr`). Finally
`[z^m] B_{k+1}^l = 2^l [z^m] c_{k+1}^l`, so the residue of `[z^m] c_{k+1}^l` modulo `2^k` is the
exact quotient by `2^l` of the residue of `[z^m] B_{k+1}^l` modulo `2^(k+l)`: this is the output
map `noGoE_div` (`noGoE_div_spec`).

With `m = n - 1`, that is with the series `z F_int` and `z B_{k+1}^l` (whose coefficients are
the object of `NoGoEPow.lean`), this is `noGoE_normal_form`. The case `n = 0` reads `0 = 0`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- Exact division by `2^l` as an output map `ℤ/2^(k+l) → ℤ/2^k`. -/
def noGoE_div (k l : ℕ) (x : ZMod (2 ^ (k + l))) : ZMod (2 ^ k) :=
  ((x.val / 2 ^ l : ℕ) : ZMod (2 ^ k))

/-- Exact division on residues. -/
theorem noGoE_div_spec (k l : ℕ) (a : ℤ) :
    noGoE_div k l ((2 ^ l * a : ℤ) : ZMod (2 ^ (k + l))) = (a : ZMod (2 ^ k)) := by
  have h2 : (0 : ℤ) ≤ a % 2 ^ k := Int.emod_nonneg _ (by positivity)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h2
  have hval : (((2 ^ l * a : ℤ) : ZMod (2 ^ (k + l))).val : ℤ) = ((2 ^ l * r : ℕ) : ℤ) := by
    rw [ZMod.val_intCast]
    push_cast
    rw [← hr, pow_add, mul_comm ((2 : ℤ) ^ k) (2 ^ l),
      Int.mul_emod_mul_of_pos _ _ (by positivity)]
  have hv : ((2 ^ l * a : ℤ) : ZMod (2 ^ (k + l))).val = 2 ^ l * r := by
    exact_mod_cast hval
  have hr2 : ((r : ℕ) : ZMod (2 ^ k)) = (a : ZMod (2 ^ k)) := by
    have h3 := ZMod.intCast_mod a (2 ^ k)
    push_cast at h3
    rw [hr] at h3
    exact_mod_cast h3
  rw [noGoE_div, hv, Nat.mul_div_cancel_left _ (by positivity), hr2]

/-- The output map `noGoE_div` sends `0` to `0`. -/
theorem noGoE_div_zero (k l : ℕ) : noGoE_div k l 0 = 0 := by
  have h := noGoE_div_spec k l 0
  simpa using h

/-- A number of `2 ℤ_(2)` lies in `ℤ_(2)`. -/
theorem noGoE_mem_of_twoDvd {q : ℚ} (h : noGoC_TwoDvd q) : q ∈ noGoC_Z2 := by
  have e : q = 2 * (q / 2) := by ring
  rw [e]
  exact Subring.mul_mem _ (ofNat_mem noGoC_Z2 2) h

/-- Halving a congruence: if `1 + 2c ≡ 1 + 2c' (mod 2^(k+1))` coefficientwise, then
`c ≡ c' (mod 2^k)` coefficientwise. -/
theorem noGoE_half_congr (c c' : PowerSeries ℤ) (k : ℕ)
    (h : PowerSeries.map (Int.castRingHom (ZMod (2 ^ (k + 1)))) (1 + 2 * c) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ (k + 1)))) (1 + 2 * c')) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) c =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) c' := by
  ext n
  rw [two_mul, two_mul] at h
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_map, map_add, eq_intCast] at hn ⊢
  rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add, ← Int.cast_add,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at hn
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨d, hd⟩ := hn
  refine ⟨d, ?_⟩
  push_cast at hd ⊢
  rw [pow_succ] at hd
  linarith

/-- `[zⁿ] (2c)^l = 2^l [zⁿ] c^l`. -/
theorem noGoE_coeff_two_mul_pow (c : PowerSeries ℤ) (l n : ℕ) :
    PowerSeries.coeff n ((2 * c) ^ l) = 2 ^ l * PowerSeries.coeff n (c ^ l) := by
  have h : ((2 : PowerSeries ℤ) * c) ^ l = PowerSeries.C ((2 : ℤ) ^ l) * c ^ l := by
    rw [mul_pow, map_pow, map_ofNat]
  rw [h, PowerSeries.coeff_C_mul]

/-- **Normal form of `[zⁿ] z log S_L` modulo `2^k`**, `L = 2n + 3`: a combination, with
constants of `ℤ_(2)` and finitely many shapes depending on `k` only, of the residues of
`[zⁿ] z B_{k+1}^l`, `1 ≤ l ≤ 2k`. -/
theorem noGoE_normal_form (k n : ℕ) :
    noGoC_res k (((2 * n + 3 : ℕ) : ℚ) ^ 3 *
        PowerSeries.coeff n (PowerSeries.X * noGoD_Fint)) =
      ∑ l ∈ Icc 1 (2 * k), noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) *
        noGoE_div k l ((PowerSeries.coeff n
          (PowerSeries.X * cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) (k + 1) ^ l) : ℤ) :
            ZMod (2 ^ (k + l))) := by
  rcases n with _ | m
  · have h0 : noGoC_res k (0 : ℚ) = 0 := by
      have h := noGoC_res_intCast k 0
      simpa using h
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, h0]
    refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
    rw [PowerSeries.coeff_zero_X_mul, Int.cast_zero, noGoE_div_zero, mul_zero]
  · have hL : 3 ≤ 2 * (m + 1) + 3 := by omega
    obtain ⟨c, hc0, hc⟩ := noGoD_S_two (2 * (m + 1) + 3) hL
    have hlog := noGoD_log_S (2 * (m + 1) + 3) hL m (by omega)
    have hmap : PowerSeries.map (Int.castRingHom ℚ) (noGoD_S (2 * (m + 1) + 3)) - 1 =
        PowerSeries.map (Int.castRingHom ℚ) (2 * c) := by
      rw [hc, map_add, map_one, add_sub_cancel_left]
    rw [hmap] at hlog
    -- the congruence `c ≡ c_{k+1} (mod 2^k)`
    have h0 : PowerSeries.constantCoeff
        (cubAI_Pf (cubAI_signMat (cubAN_W (m + 1)) (cubAK_eps (2 * (m + 1) + 3)))) = 1 :=
      cubAK_constantCoeff_Pf_AL (2 * (m + 1) + 3)
    have hr := cubAJ_ratio_mod (cubAN_W (m + 1)) (cubAK_eps (2 * (m + 1) + 3)) h0 (k + 1)
    have hS : cubAI_Haf (cubAN_W (m + 1)) * Ring.inverse
        (cubAI_Pf (cubAI_signMat (cubAN_W (m + 1)) (cubAK_eps (2 * (m + 1) + 3)))) =
        noGoD_S (2 * (m + 1) + 3) := rfl
    have hB := cubAJ_B_two_mul (cubAN_W (m + 1)) (cubAK_eps (2 * (m + 1) + 3)) (k + 1)
    set c' : PowerSeries ℤ := ∑ D ∈ (cubAJ_markSet (cubAN_W (m + 1))
        (cubAK_eps (2 * (m + 1) + 3))).powerset.filter (fun D ↦ 1 ≤ D.card ∧ D.card < k + 1),
      -((-2) ^ (D.card - 1) * cubAJ_J
        (cubAI_signMat (cubAN_W (m + 1)) (cubAK_eps (2 * (m + 1) + 3))) D) with hc'
    rw [hS, hc, hB] at hr
    have hcc := noGoE_half_congr c c' k hr
    rw [PowerSeries.coeff_succ_X_mul, ← hlog, (noGoC_log_one_add_two c hc0 k m).2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PowerSeries.coeff_succ_X_mul, hB, noGoE_coeff_two_mul_pow, noGoE_div_spec,
      noGoC_coeff_pow_congr c c' k hcc l m]

end Ising3D
