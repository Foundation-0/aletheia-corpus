import Ising.PaperII.ClosedForms.Decomposition.Period
import Ising.PaperII.ClosedForms.Frobenius.Log
import Ising.PaperII.Automata.GreenFunctions.Main
import Ising.PaperII.Automata.NormalForms.Marked
import Ising.PaperII.Automata.MarkedSupports.Euler
import Ising.PaperII.Cubic.Correlations.Euler

/-!
# Stage NoGoD: the ratio `S_L = Haf W_L / Pf A_L` and the interacting part `F_int`

On the decorated torus of size `L ≥ 3` the even-subgraph polynomial factors as
`P_{T_L} = Haf W_L = Pf A_L · S_L` (`noGoD_torus_eq`) with `S_L ∈ 1 + 2 z ℤ⟦z⟧` (`noGoD_S_two`,
from the marked identity modulo `2`, `cubAJ_ratio_mod`). Taking logarithms over `ℚ`:

* `noGoD_coeff_log_Pf`: `[zⁿ] log Pf A_L = L³ [zⁿ] F_pf` for `n < L` (the Euler form is
  `noGoD_pf_euler`);
* `torusHt_coeff_graphLog_eq` (library): `[zⁿ] log P_{T_L} = L³ [zⁿ] F₃` for `n < L`, `L ≥ 3`;
* `noGoD_log_S`: hence `[zⁿ] log S_L = L³ [zⁿ] F_int` for `L ≥ 3` and `2n < L`;
* `noGoD_Fint_two`: at the odd size `L = 2n + 3`, the coefficients of `log(1 + 2c)` lie in
  `2 ℤ_(2)` (`noGoC_log_one_add_two`) and `L³` is odd, so `F_int ∈ 2 ℤ_(2)⟦z⟧`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The ratio `S_L` -/

/-- `B_1 = 0`: there is no set `D` of marks with `1 ≤ |D| < 1`. -/
theorem noGoD_B_one {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (W : Matrix V V R) (ε : V → V → ℤˣ) : cubAJ_B W ε 1 = 0 := by
  unfold cubAJ_B
  exact Finset.sum_eq_zero fun D hD ↦ absurd (Finset.mem_filter.mp hD).2 (by omega)

/-- `Pf A_L` is a unit of `ℤ⟦z⟧`. -/
theorem noGoD_isUnit_Pf (L : ℕ) [NeZero L] :
    IsUnit (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) :=
  cubAJ_isUnit_Pf _ (cubAK_constantCoeff_Pf_AL L)

/-- `S_L(0) = 1` for `L ≥ 3`. -/
theorem noGoD_constantCoeff_S (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    PowerSeries.constantCoeff (noGoD_S L) = 1 := by
  have h1 := congrArg PowerSeries.constantCoeff
    (Ring.mul_inverse_cancel _ (noGoD_isUnit_Pf L))
  rw [map_mul, cubAK_constantCoeff_Pf_AL, one_mul, map_one] at h1
  rw [noGoD_S, map_mul, h1, mul_one, (cubAK_main_I61 L hL).1,
    cubAN_mk_constantCoeff_torusHtPoly]

/-- `P_{T_L} = Pf A_L · S_L` for `L ≥ 3`. -/
theorem noGoD_torus_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (torusHtPoly L : PowerSeries ℤ) =
      cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X) * noGoD_S L := by
  rw [noGoD_S, mul_left_comm, Ring.mul_inverse_cancel _ (noGoD_isUnit_Pf L), mul_one,
    (cubAK_main_I61 L hL).1]

/-- `S_L ∈ 1 + 2 z ℤ⟦z⟧` for `L ≥ 3` (from `Pf A ≡ Haf W (mod 2)`, or from the marked
identity). -/
theorem noGoD_S_two (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ∃ c : PowerSeries ℤ, PowerSeries.constantCoeff c = 0 ∧ noGoD_S L = 1 + 2 * c := by
  have hmod : PowerSeries.map (Int.castRingHom (ZMod (2 ^ 1))) (noGoD_S L) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ 1)))
        (1 + cubAJ_B (cubAK_WL (PowerSeries ℤ) L PowerSeries.X) (cubAK_eps L) 1) :=
    cubAJ_ratio_mod (cubAK_WL (PowerSeries ℤ) L PowerSeries.X) (cubAK_eps L)
      (cubAK_constantCoeff_Pf_AL L) 1
  rw [noGoD_B_one, add_zero] at hmod
  have hdvd : ∀ n, (2 : ℤ) ∣ PowerSeries.coeff n (noGoD_S L - 1) := by
    intro n
    have h := congrArg (PowerSeries.coeff n) hmod
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub, ← map_sub,
      eq_intCast] at h
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    simpa using h2
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff n (noGoD_S L - 1) / 2, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, noGoD_constantCoeff_S L hL,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, sub_self, Int.zero_ediv]
  · ext n
    rw [map_add, two_mul, map_add, PowerSeries.coeff_mk, ← two_mul,
      Int.mul_ediv_cancel' (hdvd n), map_sub]
    ring

/-! ### Logarithms over `ℚ` -/

/-- `[zⁿ] log Pf A_L = L³ [zⁿ] F_pf` for `n < L`: the logarithm of the Pfaffian stabilises
below degree `L`. -/
theorem noGoD_coeff_log_Pf (L : ℕ) [NeZero L] (n : ℕ) (hn : n < L) :
    PowerSeries.coeff n ((PowerSeries.log ℚ).subst
        (PowerSeries.map (Int.castRingHom ℚ)
          (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) - 1)) =
      (L : ℚ) ^ 3 * PowerSeries.coeff n noGoD_Fpf := by
  set Pf : PowerSeries ℤ := cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X) with hPf
  set Q : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) Pf with hQ
  have hQ1 : PowerSeries.constantCoeff Q = 1 := by
    rw [hQ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hPf, cubAK_constantCoeff_Pf_AL, map_one]
  have hg : PowerSeries.constantCoeff (Q - 1) = 0 := by rw [map_sub, hQ1, map_one, sub_self]
  rcases n with _ | k
  · have h0 : PowerSeries.constantCoeff
        ((PowerSeries.log ℚ).subst (Q - 1) : PowerSeries ℚ) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hg _ PowerSeries.constantCoeff_log
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, noGoD_Fpf, PowerSeries.coeff_mk]
    simp
  · have hd := cubAC_derivative_log_mul hg
    rw [add_sub_cancel, map_sub, Derivation.map_one_eq_zero, sub_zero] at hd
    have hinv : Q * PowerSeries.map (Int.castRingHom ℚ) (Ring.inverse Pf) = 1 := by
      rw [hQ, ← map_mul, Ring.mul_inverse_cancel _ (noGoD_isUnit_Pf L), map_one]
    have hX : PowerSeries.X *
        PowerSeries.derivative ((PowerSeries.log ℚ).subst (Q - 1) : PowerSeries ℚ) =
        PowerSeries.map (Int.castRingHom ℚ)
          (PowerSeries.X * PowerSeries.derivative Pf * Ring.inverse Pf) := by
      rw [map_mul, map_mul, PowerSeries.map_X, ← cubAJ_derivative_map, ← hQ, ← hd]
      calc PowerSeries.X *
            PowerSeries.derivative ((PowerSeries.log ℚ).subst (Q - 1) : PowerSeries ℚ)
          = PowerSeries.X *
              PowerSeries.derivative ((PowerSeries.log ℚ).subst (Q - 1) : PowerSeries ℚ) *
                (Q * PowerSeries.map (Int.castRingHom ℚ) (Ring.inverse Pf)) := by
            rw [hinv, mul_one]
        _ = _ := by ring
    have h1 := cubAC_coeff_X_mul_derivative ((PowerSeries.log ℚ).subst (Q - 1)) (k + 1)
    rw [hX, PowerSeries.coeff_map, eq_intCast] at h1
    have h2 := congrArg (Int.cast : ℤ → ℚ) (noGoD_pf_euler L k hn)
    push_cast at h1 h2
    rw [h1] at h2
    rw [noGoD_Fpf, PowerSeries.coeff_mk]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    linarith

/-- **Stabilisation of the interacting part**: for `L ≥ 3` and `2n < L`,
`[zⁿ] log S_L = L³ [zⁿ] F_int`. -/
theorem noGoD_log_S (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 2 * n < L) :
    PowerSeries.coeff n ((PowerSeries.log ℚ).subst
        (PowerSeries.map (Int.castRingHom ℚ) (noGoD_S L) - 1)) =
      (L : ℚ) ^ 3 * PowerSeries.coeff n noGoD_Fint := by
  set Q : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ)
    (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) with hQ
  set S : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (noGoD_S L) with hS
  have hQ1 : PowerSeries.constantCoeff Q = 1 := by
    rw [hQ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, cubAK_constantCoeff_Pf_AL, map_one]
  have hS1 : PowerSeries.constantCoeff S = 1 := by
    rw [hS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, noGoD_constantCoeff_S L hL, map_one]
  have hmul : torusHtGraphSeries (infraEdges L) = Q * S := by
    rw [← torusHt_map_poly, noGoD_torus_eq L hL, map_mul]
  have hlog : torusHtGraphLog (infraEdges L) =
      (PowerSeries.log ℚ).subst (Q - 1) + (PowerSeries.log ℚ).subst (S - 1) := by
    rw [torusHtGraphLog, hmul]
    exact cubAA_log_mul (σ := Unit) (R := ℚ) hQ1 hS1
  have h3 := torusHt_coeff_graphLog_eq hL n (by omega)
  rw [hlog, map_add, hQ, noGoD_coeff_log_Pf L n (by omega), ← cubAB_F3_eq, map_nsmul,
    nsmul_eq_mul, Nat.cast_pow] at h3
  rw [noGoD_Fint, map_sub, mul_sub]
  linarith

/-- **`F_int ∈ 2 ℤ_(2)⟦z⟧`.** -/
theorem noGoD_Fint_two (n : ℕ) : noGoC_TwoDvd (PowerSeries.coeff n noGoD_Fint) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  obtain ⟨c, hc0, hS⟩ := noGoD_S_two (2 * n + 3) (by omega)
  have hlog := noGoD_log_S (2 * n + 3) (by omega) n (by omega)
  have h2 := (noGoC_log_one_add_two c hc0 0 n).1
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (noGoD_S (2 * n + 3)) - 1 =
      PowerSeries.map (Int.castRingHom ℚ) (2 * c) := by
    rw [hS, map_add, map_one, add_sub_cancel_left]
  rw [hmap] at hlog
  rw [hlog] at h2
  unfold noGoC_TwoDvd at h2 ⊢
  have hodd : Odd ((2 * n + 3) ^ 3) := Odd.pow ⟨n + 1, by ring⟩
  have hinv : ((1 : ℤ) : ℚ) / ((2 * n + 3) ^ 3 : ℕ) ∈ noGoC_Z2 := noGoC_div_mem_Z2 1 hodd
  have h := mul_mem hinv h2
  have hL0 : (((2 * n + 3 : ℕ) : ℚ)) ^ 3 ≠ 0 := by positivity
  convert h using 1
  push_cast
  field_simp

end Ising3D
