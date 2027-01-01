import Ising.PaperII.Automata.NormalForms.Normal

/-!
# Stage AN: entry point (Theorem `mod:automaticity`, proof part 1, tex l.2785-2973)

Stage AN of `manuscript/cubic_ising_ams.tex` ("Arithmetic and finite-volume representations for
the cubic Ising pressure") makes explicit the first part of the proof of Theorem
`mod:automaticity` (inventory entry I76, part 1): the residue of `[zⁿ] z P_{T_L}'/P_{T_L}`,
`L = L_n = 2n + 3`, modulo `2^p` is a finite sum, over terms independent of `n`, of affine-
constrained sums of products of Green coefficients. The paper's proof is a sketch at this point;
the statement below is the explicit normal-form theorem that the automaticity argument (stage AO)
consumes.

* `cubAN_main_I76`: the normal form, its bounds, the energy form and the identification of the
  Green arrays with the rational coefficient arrays of stage AL.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- **[I76, part 1] Normal form of the torus Euler logarithmic derivative modulo `2^p`**
(proof of Theorem `mod:automaticity`, tex l.2785-2973). For every `p`:

1. (normal form) for every `n`, with `L = 2n + 3` and `P_{T_L} = torusHtPoly L`,
   `[zⁿ] z P_{T_L}'/P_{T_L} mod 2^p = ∑_{T ∈ cubAN_terms p} ∑_{x ∈ ℕ^{d_T} : (n, x) ∈ S_T}
   coef_T · mult_T(n, x) · ∏_{a < g_T} ĝ_{lab_T a}(arg_{T,a}(n, x))`, where the list
   `cubAN_terms p` does not depend on `n`, each `S_T = T.rel` is an affine relation
   (Definition `mod:def-affine-relation`, stage AM), `mult_T` (the Euler multiplier) and the four
   arguments `arg_{T,a}` (degree `ν_a` and the shifted spatial indices `r_a + ν_a`, windings in
   `{-1, 0, 1}³`) are affine forms in `(n, x)`, and `ĝ_{αβ}` is the coefficient array of the
   ordinary Green matrix `Ĝ_{αβ}` extended by zero to negative indices;
2. (bounds) every term has fibre bound `x_i ≤ 2(n + 1)`, multiplier in `[0, n]`, Green arguments
   at most `5(n + 1)`, at most `max 1 (2(p - 1))` Green factors and `d = 4g` variables;
3. (energy) if `E_n = k ∈ ℤ`, then `k (2n + 3)³ ≡` the normal form (mod `2^p`), and `2n + 3` is
   a unit modulo `2^p` (eq. `mod:eq-bulk-torus`);
4. (Green arrays) on `ℕ⁴`, `ĝ_{αβ} mod 2^p` is the coefficient array `cubAL_ratArray` of
   `adj(Â)_{αβ} / det Â` (Theorem `mod:thm-rational`, stage AL). -/
theorem cubAN_main_I76 (p : ℕ) :
    (∀ n : ℕ,
      PowerSeries.coeff n (PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
          (PowerSeries.X * PowerSeries.derivative (torusHtPoly (2 * n + 3) : PowerSeries ℤ) *
            Ring.inverse (torusHtPoly (2 * n + 3) : PowerSeries ℤ))) =
        ((cubAN_terms p).map fun T ↦
          cubAM_affSum T.rel (fun m ↦ ((T.coef * cubAM_formEval T.mult m *
            ∏ a, cubAN_ghat (T.lab a) fun j ↦ cubAM_formEval (T.arg a j) m : ℤ) :
              ZMod (2 ^ p))) n).sum) ∧
    (∀ T ∈ cubAN_terms p,
      (∀ (n : ℕ) (x : Fin T.d → ℕ), cubAM_Holds T.rel (Fin.cons n x) →
        (∀ i, x i ≤ 2 * (n + 1)) ∧
          (0 ≤ cubAM_formEval T.mult (Fin.cons n x) ∧
            cubAM_formEval T.mult (Fin.cons n x) ≤ n) ∧
          ∀ a j, cubAM_formEval (T.arg a j) (Fin.cons n x) ≤ 5 * (n + 1)) ∧
      T.g ≤ max 1 (2 * (p - 1)) ∧ T.d = 4 * T.g) ∧
    (∀ (n : ℕ) (k : ℤ), cubAB_E n = k →
      (k : ZMod (2 ^ p)) * ((2 * n + 3 : ℕ) : ZMod (2 ^ p)) ^ 3 = cubAN_nf p n) ∧
    (∀ n : ℕ, IsUnit ((2 * n + 3 : ℕ) : ZMod (2 ^ p))) ∧
    (∀ (α β : Fin 18) (y : Fin 4 → ℕ),
      ((cubAN_ghat (α, β) fun j ↦ (y j : ℤ) : ℤ) : ZMod (2 ^ p)) =
        cubAL_ratArray (cubAK_Ahat.adjugate α β) cubAK_Ahat.det p y) :=
  ⟨fun n ↦ cubAN_normal_form p n, fun T hT ↦ cubAN_terms_WF p T hT,
    fun n k hk ↦ cubAN_energy_nf p n k hk, fun n ↦ cubAN_isUnit_L p n,
    fun α β y ↦ cubAN_ghat_ratArray α β p y⟩

end Ising3D
