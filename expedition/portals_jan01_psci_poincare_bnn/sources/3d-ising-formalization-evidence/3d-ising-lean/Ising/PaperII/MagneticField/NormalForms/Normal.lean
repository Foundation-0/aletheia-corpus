import Ising.PaperII.MagneticField.NormalForms.AlgMul
import Ising.PaperII.MagneticField.NormalForms.Slot
import Ising.PaperII.MagneticField.NormalForms.SlotSum
import Ising.PaperII.MagneticField.NormalForms.Expand
import Ising.PaperII.MagneticField.NormalForms.Extract

/-!
# Stage ExAM: the joint normal form of the field logarithmic derivatives modulo `2^p`

Assembly of the normal-form theorem of the proof of Theorem `field:local-auto` (b) of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex l.4087-4089).
For every `p`, every Euler derivative `𝒟 = x_i ∂_{x_i}` (`i = 0`: `v∂_v`, `i = 1`: `q∂_q`) and
all `(m, k)`, with `L = 2m + 5`,

  `[v^m q^k] 𝒟P_L/P_L ≡ ∑_{T ∈ exAM_terms p i} ∑_{x : (m, k, x) ∈ S_T}
      coef_T · ∏_a ĝ_{lab_T a}(arg_{T,a}(m, k, x))   (mod 2^p)`,

with finitely many explicit terms `T` (depending on `p` and `i` only), affine relations `S_T`
and affine arguments of rational coefficient arrays (`exAM_normal_form`), and the bounds
required by the bounded affine summation theorem with two retained indices
(`exAM_terms_WF`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The sum of a `flatMap` is the sum of the sums of the blocks. -/
theorem exAM_nm_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The members of `exAM_wset p ℓ` have all entries after the first `≥ 1` and total `< p`. -/
theorem exAM_nm_mem_wset {p ℓ : ℕ} {w : Fin (ℓ + 1) → ℕ} (hw : w ∈ exAM_wset p ℓ) :
    (∀ j : Fin ℓ, 1 ≤ w j.succ) ∧ ∑ j, w j < p := by
  rw [exAM_wset, mem_filter] at hw
  exact hw.2

/-- The family of the correction factors of one term of the expansion is well formed. -/
theorem exAM_nm_rest_WF (p ℓ : ℕ) (w : Fin (ℓ + 1) → ℕ) :
    ∀ T ∈ exAM_famProd ℓ (fun j ↦ exAM_fam p none (w j.succ)), exAM_ssWF T :=
  exAM_famWF_prod ℓ _ fun j ↦ exAM_fam_WF p none (w j.succ)

/-- The slot sums of `𝒟P_L/P_L` are well formed. -/
theorem exAM_slotFam_WF (p : ℕ) (i : Fin 2) : ∀ T ∈ exAM_slotFam p i, exAM_ssWF T := by
  intro T hT
  rw [exAM_slotFam, List.mem_flatMap] at hT
  obtain ⟨c, -, hT⟩ := hT
  exact exAM_famWF_scale _
    (exAM_famWF_mul (exAM_fam_WF p (some i) (c.2 0)) (exAM_nm_rest_WF p c.1 c.2)) T hT

/-- The value of the slot sums of `𝒟P_L/P_L` on the torus of size `L = 2n + 5` is `𝒟P_L/P_L`
in `R_p⟦v, q⟧` (equation `field:logder-correction` with the corrected sums written as slot
sums). -/
theorem exAM_slotFam_val (p : ℕ) (i : Fin 2) (n : ℕ) :
    exAM_famVal (exAM_slotFam p i) n =
      exAL_euler i (exAL_Pp p (2 * n + 5)) * Ring.inverse (exAL_Pp p (2 * n + 5)) := by
  rw [exAM_lhs_decomp p (2 * n + 5) (by omega) i, exAM_slotFam, exAM_famVal_flatMap,
    Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [exAM_famVal_scale _
      (exAM_famWF_mul (exAM_fam_WF p (some i) (c.2 0)) (exAM_nm_rest_WF p c.1 c.2)),
    exAM_famVal_mul (exAM_fam_WF p (some i) (c.2 0)) (exAM_nm_rest_WF p c.1 c.2),
    exAM_famVal_prod _ _ (fun j ↦ exAM_fam_WF p none (c.2 j.succ)), exAM_fam_val]
  simp only [exAM_fam_val, map_pow, map_neg, map_one]

/-- The coefficient of `v^m q^k`, `n = (m, k)`, of the value of a well-formed slot sum on the
torus of size `L = 2m + 5` is the sum of the values of the terms of its full expansion. -/
theorem exAM_nm_coeff_ss (p : ℕ) {T : exAM_SS p} (hT : exAM_ssWF T) (n : Fin 2 → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n) (exAM_ssVal T (n 0)) =
      (((exAM_ssExpand p T).flatMap exAM_exFam).map fun U ↦ exAM_termVal U n).sum := by
  rw [← exAM_ssExpand_val p hT, exAM_famVal, map_list_sum, List.map_map, List.map_flatMap,
    exAM_nm_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun T' hT' ↦ ?_)
  exact exAM_exFam_val T' (exAM_ssExpand_WF p hT T' hT') (exAM_ssExpand_kind p T T' hT') n

/-- Every normal-form term satisfies the bounds of `exAM_termWF`: on the fibre of `(m, k)`
every summed variable is at most `4 (1 + m + k)` and every array argument is at most
`9 (1 + m + k)`. -/
theorem exAM_terms_WF (p : ℕ) (i : Fin 2) : ∀ U ∈ exAM_terms p i, exAM_termWF U := by
  intro U hU
  rw [exAM_terms, List.mem_flatMap] at hU
  obtain ⟨T, hT, hU⟩ := hU
  rw [List.mem_flatMap] at hU
  obtain ⟨T', hT', hU⟩ := hU
  exact exAM_exFam_WF T' (exAM_ssExpand_WF p (exAM_slotFam_WF p i T hT) T' hT') U hU

/-- **The joint normal form in `R_p⟦v, q⟧`.** For all `p`, `i` and `n = (m, k)`, with
`L = 2m + 5`, the coefficient of `v^m q^k` of `𝒟P_L/P_L` (`𝒟 = x_i ∂_{x_i}`) in
`(ℤ/2^p)⟦v, q⟧` is the sum over the explicit finite list `exAM_terms p i` of the bounded affine
sums `∑_{x : (m, k, x) ∈ S_T} coef_T · ∏_a ĝ_{lab_T a}(arg_{T,a}(m, k, x))`. -/
theorem exAM_normal_form_mod (p : ℕ) (i : Fin 2) (n : Fin 2 → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (exAL_euler i (exAL_Pp p (2 * n 0 + 5)) * Ring.inverse (exAL_Pp p (2 * n 0 + 5))) =
      exAM_nf p i n := by
  rw [← exAM_slotFam_val, exAM_famVal, map_list_sum, List.map_map, exAM_nf, exAM_terms,
    List.map_flatMap, exAM_nm_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun T hT ↦ ?_)
  exact exAM_nm_coeff_ss p (exAM_slotFam_WF p i T hT) n

/-- **The joint normal form of the field logarithmic derivatives modulo `2^p`.** For all `p`,
`i` and `n = (m, k)`, with `L = 2m + 5`: the residue modulo `2^p` of the coefficient of
`v^m q^k` of the integral series `𝒟P_L/P_L` (`exAL_logderZ L i`, whose image over `ℚ` is
`𝒟 log P_L`) is the normal form `exAM_nf p i (m, k)`. -/
theorem exAM_normal_form (p : ℕ) (i : Fin 2) (n : Fin 2 → ℕ) :
    ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n) (exAL_logderZ (2 * n 0 + 5) i) : ℤ) :
        ZMod (2 ^ p)) = exAM_nf p i n := by
  rw [← exAM_normal_form_mod, ← exAL_logderZ_mod, MvPowerSeries.coeff_map]
  rfl

/-- `L = 2m + 5` is odd, hence a unit modulo `2^p`. -/
theorem exAM_isUnit_L (p m : ℕ) : IsUnit ((2 * m + 5 : ℕ) : ZMod (2 ^ p)) := by
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right p ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  omega

/-- **The normalised coefficients in normal form.** If the integer `c` is the normalised
coefficient `L^{-3} [v^m q^k] 𝒟 log P_L`, i.e. `c · L³ = [v^m q^k] 𝒟P_L/P_L` with
`L = 2m + 5`, then `c ≡ nf · (L⁻¹)³ (mod 2^p)`, with `L⁻¹` the inverse of the unit `L` of
`ℤ/2^p` (tex l.4089: `L` is odd, so multiplication by `L^{-3}` is periodic modulo `2^p`). -/
theorem exAM_normal_form_normalised (p : ℕ) (i : Fin 2) (n : Fin 2 → ℕ) (c : ℤ)
    (hc : c * ((2 * n 0 + 5 : ℕ) : ℤ) ^ 3 =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n) (exAL_logderZ (2 * n 0 + 5) i)) :
    (c : ZMod (2 ^ p)) = exAM_nf p i n * (((2 * n 0 + 5 : ℕ) : ZMod (2 ^ p))⁻¹) ^ 3 := by
  have hu := exAM_isUnit_L p (n 0)
  have h1 : ((2 * n 0 + 5 : ℕ) : ZMod (2 ^ p)) * ((2 * n 0 + 5 : ℕ) : ZMod (2 ^ p))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu
  rw [← exAM_normal_form, ← hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_assoc,
    ← mul_pow, h1, one_pow, mul_one]

end Ising3D
