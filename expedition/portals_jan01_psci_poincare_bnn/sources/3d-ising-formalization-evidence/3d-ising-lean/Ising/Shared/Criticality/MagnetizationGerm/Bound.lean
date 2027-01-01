import Ising.Shared.Criticality.MagnetizationGerm.Contour
import Ising.Shared.Criticality.MagnetizationGerm.Flip
import Ising.Shared.Criticality.Peierls.Bound

/-!
# Low-temperature germ of the magnetization, part 7: the uniform bound

For `|u| < e^{-184}`, uniformly in `M`, the partition polynomial `magGermZ M` does not vanish
at `u` and the ratio `magGermZp M / magGermZ M` is at most `2` in absolute value
(`magGerm_uniform`).

Write `u = x²` with `|x| ≤ e^{-92}`. By the contour representation `magGermXi_eq`, the two
polynomials are the partition functions of the contour gas of `cube M` with the bond weights
`x`, respectively `-x` on the ray from the origin to the shell and `x` elsewhere; the second
gas is the first one with the sign of the activity flipped on the contours crossing the ray an
odd number of times (`magGermOdd M`).

* `magGerm_crit`: the first gas satisfies Dobrushin's condition (activities `x^{|γ|}`, degree
  at most `81`), hence its partition function does not vanish (`magGermXi_ne_zero`);
* `magGerm_sum_odd_le`: the odd contours are contours separating `0` from `(M + 1) e₀`
  (`magGermOdd_subset_contours`), so the cost `Σ 2 |x|^{|γ|} e^{|N[γ]|}` of flipping them is at
  most `1/2` by the Peierls count of separating contours;
* `magGerm_norm_Xi_le`: by flip telescoping the second partition function is at most
  `e^{1/2} ≤ 2` times the first in absolute value.
-/

open Finset

namespace Ising3D

/-- The product of the bond weights `-x` on the ray and `x` elsewhere over a bond set `γ`:
the sign is the parity of the number of bonds of `γ` on the ray. -/
theorem magGerm_prod_ray (M : ℕ) (x : ℂ) (γ : Finset (Site × Fin 3)) :
    ∏ b ∈ γ, (if b ∈ magGermRay M then -x else x) =
      (-1) ^ (γ ∩ magGermRay M).card * x ^ γ.card := by
  have h : ∀ b ∈ γ, (if b ∈ magGermRay M then -x else x) =
      (if b ∈ magGermRay M then -1 else 1) * x := by
    intro b _
    split_ifs <;> ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter]

open Classical in
/-- The contours of `cube M` crossing the ray from `0` to the shell an odd number of times:
the connected plaquette-even sets of bonds touching `cube M` with an odd number of bonds on the
ray. -/
noncomputable def magGermOdd (M : ℕ) : Finset (Finset (Site × Fin 3)) :=
  (magGermR M).powerset.filter fun γ ↦
    (peierlsGraph.induce (γ : Set (Site × Fin 3))).Connected ∧
      peierlsPlaqEven (cube (M + 1)) γ ∧ Odd (γ ∩ magGermRay M).card

/-- Membership in the family of odd contours. -/
theorem magGerm_mem_odd {M : ℕ} {γ : Finset (Site × Fin 3)} :
    γ ∈ magGermOdd M ↔ γ ⊆ magGermR M ∧
      (peierlsGraph.induce (γ : Set (Site × Fin 3))).Connected ∧
        peierlsPlaqEven (cube (M + 1)) γ ∧ Odd (γ ∩ magGermRay M).card := by
  simp only [magGermOdd, Finset.mem_filter, Finset.mem_powerset]

/-- The odd contours are contours of `cube (M + 1)` separating `0` from `(M + 1) e₀`. -/
theorem magGermOdd_subset_contours (M : ℕ) :
    magGermOdd M ⊆ peierlsContours (M + 1) (M + 1) := by
  intro γ hγ
  obtain ⟨hR, hconn, heven, hodd⟩ := magGerm_mem_odd.1 hγ
  obtain ⟨A, hA, hcut⟩ := peierls_exists_cut_of_plaqEven (M + 1) γ
    (hR.trans (magGermR_subset_bonds M)) heven
  refine mem_peierlsContours.2 ⟨hconn, A, hA, hcut, magGerm_odd_ray_iff.1 ?_⟩
  rw [hcut]
  exact hodd

/-- A bond has at most `81` neighbours in the proximity graph inside any bond set. -/
theorem magGerm_degree_le (Λ : Finset (Site × Fin 3)) [DecidableRel peierlsGraph.Adj] :
    ∀ v ∈ Λ, (Λ.filter (peierlsGraph.Adj v)).card ≤ 81 :=
  fun v _ ↦ peierlsGraph_degree_le v _ fun _ hu ↦ (Finset.mem_filter.1 hu).2

/-- With the constant bond weight `x`, the activity of a set of `n` bonds is at most `|x|ⁿ` in
absolute value. -/
theorem magGermAct_const_norm_le (M : ℕ) (x : ℂ) (γ : Finset (Site × Fin 3)) :
    ‖magGermAct M (fun _ ↦ x) γ‖ ≤ ‖x‖ ^ γ.card := by
  rw [magGermAct]
  split_ifs
  · rw [Finset.prod_const, norm_pow]
  · rw [norm_zero]
    positivity

/-- The smallness condition of Dobrushin's criterion for degree `81` at `ρ = e^{-92}`:
`ρ · 81² · e^{82} = 6561 e^{-10} ≤ 1/2`. -/
theorem magGerm_exp_bound :
    Real.exp (-92) * ((81 : ℕ) : ℝ) ^ 2 * Real.exp (((81 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
  have h1 : Real.exp (-92) * Real.exp (81 + 1) = Real.exp (-10) := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp (-10) * Real.exp 10 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 := peierls_exp_ten_ge
  have h4 : 0 < Real.exp (-10) := Real.exp_pos _
  have h5 : Real.exp (-10) * 19683 ≤ 1 := by nlinarith
  push_cast
  calc Real.exp (-92) * 81 ^ 2 * Real.exp (81 + 1)
      = 6561 * (Real.exp (-92) * Real.exp (81 + 1)) := by ring
    _ = 6561 * Real.exp (-10) := by rw [h1]
    _ ≤ 1 / 2 := by linarith

/-- `e^{1/2} ≤ 2`. -/
theorem magGerm_exp_half_le : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]

/-- **Dobrushin's condition for the contour gas.** For `|x| ≤ e^{-92}` the contour gas of
`cube M` with the constant bond weight `x` satisfies Dobrushin's condition with `α = 1`,
uniformly in `M`. -/
theorem magGerm_crit (M : ℕ) {x : ℂ} (hx : ‖x‖ ≤ Real.exp (-92)) :
    ottPolymer_crit peierlsGraph (ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x))
      (magGermR M) 1 := by
  classical
  refine ottPolymer_crit_trunc_of_small peierlsGraph (Δ := 81) (by norm_num)
    (magGerm_degree_le _) (Real.exp_pos _).le magGerm_exp_bound _ fun γ _ _ ↦ ?_
  exact (magGermAct_const_norm_le M x γ).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)

/-- For `|x| ≤ e^{-92}` the partition function of the contour gas of `cube M` with the constant
bond weight `x` does not vanish. -/
theorem magGermXi_ne_zero (M : ℕ) {x : ℂ} (hx : ‖x‖ ≤ Real.exp (-92)) :
    magGermXi M (fun _ ↦ x) ≠ 0 :=
  ottPolymer_Xi_ne_zero peierlsGraph _ one_pos (magGerm_crit M hx) (Finset.Subset.refl _)

/-- **The cost of flipping the odd contours.** For `|x| ≤ e^{-92}`,
`Σ_γ 2 |x|^{|γ|} e^{|N[γ]|} ≤ 1/2`, the sum running over the odd contours of `cube M`: each term
is at most `2 e^{-10 |γ|}` (`|N[γ]| ≤ 82 |γ|`), and the odd contours are separating contours,
whose Peierls sum at `β = 5` is at most `1/4`. -/
theorem magGerm_sum_odd_le (M : ℕ) {x : ℂ} (hx : ‖x‖ ≤ Real.exp (-92)) :
    ∑ γ ∈ magGermOdd M, 2 * ‖ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x) γ‖ *
      Real.exp ((ottPolymer_nbhd peierlsGraph (magGermR M) γ).card) ≤ 1 / 2 := by
  classical
  have hterm : ∀ γ ∈ magGermOdd M,
      2 * ‖ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x) γ‖ *
        Real.exp ((ottPolymer_nbhd peierlsGraph (magGermR M) γ).card) ≤
      2 * Real.exp (-2 * 5 * γ.card) := by
    intro γ hγ
    obtain ⟨hR, hconn, -, -⟩ := magGerm_mem_odd.1 hγ
    have hN : ((ottPolymer_nbhd peierlsGraph (magGermR M) γ).card : ℝ) ≤ 82 * γ.card := by
      have h := ottPolymer_card_nbhd_le peierlsGraph (magGerm_degree_le (magGermR M)) hR
      have h' : ((ottPolymer_nbhd peierlsGraph (magGermR M) γ).card : ℝ) ≤
          ((81 + 1) * γ.card : ℕ) := by exact_mod_cast h
      push_cast at h'
      linarith
    have hw : ‖ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x) γ‖ ≤
        Real.exp (-92) ^ γ.card := by
      rw [ottPolymer_trunc_of_connected hconn]
      exact (magGermAct_const_norm_le M x γ).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
    have hexp : Real.exp (-92) ^ γ.card * Real.exp (82 * γ.card) =
        Real.exp (-2 * 5 * γ.card) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    calc 2 * ‖ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x) γ‖ *
          Real.exp ((ottPolymer_nbhd peierlsGraph (magGermR M) γ).card)
        ≤ 2 * Real.exp (-92) ^ γ.card * Real.exp (82 * γ.card) := by gcongr
      _ = 2 * Real.exp (-2 * 5 * γ.card) := by rw [mul_assoc, hexp]
  calc ∑ γ ∈ magGermOdd M, 2 * ‖ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x) γ‖ *
        Real.exp ((ottPolymer_nbhd peierlsGraph (magGermR M) γ).card)
      ≤ ∑ γ ∈ magGermOdd M, 2 * Real.exp (-2 * 5 * γ.card) := Finset.sum_le_sum hterm
    _ ≤ ∑ γ ∈ peierlsContours (M + 1) (M + 1), 2 * Real.exp (-2 * 5 * γ.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (magGermOdd_subset_contours M)
          fun _ _ _ ↦ by positivity
    _ = 2 * ∑ γ ∈ peierlsContours (M + 1) (M + 1), Real.exp (-2 * 5 * γ.card) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left (peierls_sum_contours_le le_rfl le_rfl) (by norm_num)
    _ = 1 / 2 := by norm_num

/-- The contour gas with the bond weights `-x` on the ray and `x` elsewhere is the gas with
the constant bond weight `x` with the sign of the activity flipped on the odd contours. -/
theorem magGerm_trunc_ray_eq (M : ℕ) (x : ℂ) :
    ottPolymer_trunc peierlsGraph (magGermAct M fun b ↦ if b ∈ magGermRay M then -x else x) =
      fun γ ↦ if γ ∈ magGermOdd M then
        -ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x) γ
        else ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x) γ := by
  funext γ
  by_cases hc : (peierlsGraph.induce (γ : Set (Site × Fin 3))).Connected
  · rw [ottPolymer_trunc_of_connected hc, ottPolymer_trunc_of_connected hc, magGermAct,
      magGermAct]
    by_cases hcond : γ ⊆ magGermR M ∧ peierlsPlaqEven (cube (M + 1)) γ
    · simp only [hcond, and_self, ↓reduceIte]
      rw [magGerm_prod_ray, Finset.prod_const]
      by_cases hodd : Odd (γ ∩ magGermRay M).card
      · have hmem : γ ∈ magGermOdd M := magGerm_mem_odd.2 ⟨hcond.1, hc, hcond.2, hodd⟩
        simp only [hmem, ↓reduceIte, hodd.neg_one_pow]
        ring
      · have hmem : γ ∉ magGermOdd M := fun h ↦ hodd (magGerm_mem_odd.1 h).2.2.2
        simp only [hmem, ↓reduceIte, (Nat.not_odd_iff_even.1 hodd).neg_one_pow, one_mul]
    · have hmem : γ ∉ magGermOdd M := fun h ↦
        hcond ⟨(magGerm_mem_odd.1 h).1, (magGerm_mem_odd.1 h).2.2.1⟩
      simp only [hcond, hmem, ↓reduceIte]
  · have hmem : γ ∉ magGermOdd M := fun h ↦ hc (magGerm_mem_odd.1 h).2.1
    rw [ottPolymer_trunc_of_not_connected hc, ottPolymer_trunc_of_not_connected hc]
    simp only [hmem, ↓reduceIte]

/-- **Flipping the sign on the ray.** For `|x| ≤ e^{-92}`, the partition function of the
contour gas of `cube M` with the bond weights `-x` on the ray and `x` elsewhere is at most
twice, in absolute value, the one with the constant bond weight `x`. -/
theorem magGerm_norm_Xi_le (M : ℕ) {x : ℂ} (hx : ‖x‖ ≤ Real.exp (-92)) :
    ‖magGermXi M (fun b ↦ if b ∈ magGermRay M then -x else x)‖ ≤
      2 * ‖magGermXi M (fun _ ↦ x)‖ := by
  have hflip := magGerm_flip_finset_le peierlsGraph
    (ottPolymer_trunc peierlsGraph (magGermAct M fun _ ↦ x)) (magGerm_crit M hx) (magGermOdd M)
    (fun γ hγ ↦ ⟨(magGerm_mem_odd.1 hγ).1,
      magGerm_nonempty_of_connected (magGerm_mem_odd.1 hγ).2.1⟩)
  rw [← magGerm_trunc_ray_eq] at hflip
  refine hflip.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Real.exp_le_exp.2 (magGerm_sum_odd_le M hx)).trans magGerm_exp_half_le

/-- **Uniform bound.** For every `M` and every complex `u` with `|u| < e^{-184}`, the partition
polynomial `magGermZ M` does not vanish at `u`, and the ratio of `magGermZp M` to `magGermZ M`
at `u` is at most `2` in absolute value. -/
theorem magGerm_uniform (M : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (Real.exp (-184))) :
    ((magGermZ M).map (Int.castRingHom ℂ)).eval z ≠ 0 ∧
      ‖((magGermZp M).map (Int.castRingHom ℂ)).eval z /
        ((magGermZ M).map (Int.castRingHom ℂ)).eval z‖ ≤ 2 := by
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  have hx : ‖x‖ ≤ Real.exp (-92) := by
    rw [mem_ball_zero_iff, norm_pow] at hz
    have h184 : Real.exp (-184) = Real.exp (-92) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h184] at hz
    exact (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hz).le
  have hZ : ((magGermZ M).map (Int.castRingHom ℂ)).eval (x ^ 2) = magGermXi M (fun _ ↦ x) := by
    rw [magGermZ_eval_sq, magGermXi_eq]
    exact Finset.sum_congr rfl fun T _ ↦ (Finset.prod_const _).symm
  have hZp : ((magGermZp M).map (Int.castRingHom ℂ)).eval (x ^ 2) =
      magGermXi M (fun b ↦ if b ∈ magGermRay M then -x else x) := by
    rw [magGermZp_eval_sq, magGermXi_eq]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hiff := magGerm_odd_ray_iff_zero_mem (Finset.mem_powerset.1 hT)
    rw [magGerm_prod_ray]
    by_cases h0 : (0 : Site) ∈ T
    · simp only [h0, ↓reduceIte, (hiff.2 h0).neg_one_pow]
    · have heven : Even (peierlsCut (cube (M + 1)) T ∩ magGermRay M).card :=
        Nat.not_odd_iff_even.1 fun h ↦ h0 (hiff.1 h)
      simp only [h0, ↓reduceIte, heven.neg_one_pow]
  rw [hZ, hZp]
  have hne := magGermXi_ne_zero M hx
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
  exact magGerm_norm_Xi_le M hx

end Ising3D
