import Ising.Shared.Pressure.Anisotropic.Definitions
import Ising.Shared.Pressure.LeeYang.LeeYangCircle

/-!
# The Lee–Yang theorem for a finite graph with edge-dependent weights

Let `Λ` be a finite set of vertices and `G` a finite family of edges with end points
`s e, t e ∈ Λ` (loops and parallel edges allowed) and weights `a e ∈ [-1, 1]`. The multi-affine
polynomial

`Σ_{S ⊆ Λ} (Π_{x ∈ S} z_x) Π_{e ∈ ∂S} a_e`

does not vanish when all `|z_x| < 1` (`anisoBS_mv_ne_zero`): Asano contraction, one edge at a
time, with the per-edge step `asano_step` of `LeeYangCircle.lean`. Consequently the generating
polynomial `anisoBS_setPoly Λ W` of the cut weight `W(S) = Π_{e ∈ ∂S} a_e` has no zero in the
open unit disc (`anisoBS_setPoly_aeval_ne_zero`).
-/

open scoped Polynomial

namespace Ising3D

/-- The multivariate cut polynomial `Σ_{S ⊆ Λ} (Π_{x ∈ S} z_x) Π_{e ∈ ∂S} a_e` of the graph with
vertex set `Λ`, edges `G`, end-point maps `s`, `t` and edge weights `a`. -/
noncomputable def anisoBS_mv {α ι : Type*} [DecidableEq α] (Λ : Finset α) (G : Finset ι)
    (s t : ι → α) (a : ι → ℝ) (z : α → ℂ) : ℂ :=
  ∑ S ∈ Λ.powerset, (∏ x ∈ S, z x) *
    ∏ e ∈ G.filter (fun e ↦ ¬(s e ∈ S ↔ t e ∈ S)), (a e : ℂ)

/-- Pulling the factors at two distinct points `u`, `v` out of a product over a finite set. -/
theorem anisoBS_prod_eq_ite_mul_ite_mul {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → ℂ) {u v : α} (huv : u ≠ v) :
    ∏ x ∈ S, w x = (if u ∈ S then w u else 1) * (if v ∈ S then w v else 1) *
      ∏ x ∈ S, (if x = u ∨ x = v then 1 else w x) := by
  rw [← Finset.prod_ite_eq' S u w, ← Finset.prod_ite_eq' S v w, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hu : x = u
  · subst hu
    simp [huv]
  · by_cases hv : x = v
    · simp [hv, Ne.symm huv]
    · simp [hu, hv]

/-- **Lee–Yang, multivariate form with edge-dependent weights.** If every edge of `G` has both
ends in `Λ` and weight of modulus at most `1`, the multivariate cut polynomial does not vanish
on the open polydisc. -/
theorem anisoBS_mv_ne_zero {α ι : Type*} [DecidableEq α] (Λ : Finset α) (G : Finset ι)
    (s t : ι → α) (a : ι → ℝ) (hG : ∀ e ∈ G, s e ∈ Λ ∧ t e ∈ Λ) (ha : ∀ e ∈ G, |a e| ≤ 1)
    (z : α → ℂ) (hz : ∀ x ∈ Λ, ‖z x‖ < 1) : anisoBS_mv Λ G s t a z ≠ 0 := by
  classical
  induction G using Finset.induction_on generalizing z with
  | empty =>
    simp only [anisoBS_mv, Finset.filter_empty, Finset.prod_empty, mul_one,
      ← Finset.prod_one_add]
    refine Finset.prod_ne_zero_iff.2 fun x hx h0 ↦ ?_
    have h1 : z x = -1 := by linear_combination h0
    have h2 := hz x hx
    rw [h1, norm_neg, norm_one] at h2
    exact lt_irrefl _ h2
  | insert b G hb ih =>
    have hbΛ := hG b (Finset.mem_insert_self b G)
    have ih' := ih (fun e he ↦ hG e (Finset.mem_insert_of_mem he))
      (fun e he ↦ ha e (Finset.mem_insert_of_mem he))
    have hab := ha b (Finset.mem_insert_self b G)
    by_cases huv : s b = t b
    · -- a loop is never cut
      have hfil : ∀ S : Finset α, (insert b G).filter (fun e ↦ ¬(s e ∈ S ↔ t e ∈ S)) =
          G.filter (fun e ↦ ¬(s e ∈ S ↔ t e ∈ S)) := by
        intro S
        rw [Finset.filter_insert, ite_eq_right (by rw [huv]; simp)]
      have : anisoBS_mv Λ (insert b G) s t a z = anisoBS_mv Λ G s t a z := by
        simp only [anisoBS_mv, hfil]
      rw [this]
      exact ih' z hz
    obtain ⟨A, B, C, D, hABCD⟩ := exists_biaffine_form Λ.powerset
      (fun S ↦ (∏ x ∈ S, if x = s b ∨ x = t b then 1 else z x) *
        ∏ e ∈ G.filter (fun e ↦ ¬(s e ∈ S ↔ t e ∈ S)), (a e : ℂ))
      (fun S ↦ s b ∈ S) (fun S ↦ t b ∈ S)
    have key : ∀ p q : ℂ, anisoBS_mv Λ G s t a
        (Function.update (Function.update z (s b) p) (t b) q) =
        A + B * p + C * q + D * p * q := by
      intro p q
      have := hABCD p q 1
      simp only [ite_self, mul_one, one_mul] at this
      rw [← this, anisoBS_mv]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [anisoBS_prod_eq_ite_mul_ite_mul S _ huv, Function.update_self,
        Function.update_of_ne huv, Function.update_self]
      have hp : (∏ x ∈ S, if x = s b ∨ x = t b then 1 else
          Function.update (Function.update z (s b) p) (t b) q x) =
          ∏ x ∈ S, if x = s b ∨ x = t b then 1 else z x := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        split_ifs with hx
        · rfl
        · rw [Function.update_of_ne (not_or.1 hx).2, Function.update_of_ne (not_or.1 hx).1]
      rw [hp]
      ring
    have key' : anisoBS_mv Λ (insert b G) s t a z =
        A + a b * B * z (s b) + a b * C * z (t b) + D * z (s b) * z (t b) := by
      rw [← hABCD, anisoBS_mv]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [anisoBS_prod_eq_ite_mul_ite_mul S _ huv, Finset.filter_insert]
      by_cases h : s b ∈ S ↔ t b ∈ S
      · rw [ite_eq_right (not_not.2 h), ite_eq_left h]
        ring
      · rw [ite_eq_left h, ite_eq_right h,
          Finset.prod_insert fun hm ↦ hb (Finset.mem_filter.1 hm).1]
        ring
    rw [key']
    refine asano_step hab (fun p q hp hq ↦ ?_) (hz _ hbΛ.1) (hz _ hbΛ.2)
    rw [← key]
    refine ih' _ fun x hx ↦ ?_
    simp only [Function.update_apply]
    split_ifs
    · exact hq
    · exact hp
    · exact hz x hx

/-- **Lee–Yang circle theorem for a cut weight.** If the set weight `W` is the product of the
edge weights `a e ∈ [-1, 1]` over the edges cut by `S`, the generating polynomial
`Σ_{S ⊆ Λ} W(S) z^{|S|}` has no zero in the open unit disc. -/
theorem anisoBS_setPoly_aeval_ne_zero {α ι : Type*} [DecidableEq α] (Λ : Finset α)
    (G : Finset ι) (s t : ι → α) (a : ι → ℝ) (hG : ∀ e ∈ G, s e ∈ Λ ∧ t e ∈ Λ)
    (ha : ∀ e ∈ G, |a e| ≤ 1) (W : Finset α → ℝ)
    (hW : ∀ S ⊆ Λ, W S = ∏ e ∈ G.filter (fun e ↦ ¬(s e ∈ S ↔ t e ∈ S)), a e) (z : ℂ)
    (hz : ‖z‖ < 1) : Polynomial.aeval z (anisoBS_setPoly Λ W) ≠ 0 := by
  convert anisoBS_mv_ne_zero Λ G s t a hG ha (fun _ ↦ z) (fun _ _ ↦ hz) using 1
  rw [anisoBS_setPoly, map_sum, anisoBS_mv]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Polynomial.aeval_monomial, Finset.prod_const, hW S (Finset.mem_powerset.1 hS),
    Complex.coe_algebraMap, Complex.ofReal_prod, mul_comm]

end Ising3D
