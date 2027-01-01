import Ising.Shared.Criticality.MeanField.Ineq

/-!
# Mean-field bound for the magnetization: averaging and the two monotonicity steps

Finite region `Λ ⊆ ℤ³`, `N = |Λ|`, `K = Σ_{x ∈ Λ} n_ext(x)` (`n_ext = adcsNExt Λ`),
`L(b, h) = log Z_Λ(b, h)`, `μ_x = ⟨σ_x⟩_{Λ,b,h}`. Let `U ≥ μ_y(b, h)` for all `y ∈ Λ` on the
rectangle `[b₀, b₁] × [0, h₁]`, and `φ_o(S) ≥ 1` for all `o ∈ S ⊆ Λ` and `b ∈ [b₀, b₁]`
(notes `IsingNonDFinite_data/evidence/c34_plan/mf_lt/NOTES_mf_lt.txt`, MF2–MF5, in the form
multiplied by `U`, which needs no positivity of `U`).

* `magMF_sum_dct` (averaging and linearisation `μ_o² ≤ U μ_o`): summing the differential
  inequality `magMF_dct_finite` over `o ∈ Λ`,
  `N - U Σ_o μ_o - b Σ_x n_ext(x) ∂_h μ_x ≤ U b Σ_o ∂_b μ_o`;
* `magMF_field_step` (monotonicity in `h` of
  `U (b ∂_b L + L) + b Σ_x n_ext(x) μ_x - N h`):
  `h₁ N - b K ≤ U (b (∂_b L(b, h₁) - ∂_b L(b, 0)) + L(b, h₁) - L(b, 0))`;
* `magMF_box_ineq` (monotonicity in `b` of `U b (L(b, h₁) - L(b, 0)) - N h₁ b + b² K / 2`):
  `(b₁ - b₀) h₁ N - (b₁² - b₀²) K / 2 ≤ U (b₁ Q(b₁) - b₀ Q(b₀))`, `Q(b) = L(b, h₁) - L(b, 0)`.
-/

open Finset

namespace Ising3D

/-- A function with a nonnegative derivative on `[a, c]` satisfies `f a ≤ f c`. -/
theorem magMF_le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Set.Icc a c, 0 ≤ f' x) : f a ≤ f c := by
  have hmono : MonotoneOn f (Set.Icc a c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a c)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hd x).deriv]
    exact h0 x (interior_subset hx)
  exact hmono (Set.left_mem_Icc.2 hac) (Set.right_mem_Icc.2 hac) hac

/-- The algebra of the averaging step: summing the inequalities
`(1 / b) (1 - μ_o²) - Σ_x n_x (G_{o,x} - μ_o μ_x) ≤ U D_o` over `o`, with `0 ≤ μ_o ≤ U` and `G`
symmetric, gives `N - U Σ_o μ_o - b Σ_x n_x Σ_o (G_{x,o} - μ_x μ_o) ≤ U b Σ_o D_o`. -/
theorem magMF_sum_dct_aux {ι : Type*} (s : Finset ι) {b U : ℝ} (hb : 0 < b) (μ n D : ι → ℝ)
    (G : ι → ι → ℝ) (hG : ∀ o x, G o x = G x o) (hμ0 : ∀ o ∈ s, 0 ≤ μ o)
    (hμU : ∀ o ∈ s, μ o ≤ U)
    (h : ∀ o ∈ s, 1 / b * (1 - μ o ^ 2) - ∑ x ∈ s, n x * (G o x - μ o * μ x) ≤ U * D o) :
    (s.card : ℝ) - U * ∑ o ∈ s, μ o - b * ∑ x ∈ s, n x * ∑ o ∈ s, (G x o - μ x * μ o) ≤
      U * (b * ∑ o ∈ s, D o) := by
  have hsum := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hsq : ∑ o ∈ s, μ o ^ 2 ≤ U * ∑ o ∈ s, μ o := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun o ho ↦ by nlinarith [hμ0 o ho, hμU o ho]
  have hcomm : ∑ o ∈ s, ∑ x ∈ s, n x * (G o x - μ o * μ x) =
      ∑ x ∈ s, n x * ∑ o ∈ s, (G x o - μ x * μ o) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [hG o x, mul_comm (μ o) (μ x)]
  rw [hcomm] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hb.le
  have e : b * (1 / b * ((s.card : ℝ) - ∑ o ∈ s, μ o ^ 2) -
      ∑ x ∈ s, n x * ∑ o ∈ s, (G x o - μ x * μ o)) =
      (s.card : ℝ) - ∑ o ∈ s, μ o ^ 2 - b * ∑ x ∈ s, n x * ∑ o ∈ s, (G x o - μ x * μ o) := by
    field_simp
  rw [e] at hmul
  linarith

/-- **The averaged differential inequality.** For `b > 0`, `h ≥ 0`, `U ≥ ⟨σ_y⟩_{Λ,b,h}` for all
`y ∈ Λ` and `φ_o(S) ≥ 1` for all `o ∈ S ⊆ Λ`:
`N - U Σ_o ⟨σ_o⟩ - b Σ_x n_ext(x) Σ_o (⟨σ_x σ_o⟩ - ⟨σ_x⟩ ⟨σ_o⟩)` is at most
`U b Σ_o Σ_e (⟨σ_o σ_e⟩ - ⟨σ_o⟩ ⟨σ_e⟩)`
(sum `magMF_dct_finite` over `o`, multiply by `b`, and use `0 ≤ ⟨σ_o⟩ ≤ U`, so that
`⟨σ_o⟩² ≤ U ⟨σ_o⟩`). -/
theorem magMF_sum_dct (Λ : Finset Site) {b h U : ℝ} (hb : 0 < b) (hh : 0 ≤ h)
    (hU : ∀ y ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ U)
    (hφ : ∀ o ∈ Λ, ∀ S ⊆ Λ, o ∈ S → 1 ≤ b * ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
      gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x)) :
    (Λ.card : ℝ) - U * ∑ o ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) -
        b * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
          ∑ o ∈ Λ, (gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x * spin S o) -
            gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x) *
              gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o)) ≤
      U * (b * ∑ o ∈ Λ, ∑ e ∈ bonds Λ,
        (gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * bondSpin e S) -
          gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) * gibbs Λ (fun _ ↦ b) h (bondSpin e))) := by
  exact magMF_sum_dct_aux Λ hb (fun o ↦ gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o))
    (fun x ↦ (adcsNExt Λ x : ℝ))
    (fun o ↦ ∑ e ∈ bonds Λ, (gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * bondSpin e S) -
      gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) * gibbs Λ (fun _ ↦ b) h (bondSpin e)))
    (fun o x ↦ gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * spin S x))
    (fun o x ↦ congrArg (gibbs Λ (fun _ ↦ b) h) (funext fun S ↦ mul_comm _ _))
    (fun o ho ↦ magMF_gibbs_spin_nonneg hb.le hh Λ ho) hU
    (fun o ho ↦ magMF_dct_finite ho hb hh hU (hφ o ho))

/-- **The field step.** For `b > 0`, `h₁ ≥ 0`, `U ≥ ⟨σ_y⟩_{Λ,b,h}` for all `y ∈ Λ` and
`h ∈ [0, h₁]`, and `φ_o(S) ≥ 1` for all `o ∈ S ⊆ Λ`:
`h₁ N - b K ≤ U (b (E(h₁) - E(0)) + L(h₁) - L(0))`, where `E(h) = Σ_e ⟨σ_e⟩_{Λ,b,h} = ∂_b L` and
`L(h) = log Z_Λ(b, h)`. The function
`h ↦ U (b E(h) + L(h)) + b Σ_x n_ext(x) ⟨σ_x⟩_{Λ,b,h} - N h` is nondecreasing on `[0, h₁]` by
`magMF_sum_dct`, and `Σ_x n_ext(x) (⟨σ_x⟩_{h₁} - ⟨σ_x⟩_0) ≤ K`. -/
theorem magMF_field_step (Λ : Finset Site) {b h₁ U : ℝ} (hb : 0 < b) (hh₁ : 0 ≤ h₁)
    (hU : ∀ h ∈ Set.Icc 0 h₁, ∀ y ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ U)
    (hφ : ∀ o ∈ Λ, ∀ S ⊆ Λ, o ∈ S → 1 ≤ b * ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
      gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x)) :
    h₁ * Λ.card - b * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) ≤
      U * (b * (∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ b) h₁ (bondSpin e) -
          ∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ b) 0 (bondSpin e)) +
        (Real.log (partitionFn Λ (fun _ ↦ b) h₁) - Real.log (partitionFn Λ (fun _ ↦ b) 0))) := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ ↦ U * (b * ∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ b) t (bondSpin e) +
          Real.log (partitionFn Λ (fun _ ↦ b) t)) +
        b * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x) -
        (Λ.card : ℝ) * t)
      (U * (b * ∑ e ∈ bonds Λ, ∑ x ∈ Λ,
            (gibbs Λ (fun _ ↦ b) t (fun S ↦ bondSpin e S * spin S x) -
              gibbs Λ (fun _ ↦ b) t (bondSpin e) * gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x)) +
          ∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x)) +
        b * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
          ∑ o ∈ Λ, (gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x * spin S o) -
            gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x) *
              gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S o)) -
        (Λ.card : ℝ) * 1) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ ∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ b) t (bondSpin e))
        (∑ e ∈ bonds Λ, ∑ x ∈ Λ,
          (gibbs Λ (fun _ ↦ b) t (fun S ↦ bondSpin e S * spin S x) -
            gibbs Λ (fun _ ↦ b) t (bondSpin e) *
              gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x))) t :=
      HasDerivAt.fun_sum fun e _ ↦ magMF_hasDerivAt_gibbs_field Λ (bondSpin e) b t
    have h2 := magMF_hasDerivAt_log_partitionFn_field Λ b t
    have h3 : HasDerivAt
        (fun t : ℝ ↦ ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x))
        (∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
          ∑ o ∈ Λ, (gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x * spin S o) -
            gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x) *
              gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S o))) t :=
      HasDerivAt.fun_sum fun x _ ↦
        (magMF_hasDerivAt_gibbs_field Λ (fun S ↦ spin S x) b t).const_mul (adcsNExt Λ x : ℝ)
    exact ((((h1.const_mul b).add h2).const_mul U).add (h3.const_mul b)).sub
      ((hasDerivAt_id t).const_mul (Λ.card : ℝ))
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) h₁, 0 ≤
      U * (b * ∑ e ∈ bonds Λ, ∑ x ∈ Λ,
            (gibbs Λ (fun _ ↦ b) t (fun S ↦ bondSpin e S * spin S x) -
              gibbs Λ (fun _ ↦ b) t (bondSpin e) * gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x)) +
          ∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x)) +
        b * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
          ∑ o ∈ Λ, (gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x * spin S o) -
            gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x) *
              gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S o)) -
        (Λ.card : ℝ) * 1 := by
    intro t ht
    have hs := magMF_sum_dct Λ hb ht.1 (hU t ht) hφ
    have hcomm : ∑ o ∈ Λ, ∑ e ∈ bonds Λ,
        (gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S o * bondSpin e S) -
          gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S o) * gibbs Λ (fun _ ↦ b) t (bondSpin e)) =
        ∑ e ∈ bonds Λ, ∑ x ∈ Λ,
          (gibbs Λ (fun _ ↦ b) t (fun S ↦ bondSpin e S * spin S x) -
            gibbs Λ (fun _ ↦ b) t (bondSpin e) *
              gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hf : (fun S : Finset Site ↦ spin S x * bondSpin e S) =
          fun S ↦ bondSpin e S * spin S x := funext fun S ↦ mul_comm _ _
      rw [hf, mul_comm (gibbs Λ (fun _ ↦ b) t (fun S ↦ spin S x))]
    rw [hcomm] at hs
    linarith
  have hle := magMF_le_of_hasDerivAt_nonneg hh₁ hd hnn
  have hM : ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * gibbs Λ (fun _ ↦ b) h₁ (fun S ↦ spin S x) -
      ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * gibbs Λ (fun _ ↦ b) 0 (fun S ↦ spin S x) ≤
      ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have h1 := magMF_gibbs_spin_le_one Λ b h₁ x
    have h0 := magMF_gibbs_spin_nonneg hb.le le_rfl Λ hx
    have hn0 : (0 : ℝ) ≤ (adcsNExt Λ x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hbM := mul_le_mul_of_nonneg_left hM hb.le
  simp only at hle
  linarith

/-- **The finite-volume endpoint inequality.** Let `0 < b₀ ≤ b₁`, `h₁ ≥ 0`,
`U ≥ ⟨σ_y⟩_{Λ,b,h}` for all `y ∈ Λ`, `b ∈ [b₀, b₁]`, `h ∈ [0, h₁]`, and `φ_o(S) ≥ 1` for all
`o ∈ S ⊆ Λ` and `b ∈ [b₀, b₁]`. Then, with `Q(b) = log Z_Λ(b, h₁) - log Z_Λ(b, 0)`,
`(b₁ - b₀) h₁ |Λ| - (b₁² - b₀²) / 2 · Σ_x n_ext(x) ≤ U (b₁ Q(b₁) - b₀ Q(b₀))`:
the function `b ↦ U b Q(b) - |Λ| h₁ b + b² K / 2` is nondecreasing on `[b₀, b₁]` by
`magMF_field_step` (`Q' = E(h₁) - E(0)`). -/
theorem magMF_box_ineq (Λ : Finset Site) {b₀ b₁ h₁ U : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁)
    (hh₁ : 0 ≤ h₁)
    (hU : ∀ b ∈ Set.Icc b₀ b₁, ∀ h ∈ Set.Icc 0 h₁, ∀ y ∈ Λ,
      gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ U)
    (hφ : ∀ b ∈ Set.Icc b₀ b₁, ∀ o ∈ Λ, ∀ S ⊆ Λ, o ∈ S →
      1 ≤ b * ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
        gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x)) :
    (b₁ - b₀) * h₁ * Λ.card - (b₁ ^ 2 - b₀ ^ 2) / 2 * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) ≤
      U * (b₁ * (Real.log (partitionFn Λ (fun _ ↦ b₁) h₁) -
            Real.log (partitionFn Λ (fun _ ↦ b₁) 0)) -
          b₀ * (Real.log (partitionFn Λ (fun _ ↦ b₀) h₁) -
            Real.log (partitionFn Λ (fun _ ↦ b₀) 0))) := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ ↦ U * (t * (Real.log (partitionFn Λ (fun _ ↦ t) h₁) -
          Real.log (partitionFn Λ (fun _ ↦ t) 0))) -
        ((Λ.card : ℝ) * h₁) * t + (∑ x ∈ Λ, (adcsNExt Λ x : ℝ)) / 2 * (t * t))
      (U * (1 * (Real.log (partitionFn Λ (fun _ ↦ t) h₁) -
            Real.log (partitionFn Λ (fun _ ↦ t) 0)) +
          t * (∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ t) h₁ (bondSpin e) -
            ∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ t) 0 (bondSpin e))) -
        ((Λ.card : ℝ) * h₁) * 1 + (∑ x ∈ Λ, (adcsNExt Λ x : ℝ)) / 2 * (1 * t + t * 1)) t := by
    intro t
    have h1 := magMF_hasDerivAt_log_partitionFn_coupling Λ t h₁
    have h0 := magMF_hasDerivAt_log_partitionFn_coupling Λ t 0
    have hid := hasDerivAt_id t
    exact ((((hid.mul (h1.sub h0)).const_mul U).sub
      (hid.const_mul ((Λ.card : ℝ) * h₁))).add
        ((hid.mul hid).const_mul ((∑ x ∈ Λ, (adcsNExt Λ x : ℝ)) / 2)))
  have hnn : ∀ t ∈ Set.Icc b₀ b₁, 0 ≤
      U * (1 * (Real.log (partitionFn Λ (fun _ ↦ t) h₁) -
            Real.log (partitionFn Λ (fun _ ↦ t) 0)) +
          t * (∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ t) h₁ (bondSpin e) -
            ∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ t) 0 (bondSpin e))) -
        ((Λ.card : ℝ) * h₁) * 1 + (∑ x ∈ Λ, (adcsNExt Λ x : ℝ)) / 2 * (1 * t + t * 1) := by
    intro t ht
    have hs := magMF_field_step Λ (hb₀.trans_le ht.1) hh₁ (hU t ht) (hφ t ht)
    linarith
  have hle := magMF_le_of_hasDerivAt_nonneg hb hd hnn
  simp only at hle
  linarith

end Ising3D
