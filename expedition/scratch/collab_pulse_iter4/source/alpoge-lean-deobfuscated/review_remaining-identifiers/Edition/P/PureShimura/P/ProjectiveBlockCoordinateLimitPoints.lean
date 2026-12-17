/- Reading edition
Shows that a point annihilated by every polynomial vanishing on affine block coordinates
of a family, with nonzero leading entry, is itself the block coordinate of some family
member.
-/

import P.PureShimura.I.IntegralLinearCombinationExistence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.LevelReduction
open MvPolynomial W W.Closure4 A K

def logDeriv2 {e : ℕ} (s : Fin (e + 1) → ℂ) (a G : ℂ) (m : ℕ) (o : Option (Option (Fin e))) : ℂ :=
  o.elim (G / s 0 ^ m) (·.elim (a / s 0) fun j => s j.succ / s 0)

theorem eq_zero_of_vanishes_on_affine_chart {α : Type} {Y : Set α} {e : ℕ} {s : α → Fin (e + 1) → ℂ} (h : IsNondegenerate2 Y s) (F : MvPolynomial (Fin e) ℂ)
    (k : ∀ x ∈ Y, s x 0 ≠ 0 → eval (fun j => s x j.succ / s x 0) F = 0) : F = 0 := by
  obtain ⟨N, R, a, b⟩ : ∃ N, ∃ R : MvPolynomial (Fin (e + 1)) ℂ, R.IsHomogeneous N ∧ ∀ x : Fin (e + 1) → ℂ, x 0 ≠ 0 →
      eval x R = x 0 ^ N * eval (fun j => x j.succ / x 0) F := by
    clear k
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ a, by simp⟩
    | add _ _ p q =>
      obtain ⟨N, R, a, b⟩ := p
      obtain ⟨N', R', a', b'⟩ := q
      exact ⟨N + N', _, (a.mul (isHomogeneous_X_pow 0 N')).add ((isHomogeneous_X_pow 0 N).mul a'), fun x u => by
        simp only [map_add, map_mul, map_pow, eval_X, b x u, b' x u]; ring⟩
    | mul_X _ j p =>
      obtain ⟨N, R, a, b⟩ := p
      exact ⟨N + 1, _, a.mul (isHomogeneous_X ℂ j.succ), fun x u => by simp only [map_mul, eval_X, b x u]; field_simp; ring⟩
  have := h _ _ (a.mul (isHomogeneous_X ℂ 0)) fun x m => by
    rw [map_mul, eval_X]
    exact mul_eq_zero.2 ((ne_or_eq _ 0).imp_left fun u => by rw [b _ u, k x m u, mul_zero])
  obtain rfl := (mul_eq_zero.1 this).resolve_right (X_ne_zero _)
  exact MvPolynomial.funext fun p => by simpa using (b (Fin.cons 1 p) one_ne_zero).symm

theorem inl_mem_of_theta_nonvanishing {α : Type} {Y : Set α} {e r n : ℕ} {u : α → Option (Fin r) → ℂ} {A : Fin (e + 1) → Fin r → ℂ} {s : α → Fin (e + 1) → ℂ}
    (hs : ∀ x j, ∑ k, A j k * u x (some k) = s x j) (fa : ∀ T, approxClosure T → (∀ j, toCoordinateRing4 Y (optionWeights n) u (linearForm12 some (A j)) ∈ T) → ∀ x, x ∈ T)
    (hMemClosure4 : ∀ t ∈ transport2 Y (optionWeights n) u, t none ≠ 0 → t ∈ natSmulCancels Y (optionWeights n) u) {d₁ d₂ : ℂ} {i : Fin r} {v : Option (Option (Fin e)) → ℂ}
    (ld : ∀ P, (∀ x ∈ Y, s x 0 ≠ 0 → eval (logDeriv2 (s x) (d₁ * u x (some i)) (d₂ * u x none) n) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ Y, s x 0 ≠ 0 ∧ v = logDeriv2 (s x) (d₁ * u x (some i)) (d₂ * u x none) n := by
  have lc : ∀ (l : ℂ) x j, eval (fun o => l ^ optionWeights n o * u x o) (linearForm12 some (A j)) = l * s x j := fun l x j => by
    rw [eval_linearCombo, ← hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [optionWeights, Option.elim_some]; ring
  let g : Option (Option (Option (Fin e))) → MvPolynomial (Option (Fin r)) ℂ := fun o =>
    o.elim (linearForm12 some (A 0)) (·.elim (C d₂ * X none) (·.elim (C d₁ * X (some i)) fun j => linearForm12 some (A j.succ)))
  have ge : ∀ x o, eval (fun o => (s x 0)⁻¹ ^ optionWeights n o * u x o) (g (some o)) = logDeriv2 (s x) (d₁ * u x (some i)) (d₂ * u x none) n o := by
    rintro x (_ | _ | j)
    · simp only [g, logDeriv2, optionWeights, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · simp only [g, logDeriv2, optionWeights, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · exact (lc _ x _).trans (inv_mul_eq_div _ _)
  obtain ⟨t, a, b⟩ := up g (fun T k s => fa T k (Fin.cases (s none) fun j => s (some (some (some j))))) (·.elim 1 v) fun F k => by
    have e : ∀ v : Option (Option (Fin e)) → ℂ, eval v (aeval (fun o : Option _ => o.elim 1 X) F) = eval (·.elim 1 v) F :=
      fun v => (eval_aeval13 _ _ _).trans (congrArg (eval · F) (_root_.funext fun o => by cases o <;> simp))
    rw [← e]
    refine ld _ fun x a s0 => ?_
    rw [e, ← cayley_eq_iff.1 k _ ⟨x, a, (s x 0)⁻¹, rfl⟩, eval_aeval13]
    exact congrArg (eval · F) (_root_.funext fun o => o.casesOn ((lc _ x 0).trans (inv_mul_cancel₀ s0)).symm fun o => (ge x o).symm)
  obtain ⟨x, a', l, rfl⟩ := hMemClosure4 t a fun q => v0 ((b (some none)).symm.trans (by simp [g, q]))
  have k : l * s x 0 = 1 := (lc l x 0).symm.trans (b none)
  obtain rfl := eq_inv_of_mul_eq_one_left k
  exact ⟨x, a', right_ne_zero_of_mul_eq_one k, _root_.funext fun o => (b (some o)).symm.trans (ge x o)⟩

theorem scaled_pow_mul_le_of_le_mul {a s W δ F K C u t : ℝ} {n w e : ℕ} (a0 : 0 ≤ a) (s0 : 0 < s) (hWPos8 : 0 < W) (hFirstFamily : 0 ≤ F) (u0 : 0 ≤ u) (t0 : 0 < t)
    (C0 : 0 ≤ C) (l : F ≤ C * δ) (h : a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1) ≤ K * W ^ (w * (n + 1) * e)) :
    (u * a / s / (t * W ^ w / s ^ (w * e + 1)) * F ^ w) ^ (n * e) * F ^ (w * e + 1) ≤
      (u / t) ^ (n * e) * C ^ (w * (n + 1) * e + 1) * K / t ^ e * (t * W ^ w / s ^ (w * e + 1)) ^ e :=
  calc _ = (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * F) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring
    _ ≤ (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * (C * δ)) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        gcongr
    _ = (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by rw [mul_left_comm (s ^ e), mul_pow C, mul_left_comm (a ^ _)]
    _ ≤ (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (K * W ^ (w * (n + 1) * e))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by gcongr
    _ = _ := by simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring

variable {D : Datum2} {M w r Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {y : Vec2 D.n ℝ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ}
  {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {A : Fin (domainComplexDimension D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
variable (w z β A lam d₁ d₂ i) in
abbrev chartCoordinates5 (x : Vec2 D.n ℝ) : Option (Option (Fin (domainComplexDimension D))) → ℂ :=
  logDeriv2 (linearCoordinates z A x) (d₁ * z x i) (d₂ * (lam * directionalJetDet D β (linearCoordinates z A) x ^ w)) (w * (domainComplexDimension D + 1) + 1)

theorem exists_point_of_vanishing_closure (bs : ThetaBaseExistence) (down2 : PrimeZeroLocusOpenDense) (pr : SubdataAndModularForms.QuotientGrowthBound) (c : complementDigitSum D β cd) (E : CoordinateRankEmbedding D M w z Δ) (bounds_pull : IntegralOverCoordinates z A) {v}
    (ld : ∀ P, (∀ x ∈ D.X, linearCoordinates z A x 0 ≠ 0 → eval (chartCoordinates5 w z β A lam d₁ d₂ i x) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ D.X, linearCoordinates z A x 0 ≠ 0 ∧ v = chartCoordinates5 w z β A lam d₁ d₂ i x :=
  have S : depth4 M w z (optionWeights (w * (domainComplexDimension D + 1) + 1)) (fun x o => o.elim (lam * directionalJetDet D β (linearCoordinates z A) x ^ w) (z x)) some :=
    ⟨fun o => o.casesOn (homogeneous_const_mul lam (homogeneous_pow3 (wronskian_combination_homogeneous pr E c.bs A) w)) fun k => (mul_one w).symm ▸ E.coordForm k, fun _ => rfl, fun _ _ => rfl⟩
  inl_mem_of_theta_nonvanishing (s := linearCoordinates z A) (fun _ _ => rfl) (subalgebra_eq_top_of_generators2 E E.pos.2.1 S bounds_pull) (fun t a b => c.controlledTensor bs down2 E S (isWeightedHomogeneous_X ℂ _ none)
    (by simp only [eval_X]; exact c.wronskian_power_small_at_cusp E A lam) a (by rwa [eval_X])) ld v0

end PureShimura2.ModelValuationsAndHeights.H.LevelReduction
