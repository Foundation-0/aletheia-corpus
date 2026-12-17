/- Reading edition
Proves monotonicity of several bound predicates, compares iterated exponential towers with
the Ackermann function at levels four and five, and bounds a combined tower expression by
a single higher tower.
-/

import P.AdditionalResults.P.PolynomialGrowthPredicate

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open Siegel2 MvPolynomial
variable {g M : ℕ}

theorem dimensionDescentStep.mono {b b' : ℕ} (h : dimensionDescentStep g M b) (hb : b ≤ b') : dimensionDescentStep g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, k1_2, k2⟩ := d N₁ e; ⟨N, k1_2, k2.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem projectionEntryBound.mono {c C C' : ℝ} (h : projectionEntryBound g c C) (hC : C ≤ C') : projectionEntryBound g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, k1_2, k2⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (k1_2 a b).trans (by gcongr), k2⟩

theorem UniformCoordinateBounds.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : UniformCoordinateBounds g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : UniformCoordinateBounds g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have k1_2 : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have k2 : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans k1_2, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, hMemSpan⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (hMemSpan A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans k1_2, p2⟩
  · rintro B ⟨matrixWitness, Z, hWitnessRelation, hEntryBound⟩
    exact ⟨matrixWitness, Z, hWitnessRelation, fun i j => (hEntryBound i j).trans k2⟩⟩

theorem tower_le_ack_four3 (k x : ℕ) : slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tower_succ2, pow_add]
    have h1 : 2 ^ slotDegree k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ slotDegree k x = z at h1 ⊢
    omega
theorem iterate_le_ack_five {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ]
    refine (tower_le_ack_four3 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem tower_combined_bound_le (n : ℕ) {x b₁ b₂ δ e : ℕ} (hBaseLarge : ScaleAtLeast65536 x) (x1 : b₁ ≤ x) (scaled_C_zero_add_beta_le_C_zero_aux : b₂ ≤ x) (hDeltaLe22 : δ ≤ x) (hELe15 : e ≤ x) :
    (slotDegree 3 b₁ * (slotDegree (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ slotDegree (n + 40) x := by
  have hSlotDegreeLe : slotDegree 3 b₁ ≤ slotDegree (n + 31) x := (tower_mono_base 3 x1).trans (tower_mono_height (by omega) x)
  have y2 : slotDegree (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ slotDegree (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.pairSub hDeltaLe22) Le.discriminant_estimates_le_bound) (Le.mul (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub x1)) (Le.pairSub hELe15))) (Le.pairSub scaled_C_zero_add_beta_le_C_zero_aux)
    rw [show n + 31 = n + 27 + 4 from rfl, ← tower_comp (n + 27) 4]
    exact tower_mono_base _ (this hBaseLarge)
  have hShiftSlotDegree := hBaseLarge.slotDegree (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← tower_comp 9]
  generalize slotDegree (n + 31) x = y at *
  generalize slotDegree 3 b₁ = z at *
  generalize slotDegree (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.pairSub hSlotDegreeLe) (Le.add (Le.pairSub y2) Le.discriminant_estimates_le_bound)) Le.discriminant_estimates_le_bound
  exact this hShiftSlotDegree

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ admissibleFamilies g M ↔ uniformHeightOrSubspace.IsCharacteristicCover T) : uniformFromCore := by
  intro good frame frameInput weight_bound_assembly threeBallBound leftIndependentInput schemeBound eqn ht branchWitness g M hM hd
  have hGoodAtM := good g M hM hd
  generalize hb : E 20 M = b at hGoodAtM
  have hGoodComponent := hGoodAtM.hundred_le_lam
  obtain ⟨e1, e2⟩ := schemeBound g M b hGoodAtM
  have lv : uniformHeightOrSubspace.logT g M := ⟨dvd_trans ⟨4, rfl⟩ hGoodAtM.dvd, ⟨_, hGoodAtM.grading_rep, hq g M hM⟩, hGoodAtM.is_galois_of_algebraic_alg_closed, _, e1⟩
  have h := ht g M _ lv ⟨hGoodAtM.mono (le_E 30 b), e1, (eqn g M b hGoodAtM lv).mono (up le_rfl)⟩
  rw [E_comp] at h
  have c := branchWitness g M _ (hGoodComponent.E _) (le_E_of_le _ hGoodAtM.le_bound) hM (le_E_of_le _ hGoodAtM.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_comp] at c
  have lo := hGoodAtM.low.trans hGoodAtM.le.1
  have t := threeBallBound g M _ (le_E_of_le _ lo) (weight_bound_assembly g M b hGoodAtM)
  rw [E_comp] at t
  have hNValuePos : (0 : ℝ) < N.reduce2 g := by exact_mod_cast N.siegelConstant_pos g
  have f := frame g M _ N.isSiegelReduced _ _ _ hGoodAtM.grading_rep hGoodAtM.is_galois_of_algebraic_alg_closed hGoodAtM.as (le_trans (by norm_num) (hGoodComponent.E _)) (le_E_of_le _ hGoodAtM.le.1) (le_E_of_le _ hGoodAtM.le.2)
    (one_div_pos.2 hNValuePos) hGoodAtM.red.1 hGoodAtM.red.2.1 ((frameInput g _ b hGoodComponent hGoodAtM.le_bound (one_div_pos.2 hNValuePos)
      (by rw [one_div, inv_inv]; exact_mod_cast hGoodAtM.red.2.2)).mono (real_le_E_of_le_E le_rfl)) c (leftIndependentInput g M _ hM (le_E_of_le _ lo) t)
  have k : E 74 b ≤ ackermannBound2 M := by
    rw [← hb, E_comp]
    exact (iterate_le_ack_five (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (le_E_succ_of_Le hGoodComponent (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub le_rfl))) k)
  unfold SampleDomain
  generalize ackermannBound2 M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have scaled_C_zero_add_beta_le_C_zero_aux : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have hDeltaLe22 : δ ≤ δ + e + κ := by omega
  have hELe15 : e ≤ δ + e + κ := by omega
  have boxFinset : ScaleAtLeast65536 (δ + e + κ) := (hGoodComponent.E _).mono x1
  exact tower_combined_bound_le _ boxFinset x1 scaled_C_zero_add_beta_le_C_zero_aux hDeltaLe22 hELe15

end GrowthBounds
