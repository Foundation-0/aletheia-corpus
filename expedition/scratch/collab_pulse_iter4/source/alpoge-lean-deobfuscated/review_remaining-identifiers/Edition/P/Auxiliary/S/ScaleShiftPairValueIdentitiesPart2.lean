/- Reading edition
Collects how scaling and upward shifts interact with configurations, pairs and their
evaluations, including homogeneity, additivity in shifts, vanishing radius of the basis,
and convexity of pair values in the scale parameter.
-/

module

public import P.Auxiliary.L.LimitFormProductAndRowDominancePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem scale_scale (e : Compatibility A) (a b : ℝ) : (e.scale_transfer_props a).scale_transfer_props b = e.scale_transfer_props (b * a) := by
  simp only [Compatibility.scale_transfer_props, smul_smul, mul_assoc]

omit [Fintype A] in
theorem up_zero (e : Compatibility A) : e.up 0 = e := by
  simp only [Compatibility.up, add_zero]

omit [Fintype A] in
theorem scale_up_eq_up_scale (e : Compatibility A) (c t : ℝ) : (e.up c).scale_transfer_props t = (e.scale_transfer_props t).up (t * c) := by
  simp only [Compatibility.scale_transfer_props, Compatibility.up, mul_add]
  rfl

theorem scale_base_eq_base (t : ℝ) : (Compatibility.basis2 A).scale_transfer_props t = Compatibility.basis2 A := by
  simp only [Compatibility.basis2, Compatibility.scale_transfer_props, smul_zero, mul_zero]

theorem basis_radius : (Compatibility.basis2 A).radius2 = 0 := by
  simp only [Compatibility.radius2, Compatibility.basis2, norm_zero, ciSup_const]

theorem stack_up_eq_up_sum {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, Compatibility (B p)) (c : P → ℝ) :
    (Compatibility.stack fun p => (e p).up (c p)) = (Compatibility.stack e).up (∑ p, c p) := by
  simp only [Compatibility.stack, Compatibility.up, sum_add_distrib]
  rfl

theorem exists_identity_tensor_ne_zero [Nonempty A] : ∃ ω, (Compatibility.basis2 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [Compatibility.basis2, ite_true] at this
    exact this⟩

theorem pair_base_T_ne_zero (s : ℝ) {u : Compatibility A} (hu : ∃ ω, u.T ω ≠ 0) :
    (pair2 s (Compatibility.basis2 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [pair2, contract2, WeightedTensor.up, Compatibility.basis2] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem pair_scale_eq_scale_pair (s t : ℝ) (τ u : Compatibility A) :
    pair2 (t * s) (τ.scale_transfer_props t) (u.scale_transfer_props t) = (pair2 s τ u).scale_transfer_props t := by
  unfold pair2 contract2 WeightedTensor.up WeightedTensor.scale_transfer_props WeightedTensor.withGeometry Compatibility.scale_transfer_props
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem pair_scale_value_eq_mul (hF : F.PositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : Compatibility A) :
    (pair2 (t * s) (τ.scale_transfer_props t) (u.scale_transfer_props t)).eval3 F = t * (pair2 s τ u).eval3 F := by
  rw [pair_scale_eq_scale_pair, WeightedTensor.value_scale F hF _ ht]

theorem pair_up_value_eq_add (s c : ℝ) (τ u : Compatibility A) :
    (pair2 s (τ.up c) u).eval3 F = (pair2 s τ u).eval3 F + c := by
  rw [← WeightedTensor.value_up]
  congr 1
  unfold pair2 contract2 WeightedTensor.up Compatibility.up
  congr 1
  dsimp only
  ring

theorem self_value_scale_eq_mul (hF : F.PositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : Compatibility A) :
    (τ.scale_transfer_props t).basisPairingEval F = t * τ.basisPairingEval F := by
  simpa only [Compatibility.basisPairingEval, mul_zero, scale_base_eq_base] using pair_scale_value_eq_mul F hF 0 ht τ (Compatibility.basis2 A)

theorem self_value_up_eq_add (c : ℝ) (τ : Compatibility A) : (τ.up c).basisPairingEval F = τ.basisPairingEval F + c :=
  pair_up_value_eq_add F 0 c τ (Compatibility.basis2 A)

theorem ex_eq_exp_value {a : WeightedTensor} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.eval3 F / G) :=
  WeightedTensor.ex_eq_exp_of_ne_zero F G h

theorem pair_base_base_value_zero [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (pair2 s (Compatibility.basis2 A) (Compatibility.basis2 A)).eval3 F = 0 := by
  have h := ex_identity_pair_eq_one (A := A) F hs 1
  rwa [ex_eq_exp_value F (pair_base_T_ne_zero s (exists_identity_tensor_ne_zero (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem pair_value_le_base_add_self (s : ℝ) {τ u : Compatibility A} (h : (pair2 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (pair2 0 τ (Compatibility.basis2 A)).T ≠ 0) :
    (pair2 s τ u).eval3 F ≤ (pair2 s (Compatibility.basis2 A) u).eval3 F + τ.basisPairingEval F := by
  refine (WeightedTensor.Reaches.value_le F (pair_reaches_product_zero_shift s τ u) h).trans_eq ?_
  rw [WeightedTensor.value_mul F (b := (pair2 0 τ _).shift !₂[0, s]) (pair_base_T_ne_zero s hu) hτ,
    WeightedTensor.value_shift F _ hτ]
  rfl

private theorem eval_with_geometry_convex2 (a : WeightedTensor) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.withGeometry (s • y + t • y') (s • w + t • w') (s * c + t * c')).eval3 F ≤
      s * (a.withGeometry y w c).eval3 F + t * (a.withGeometry y' w' c').eval3 F := by
  have := (weighted_val_joint_convex F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (ofFlat F.toTensorValuation (s • y + t • y')).weightedValue a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((ofFlat F.toTensorValuation y).weightedValue a.T w + c) + t * ((ofFlat F.toTensorValuation y').weightedValue a.T w' + c')
  linarith

private theorem withGeometry_congr (a : WeightedTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.withGeometry y w c = a.withGeometry y' w' c' := by
  subst hy hw hc
  rfl

theorem pair_value_convex_in_scale {τ u : Compatibility A} (h : (pair2 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pair2 ((1 - θ) * s + θ * s') τ (u.scale_transfer_props ((1 - θ) * a + θ * a'))).eval3 F ≤
      (1 - θ) * (pair2 s τ (u.scale_transfer_props a)).eval3 F + θ * (pair2 s' τ (u.scale_transfer_props a')).eval3 F := by
  refine (congrArg (WeightedTensor.eval3 F) ?_).trans_le <| eval_with_geometry_convex2 F (pair2 0 τ u) h
    (pair2 s τ (u.scale_transfer_props a)).y (pair2 s' τ (u.scale_transfer_props a')).y (pair2 s τ (u.scale_transfer_props a)).wt
    (pair2 s' τ (u.scale_transfer_props a')).wt (pair2 s τ (u.scale_transfer_props a)).w0 (pair2 s' τ (u.scale_transfer_props a')).w0
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine withGeometry_congr (pair2 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [pair2, contract2, WeightedTensor.up, Compatibility.scale_transfer_props]
    ring

end AuxiliaryTheory.PlanarValuation.BoostedLimit
