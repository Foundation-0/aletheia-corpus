module

public import AbcConjecture.Foundations.Tiling.NodeBodies.ClosingBounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeBodies
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def ZeroOne (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem power_close (T : Fam B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    pw m (T.close u θ) = (T.pw m).close (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [pw, Fam.close, Fam.pw, Fintype.prod_sum, prod_mul_distrib]
  rw [← (Equiv.piComm fun (_ : B) (_ : Fin m) => Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  rfl

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem close_power_power (T : Fam B Z W V X) (m ν : ℕ) (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.pw (m * ν)).close (fun b z => (split m ν W).symm (u b (split m ν Z z))) (fun b z => θ b (split m ν Z z)) x =
      ((T.pw ν).pw m).close u θ fun v => split m ν (X v) (x v) := by
  simp only [Fam.close, Fam.pw]
  rw [← (Equiv.piCongrRight fun _ : B => split m ν Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [split, Function.uncurry]

private theorem close_eq_sum {J : Type} [Fintype J] [DecidableEq J] (T : Fam B Z W V X) (u : B → Z → W)
    (key : Z → J) (c : B → J → ℚ) : T.close u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.close u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fam.close, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => key (z b))]
  · simp
  · intro γ _ hγ
    rw [Fintype.prod_boole, ite_eq_right fun h => hγ (funext h).symm, zero_mul, mul_zero]
  · simp

private def wordType [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem prod_eq_prod_wordType [DecidableEq Z] {m : ℕ} (f : Z → ℚ) (z : Fin m → Z) :
    ∏ i, f (z i) = ∏ a, f a ^ (wordType z a : ℕ) := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, prod_const]
  rfl

private theorem le_of_mul_le_add_log {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m + 1) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ => b + c * (Real.log (m + 1) / m)) atTop (𝓝 b) := by
    simpa using (hlog.const_mul c).const_add b
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : PFun Q) {T : Fam B Z W V X} (y : V → Q)

private theorem val_close_le_of_power {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, ZeroOne θ → (T.pw m).close u θ ≠ 0 →
    F.val (at' ((T.pw m).close u θ) y) ≤ m * s) (u : B → Z → W) (θ : B → Z → ℚ) (h0 : T.close u θ ≠ 0) :
    F.val (at' (T.close u θ) y) ≤ s := by
  classical
  refine le_of_mul_le_add_log (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have hsum := power_close T u θ m
  simp only [prod_eq_prod_wordType] at hsum
  rw [close_eq_sum (T.pw m) _ wordType fun b τ => ∏ a, θ b a ^ (τ a : ℕ)] at hsum
  have hle := F.sum_le _ y (s := m * s) (fun γ hγ => by
    rw [F.smul (left_ne_zero_of_smul hγ)]
    exact h m hm _ _ (fun b z => by split_ifs <;> simp) (right_ne_zero_of_smul hγ))
    (hsum ▸ AbcFoundations.tensorPow_ne_zero h0 m)
  rw [← hsum, F.pow] at hle
  simpa [mul_assoc] using hle

theorem close_le_of_zeroOne {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, ZeroOne θ → (T.pw ν).close u θ ≠ 0 →
    F.val (at' ((T.pw ν).close u θ) y) ≤ ν * s) (ν : ℕ) (u : B → (Fin ν → Z) → Fin ν → W)
    (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.pw ν).close u θ ≠ 0) : F.val (at' ((T.pw ν).close u θ) y) ≤ ν * s := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simpa using val_le_nats F ((T.pw 0).close u θ) y
  refine val_close_le_of_power F y (fun m hm u' θ' hθ h0' => ?_) u θ h0
  have hequiv := ZEquiv.of_equiv (fun v => split m ν (X v)) (close_power_power T m ν u' θ')
  rw [← F.congr hequiv, ← mul_assoc, ← Nat.cast_mul]
  exact h _ (Nat.mul_pos hm hν) _ _ (fun b z => hθ b _) (hequiv.2.res.ne_zero h0')

end AbcFoundations.Tiling.NodeBodies
