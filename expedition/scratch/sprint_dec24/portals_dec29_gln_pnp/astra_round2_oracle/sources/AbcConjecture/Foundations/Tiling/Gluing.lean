module

public import AbcConjecture.Foundations.Tiling.ActiveEntry
import AbcConjecture.Foundations.Tiling.Gluing.RegionBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem glue (F : Flat) [Nonempty V] {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → E2) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → E2), Function.Surjective node →
      s + (∑ b, HalfPerimeter (body node pos b)) * Real.log (Fintype.card W) ≤
        F.val (at' (T.copied node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.pw ν).close u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (at' ((T.pw ν).close u θ) y) := by
  rcases (V1_nonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, hne, hval⟩ := exists_closing F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, hne, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) hval⟩
    linarith [Gluing.le_Phi_region F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, V1_eq_halfPerimeter]
    exact dist_le_halfPerimeter (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have hbody : ∀ b : B, body id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.onePlace _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [hbody, firstIntrinsicVolume_singleton, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, hne⟩ := Gluing.exists_close_ne_zero (Gluing.fam_power_ne_zero h0 1)
  exact ⟨1, one_pos, u, θ, hθ, hne, le_trans (by simp only [Nat.cast_one]; linarith) (F.nonneg _)⟩

end AbcFoundations.Tiling
