module

public import AbcConjecture.Foundations.Tiling.Bodies
public import AbcConjecture.Foundations.Tiling.TensorNetworkSteps
import AbcConjecture.Foundations.Tiling.ActiveEntry.Main

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem exists_active (F : Flat) {T : Fam B Z W V X} {y : V → E2} (h0 : T ≠ 0) (hy : 0 < Flat.V1 y)
    {D : CapData B} {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.vert b ⊆ region y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (HalfPerimeter (D.vert b) - HalfPerimeter (D.shrunk t b)) ≤ Phi F T y fun b => convexHull ℝ (D.shrunk t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : Tables D (Fin N → Z) (Fin N → W), t.active (T.pw N) ≠ 0 ∧
      (∀ i, κ * N * D.capγ i ≤ t.slack i) ∧
      ∑ b, t.idle b + N * (e₀ - ε') ≤ F.val (at' (t.active (T.pw N)) (D.actPlace y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, hne, hs, hv⟩ := ActiveEntry.exists_active_pow F (ActiveEntry.family_pow_ne_zero h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (Phi_le F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := ActiveEntry.exists_tables_rename t (S := (T.pw q).pw n) (T := T.pw (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (ActiveEntry.power_power_eq_power_mul T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.ne_zero hne, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (hv.trans (F.toPFun.res hres _))
    simp only [h1]
    push_cast
    ring

end AbcFoundations.Tiling
