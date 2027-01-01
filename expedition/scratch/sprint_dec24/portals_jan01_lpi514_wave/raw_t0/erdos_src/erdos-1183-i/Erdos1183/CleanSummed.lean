import Erdos1183.CleanChannel
import Mathlib.Tactic.FieldSimp

/-!
A single quantitative interface for a product of batches.
The chosen step, four sites, interval length, interval start, and
anchored index may all vary with the full activity class.
-/
namespace Erdos1183.Fast.Channel
open Finset
noncomputable section

def Anchors (C : Channel) (s : ℕ) (k : C.Class) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ x ∈ T, C.index x.2 = k) ∧ ∃ i : Fin s, C.Anchored i T

def Samples (C : Channel) (s L : ℕ) (k : C.Class) (N : Finset ℕ) : Prop :=
  (∀ n ∈ N, n < L) ∧
  (N = ∅ ∨ ∃ (d a : ℕ) (t : Fin 4 → Fin s), C.index d = k ∧ StrictMono t ∧
    ∀ n ∈ N, ∀ m ∈ N, ∀ i,
      C.word s ((a+n)%C.period) d (t i) = C.word s ((a+m)%C.period) d (t i))

variable {C : Channel} {s L : ℕ} {k : C.Class} {T : Finset (ℕ × ℕ)} {N : Finset ℕ}

theorem Valid.sample_count (h : C.Valid) (hL : C.period ≤ L) (hn : C.Samples s L k N) :
    C.U k * N.card ≤ 2*C.massLoss s * L := by
  obtain ⟨hr,rfl|⟨d,a,t,rfl,ht,hw⟩⟩ := hn
  · simp
  · exact h.wrap ht hL N hr hw

theorem Valid.pair (h : C.Valid) (hL : C.period ≤ L)
    (ht : C.Anchors s k T) (hn : C.Samples s L k N) :
    ((T.image (C.literal s)).card : ℝ) * N.card / L ≤
    (2 * (C.anchorLoss s : ℝ) * C.massLoss s) * C.ratio k := by
  have hl : (0 : ℝ) < L := by exact_mod_cast h.positive.trans_le hL
  obtain ⟨hx,i,hi⟩ := ht
  have ha := h.anchored k i T hx hi
  have hb : (C.U k : ℝ) * N.card ≤ 2*(C.massLoss s : ℝ)*L := by
    exact_mod_cast h.sample_count hL hn
  rw [div_le_iff₀ hl]
  calc
    _ ≤ ((C.anchorLoss s : ℝ) * C.A k) * N.card :=
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _ = ((C.anchorLoss s : ℝ) * C.ratio k) * (C.U k * (N.card : ℝ)) := by rw [A]; ring
    _ ≤ ((C.anchorLoss s : ℝ) * C.ratio k) * (2 * C.massLoss s * L) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg _) (h.ratio_nn _))
    _ = _ := by ring

theorem Valid.combined (h : C.Valid)
    (L : C.Class → ℕ) (T : C.Class → Finset (ℕ × ℕ)) (N : C.Class → Finset ℕ)
    (hL : ∀ k, C.period ≤ L k) (ht : ∀ k, C.Anchors s k (T k))
    (hn : ∀ k, C.Samples s (L k) k (N k)) :
    ∑ k, (((T k).image (C.literal s)).card : ℝ) * (N k).card / L k ≤
      (2 * (C.anchorLoss s : ℝ) * C.massLoss s) * C.gain := by
  refine (sum_le_sum fun k _ => h.pair (hL k) (ht k) (hn k)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h.sum_ratio (by positivity)

end
end Erdos1183.Fast.Channel
