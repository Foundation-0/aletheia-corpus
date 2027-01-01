import Erdos1183.CleanZOrdinary

/-!
The physical encodings do not depend on the history list. Given an
anchored class, split only at the last step into the repeated and
fresh-sign subsets. Each subset has an ordinary price e^(-saving).
-/
namespace Erdos1183.Near.Opening.Grid
open Finset Schedule Erdos1183.Row Erdos1183.Word Erdos1183.Word.Layout.Rows
open scoped Classical
noncomputable section

variable {Ω W Λ ι τ β : Type*} {κ : ι → Type*} {J : ℕ}
  [∀ i, Fintype (κ i)] [DecidableEq Λ] [DecidableEq W]
  {v : Grid Ω τ W Λ ι κ J} {k : W} {h : List τ} {T : Finset τ}
  {Q i : ℕ}

structure Track (v : Grid Ω τ W Λ ι κ J) (k : W) (T : Finset τ) (Q i : ℕ) (β : Type*) where
  pos : 0 < i
  active : ∀ x ∈ T, v.active k x
  band : ∀ x ∈ T, (v.gate x).height = i
  value : ∀ x ∈ T, (v.gate x).R = Growth.budget i
  signs : ∀ x, (v.names x i).card ≤ rowRoom i
  U : Layout
  H : ℕ
  a : ℕ
  e : ℕ
  g : ℕ
  M : ℕ
  n : ℕ
  d : ℕ
  inc : ℕ
  X : τ → ℤ
  Y : τ → ℤ
  tag : τ → β
  t : Fin n → ℤ
  z : τ → ℕ × ℕ
  test : Thresholds U a e i g M Q inc
  rows : Encoded T U (Growth.channels (group i)) H a e i g M (inventory i Q) tag t X Y z
  m : τ → Fin n → Λ
  align : ∀ x ∈ T, Align (v.gate x).main (m x)
  same : ∀ x ∈ T, ∀ y ∈ T, ∀ u r, m x u = m y r →
    stream (U.V H a i) t X Y x u = stream (U.V H a i) t X Y y r
  nonzero : 0 < factor U i d
  step : ∀ x ∈ T, Y x < (d:ℤ)*U.D i
  fit : ∀ x ∈ T, (factor U i d:ℝ) ≤ (2:ℝ)^(v.gate x).size * 2^(bits i+1)

namespace Track
variable (a : v.Track k T Q i β) {S : Finset τ}
include a

omit [DecidableEq Λ] in
theorem sub {B : ℕ} (hs : S ⊆ T) (hb : inventory i Q ≤ B) :
    Encoded S a.U (Growth.channels (group i)) a.H a.a a.e i a.g a.M B
      a.tag a.t a.X a.Y a.z :=
  ⟨a.rows.length,a.rows.time,(a.rows.small.restrict hs).mono hb,
    fun _ ht => a.rows.rows _ (Subset.trans ht hs),a.rows.unique.mono hs⟩

theorem coarse (hq : h.length < Q) (hs : S ⊆ T) (hf : ∀ x ∈ S, ¬v.fresh h x) :
    Paid (v.ordinary k h) S (saving i) := by
  have d := a.sub hs (Nat.le_mul_of_pos_right (inventory i Q)
    (by positivity : 0 < 2^(2*a.inc)))
  have hr := name_room (S := fun x => v.names x i) hq (fun x _ => a.signs x)
  refine Paid.coarse (d.repetition (m := a.m) a.pos (Growth.valid _) hr ?_ ?_)
    (a.test.coarse _ d.length.1 d.length.2) ?_
  · exact fun x hx => old (a.band x (hs hx)) (a.align x (hs hx)) (hf x hx)
  · exact fun x hx y hy => a.same x (hs hx) y (hs hy)
  intro x hx
  rw [ordinary_coarse (a.active _ (hs hx)) (hf _ hx),a.band _ (hs hx),a.value _ (hs hx)]
  exact Or.inl rfl

theorem shortage (hs : S ⊆ T) (hf : ∀ x ∈ S, v.fresh h x) :
    Paid (v.ordinary k h) S (saving i) := by
  have d := a.sub hs le_rfl
  have hc := a.test.shortage _ d.length.1 d.length.2
  rw [← Fintype.card_fin a.n] at hc
  refine Paid.shortage_words (Growth.valid _) (d.small.mono (inventory_le a.pos _))
    d.rows (fun x hx => a.step _ (hs hx)) d.unique a.nonzero hc ?_
  intro x hx
  refine ⟨(v.gate x).size,?_,a.fit _ (hs hx)⟩
  rw [ordinary_short (a.active _ (hs hx)) (hf _ hx),a.band _ (hs hx),a.value _ (hs hx)]

theorem paid (hq : h.length < Q) :
    Paid (v.ordinary k h) T (saving i-1) := by
  have h₁ := a.shortage (h := h) (filter_subset (v.fresh h) T) (fun _ hx => (mem_filter.mp hx).2)
  have h₂ := a.coarse hq (filter_subset (fun x => ¬v.fresh h x) T) (fun _ hx => (mem_filter.mp hx).2)
  unfold Paid at *
  rw [← sum_filter_add_sum_filter_not _ (v.fresh h) _,neg_sub,
    sub_eq_add_neg,Real.exp_add]
  have he := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos (-saving i)).le
  linarith only [h₁,h₂,he]

end Track
end
end Erdos1183.Near.Opening.Grid
