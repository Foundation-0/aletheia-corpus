import Erdos1183.CleanPartFresh

/-!
Word-side certificates for a class of candidates. They express
finite incidence, refinement, and admissible lengths. None of the
fields is a probability bound on a bad event or a row-load moment.
-/
namespace Erdos1183.Near.Schedule
open Finset Erdos1183.Row Erdos1183.Word Erdos1183.Word.Layout.Rows
open scoped Classical
noncomputable section

variable {τ Λ F γ : Type*} {κ : ℕ → ℕ → Type*}
  [DecidableEq Λ] [DecidableEq F]

inductive Block (D : Design τ κ Λ F γ) (h : List τ) (T : Finset τ)
    (Q i : ℕ) (β : Type*) : Prop
  | empty (ht : T = ∅)
  | coarse {U : Layout} {H a e g M n inc : ℕ}
      {X Y : τ → ℤ} {tag : τ → β} {t : Fin n → ℤ} {z : τ → ℕ × ℕ}
      (c : Part D h T i .coarse)
      (v : Thresholds U a e i g M Q inc)
      (d : Encoded T U (Growth.channels (group i)) H a e i g M
        (inventory i Q*2^(2*inc)) tag t X Y z)
      (m : τ → Fin n → Λ)
      (ha : ∀ x ∈ T, Align (D.letters x).main (m x))
      (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u v, m x u = m y v →
        stream (U.V H a i) t X Y x u = stream (U.V H a i) t X Y y v)
  | current {U : Layout} {H a e g M n l inc : ℕ}
      {X Y : τ → ℤ} {tag : τ → β} {t : Fin n → ℤ} {z : τ → ℕ × ℕ}
      (c : Part D h T i .current)
      (v : Thresholds U a e i g M Q inc)
      (d : Encoded T U (Growth.channels l) H a e i g M
        (inventory i Q*1) tag t X Y z)
      (lo : group i ≤ l) (hi : l ≤ group i+1)
      (lvl : ∀ x, ∀ hx : x ∈ T, (D.form x (c.active x hx)).h = l)
      (m : τ → Fin n → F)
      (ha : ∀ x ∈ T, Align ((D.letters x).fast l) (m x))
      (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u, m x u = m y u →
        stream (U.W H 0) t X Y x u = stream (U.W H 0) t X Y y u ∧
        (Growth.channels l).literal n (z x) u = (Growth.channels l).literal n (z y) u)
  | promoted {U : Layout} {H a e g M n inc : ℕ}
      {X Y : τ → ℤ} {tag : τ → β} {t : Fin n → ℤ} {z : τ → ℕ × ℕ}
      (c : Part D h T i .promoted)
      (v : Thresholds U a e i g M Q inc)
      (d : Encoded T U (Growth.channels (group i)) H a e i g M
        (inventory i Q*2^(2*inc)) tag t X Y z)
      (m : τ → Fin n → F)
      (ha : ∀ x ∈ T, Align ((D.letters x).fast (group i)) (m x))
      (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u, m x u = m y u →
        stream (U.W H 0) t X Y x u = stream (U.W H 0) t X Y y u ∧
        (Growth.channels (group i)).literal n (z x) u =
          (Growth.channels (group i)).literal n (z y) u)
  | fresh {U : Layout} {H a e g M d inc : ℕ}
      {X Y : τ → ℤ} {tag : τ → β} {z : τ → ℕ × ℕ}
      (c : Part D h T i .fresh)
      (v : Thresholds U a e i g M Q inc)
      {s : (Growth.channels (group i)).Class → ℕ} {t : ∀ k, Fin (s k) → ℤ}
      (u : Anchored T U (Growth.channels (group i)) H a e i g M d
        (inventory i Q*2^(2*inc)) tag s t X Y z)
      (sizes : ∀ k, ∀ x ∈ (Growth.channels (group i)).inClass z T k, D.size x = s k)
  | shortage {U : Layout} {H a e g M n d inc : ℕ}
      {X Y : τ → ℤ} {tag : τ → β} {t : Fin n → ℤ} {z : τ → ℕ × ℕ}
      (c : Part D h T i .shortage)
      (v : Thresholds U a e i g M Q inc)
      (u : Encoded T U (Growth.channels (group i)) H a e i g M
        (inventory i Q) tag t X Y z)
      (hd : 0 < factor U i d)
      (step : ∀ x ∈ T, Y x < (d:ℤ)*U.D i)
      (fit : ∀ x ∈ T, (factor U i d:ℝ) ≤ (2:ℝ)^(D.size x)*2^(bits i+1))

theorem Block.paid {D : Design τ κ Λ F γ} {h : List τ} {T : Finset τ}
    {Q i : ℕ} {β : Type*} (d : Block D h T Q i β) (hq : h.length < Q) :
    Paid (D.price h) T (saving i) := by
  cases d with
  | empty ht => simp [ht,Paid,(Real.exp_pos _).le]
  | coarse c v d m ha hm => exact c.coarse hq v d m ha hm
  | current c v d lo hi lvl m ha hm => exact c.current hq v d lo hi lvl m ha hm
  | promoted c v d m ha hm => exact c.promoted hq v d m ha hm
  | fresh c v u sizes => exact c.fresh v u sizes
  | shortage c v u hd step fit => exact c.shortage v u hd step fit

end
end Erdos1183.Near.Schedule
