import Erdos1183.CleanTagPrice
import Erdos1183.CleanIncidence

/-!
Apply the slow and fast word counts after the old witness positions
are selected. All choices of positions, names, and auxiliary data are
included in the one tag bound.
-/
namespace Erdos1183.Near.Schedule
open Finset Erdos1183.Row Erdos1183.Word Erdos1183.Word.Layout.Rows
open scoped Classical
noncomputable section

variable {α β γ : Type*} [DecidableEq γ] {T : Finset α} {Z : Finset γ}
  {U : Layout} {C : Fast.Channel} {H a e i g M Q n D : ℕ}
  {X Y : α → ℤ} {tag : α → β} {t : Fin n → ℤ} {z : α → ℕ × ℕ} {m : α → Fin n → γ}

structure Encoded (T : Finset α) (U : Layout) (C : Fast.Channel) (H a e i g M B : ℕ)
    (tag : α → β) (t : Fin n → ℤ) (X Y : α → ℤ) (z : α → ℕ × ℕ) : Prop where
  length : 2^i ≤ 2*n ∧ n ≤ 4*2^i
  time : Function.Injective t
  small : Few T tag B
  rows : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y
  unique : Set.InjOn (fun x => (plain U H e tag t X Y x,C.withIndex n (z x))) ↑T

theorem Encoded.repetition (c : Encoded T U C H a e i g M (inventory i Q*D) tag t X Y z)
    (hi : 0 < i) (h : C.Valid) (hz : Z.card ≤ inventory i Q)
    (hd : ∀ x ∈ T, mainDefect (m x) Z)
    (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u v, m x u = m y v →
      stream (U.V H a i) t X Y x u = stream (U.V H a i) t X Y y v) :
    T.card ≤ tagPrice i Q*D * repeatCost U a e i g M n * C.coarseLoss := by
  let B := inventory i Q*D
  let R := repeatCost U a e i g M n
  have he : T.card ≤ (n*n+n*Z.card)*(B*R*C.coarseLoss) := by
    apply main_cover c.time hd
    · intro u v huv S hs he
      have hr : ∀ V ⊆ S, Fixed V tag → repeatedOrOld U H a i V t X Y := by
        intro V hv _
        exact Or.inl ⟨u,v,huv,fun x hx => hm _ (hs (hv hx)) _ (hs (hv hx)) _ _ (he _ (hv hx))⟩
      simpa only [Fintype.card_fin] using repeated_count h (c.small.restrict hs)
        (fun _ hV => c.rows _ (Subset.trans hV hs)) hr (c.unique.mono hs)
    · intro u hu S hs he
      have hr : ∀ V ⊆ S, Fixed V tag → repeatedOrOld U H a i V t X Y := by
        intro V hv _
        refine Or.inr ⟨u,hu,?_⟩
        exact fun _ hx _ hy => hm _ (hs (hv hx)) _ (hs (hv hy)) _ _ (he _ (hv hx) _ (hv hy))
      simpa only [Fintype.card_fin] using repeated_count h (c.small.restrict hs)
        (fun _ hV => c.rows _ (Subset.trans hV hs)) hr (c.unique.mono hs)
  refine he.trans ?_
  simp only [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (repeat_tags hi c.length.2 hz le_rfl))

theorem Encoded.interpolation (c : Encoded T U C H a e i g M (inventory i Q*D) tag t X Y z)
    (hi : 0 < i) (h : C.Valid) (hz : Z.card ≤ inventory i Q)
    (hd : ∀ x ∈ T, fiveOld (m x) Z)
    (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u, m x u = m y u →
      stream (U.W H 0) t X Y x u = stream (U.W H 0) t X Y y u ∧
      C.literal n (z x) u = C.literal n (z y) u) :
    T.card ≤ tagPrice i Q*D * fineCost U a e i g M n * C.fiveLoss n := by
  let B := inventory i Q*D
  let R := fineCost U a e i g M n
  have he : T.card ≤ (n*Z.card)^5*(B*R*C.fiveLoss n) := by
    apply five_cover hd
    intro f hf S hs he
    obtain ⟨r,q,hr,hq,hn⟩ := choose_two c.time hf
    have hl : ∀ V ⊆ S, Fixed V tag → otherTwo U H V t X Y ∧ C.oldFive n z V := by
      intro V hv _
      have hw := fun j => show Fixed V (fun x => stream (U.W H 0) t X Y x (f j)) from
        fun x hx y hy => (hm _ (hs (hv hx)) _ (hs (hv hy)) _ (he j _ (hv hx) _ (hv hy))).1
      refine ⟨⟨f r,f q,hr,hq,hn,hw _,hw _⟩,f,hf,?_⟩
      exact fun j _ hx _ hy =>
        (hm _ (hs (hv hx)) _ (hs (hv hy)) _ (he j _ (hv hx) _ (hv hy))).2
    simpa only [Fintype.card_fin] using interpolated h (c.small.restrict hs)
      (fun _ hV => c.rows _ (Subset.trans hV hs)) hl (c.unique.mono hs)
  refine he.trans ?_
  simp only [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (five_tags hi c.length.2 hz le_rfl))

end
end Erdos1183.Near.Schedule
