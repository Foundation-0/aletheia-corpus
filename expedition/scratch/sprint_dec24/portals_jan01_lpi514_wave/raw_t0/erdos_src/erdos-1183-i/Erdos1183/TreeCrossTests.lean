import Erdos1183.TreeRivals
import Erdos1183.TerminalRecipeTop

/-! Full-key tests for a distant secondary row. Unlike an arbitrary
overlap row, the short case has bounded span. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {γ : Type*} {f : ℤ → γ} {P : Recipe} {S X : Finset ℕ}
    {i H m c e : ℕ} {v : Kit H}

def FullCross (R : Plan) (σ : Scope) (S : Finset ℕ) (f : ℤ → γ) :=
  ∀ p, R.Main p → ∀ n, σ.L ≤ n → n < σ.M → ∀ q : RunRow,
    0 < q.step → q.step < R.ratio*R.d → q.gaps = 2*R.b →
    (Before p q →
      PairCount f S n [p,p,q] p q R.deficit (R.threshold p.gaps) (R.wins n p.gaps) ∧
      JointWins S f p p q n (R.wins n p.gaps) R.rare R.deficit (R.threshold p.gaps)) ∧
    (Before q p →
      PairCount f S n [p,q,p] q p R.deficit (R.threshold p.gaps) (R.wins n p.gaps) ∧
      JointWins S f p q p n (R.wins n p.gaps) R.rare R.deficit (R.threshold p.gaps))

theorem cross_transfer (h : P.Valid) (hi : i ∈ P.bands)
    (hc : H ≤ c) (he : e ≤ c) (hg : P.gap ≤ P.w)
    (hm : Reach e (P.F^200)) (hd : P.N^2 ≤ v.book.D c)
    (ha : AliasBound (v.book.W m e) X (v.book.D c))
    (ht : FullCross (P.plan i) (h.scope hi) S (v.book.W m e))
    (hx : X ⊆ S) :
    CrossTests (P.plan i) (h.scope hi) X (v.book.W (min m c) e) := by
  intro p hp n hn hn' q hq hq' hq''
  have h₁ := (Nat.mul_le_mul hp.2.2 hp.1.2.2.le).trans ((h.extent hi).trans hd)
  have h₂ : q.gaps*q.step ≤ v.book.D c := by
    rw [hq'']
    refine (Nat.mul_le_mul_left _ hq'.le).trans ?_
    change 2*P.b*(2^P.gap*2^i) ≤ _
    rw [← mul_assoc]
    refine ((Nat.mul_le_mul_right _ (step_width h hg)).trans (short_width h hi)).trans ?_
    refine le_trans ?_ hd
    rw [sq]
    exact Nat.mul_le_mul_right _ ((P.power (by decide)).trans (h.strong hi))
  have h₃ : v.book.D c+v.book.D c+v.book.D c ≤ P.F^2*v.book.D c := by
    rw [show v.book.D c+v.book.D c+v.book.D c = 3*v.book.D c by ring]
    exact Nat.mul_le_mul_right _ ((le_trans (by decide : 3 ≤ 256) h.bits).trans
      (Nat.le_self_pow (by decide) _))
  have h₄ : (P.plan i).threshold p.gaps+(P.plan i).deficit+(P.plan i).deficit ≤
      p.gaps+1+(q.gaps+1) := by
    rw [hq'']
    change p.gaps+P.b/64+P.b/128+P.b/128 ≤ p.gaps+1+(2*P.b+1)
    omega
  have hr := Recipe.Valid.shorten (m := m) v hc he hm
  obtain ⟨h₅,h₆⟩ := ht p hp n hn hn' q hq hq' hq''
  constructor
  · intro hbefore
    obtain ⟨hcount,hwin⟩ := h₅ hbefore
    exact hcount.joint hwin hx ha hr h₁ h₂ h₄ h₃
  · intro hbefore
    obtain ⟨hcount,hwin⟩ := h₆ hbefore
    exact hcount.joint hwin hx ha hr h₂ h₁ (h₄.trans_eq (add_comm _ _)) h₃

end
end Erdos1183.Tree.Compare
