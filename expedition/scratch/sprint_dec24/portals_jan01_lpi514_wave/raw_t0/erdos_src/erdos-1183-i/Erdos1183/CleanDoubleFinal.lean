import Erdos1183.CleanDoubleSpan
import Erdos1183.TerminalRecipeWord

/-! The overlap estimate on the full layout. Only the primary
row needs nearly full rank. A second row of rank b and length
2 b + 1 suffices. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Angle Giant Growth Growth.Design Word
open scoped Classical
noncomputable section

variable {P : Recipe} {i h m c e M j : ℕ} {v : Kit h}
    {X : Finset ℕ} {p q : RunRow}

theorem Valid.thin_double (H : P.Valid) (hi : i ∈ P.bands)
    (hc : h ≤ c) (he : e ≤ c) (hm : Reach e (P.F^200)) (hr : rank c+1 ≤ P.F)
    (hd : P.N^2 ≤ v.book.D c)
    (ha : AliasBound (v.book.W m e) X (v.book.D c))
    (hp : (P.plan i).Main p) (hq : q.gaps = 2*P.b)
    (hs : (P.plan i).ratio*(P.plan i).d ≤ q.step)
    (hl : P.floor i ≤ M)
    (hx : p.sites j ⊆ X) (hy : q.sites j ⊆ X)
    (h₁ : p.gaps+1-P.b/128 ≤ (letters (v.book.W m e) p j).card)
    (h₂ : P.b ≤ (letters (v.book.W m e) q j).card)
    (hn : ¬ Many (v.book.W m e) p q ((P.plan i).threshold p.gaps) j) :
    (thin (v.book.W m e) p q M (p.gaps+1-P.b/128) P.b
      ((P.plan i).threshold p.gaps)).card * P.F^24 ≤ M+1 := by
  have hw : (P.plan i).threshold p.gaps+2+P.b/8 ≤ p.gaps+1-P.b/128+P.b := by
    have hs := H.small
    have hp := (Nat.mul_pos H.pos H.pos).trans_le H.height
    change p.gaps+P.b/64+2+P.b/8 ≤ _
    omega
  have ht : p.gaps*p.step ≤ v.book.D c :=
    (Nat.mul_le_mul hp.2.2 hp.1.2.2.le).trans ((H.extent hi).trans hd)

  have hu : v.book.D c+v.book.D c+q.gaps*(3*v.book.D c) ≤ P.F^2*v.book.D c := by
    rw [hq,show v.book.D c+v.book.D c+2*P.b*(3*v.book.D c) =
      (2+6*P.b)*v.book.D c by ring]
    have h₃ : 8*P.F ≤ P.F^2 :=
      (Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)).trans (sq _).ge
    have h₄ := H.room.trans H.cap
    have h₅ := P.positive
    exact Nat.mul_le_mul_right _ (by omega)
  have ht' := ha.two_hits hx hy ht h₁ h₂ ((Nat.le_add_right _ _).trans hw) hn hu
  rw [(Valid.shorten v hc he hm).thin_eq ht']
  have hq' : q.gaps ≤ P.cap := hq.le.trans (hp.2.1.trans hp.2.2)
  have hg := H.good (H.frame v m hr hm) hi
  refine hg.budget.thin_price hp.2.2 hq' ?_ ?_ ?_ hw ?_
  · exact (show (p.gaps:ℤ) ≤ (P.cap:ℤ) by exact_mod_cast
      (show p.gaps ≤ P.cap from hp.2.2)).trans hg.room
  · exact (show (q.gaps:ℤ) ≤ (P.cap:ℤ) by exact_mod_cast hq').trans hg.room
  · exact (Nat.mul_le_mul_right _ hp.2.2).trans_lt (hg.compare _ _ hp.1 hs)
  exact (hg.tall _ hp.1).trans (Nat.mul_le_mul_left _ hl)

end
end Erdos1183.Terminal.Run.Recipe
