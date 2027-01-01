import Erdos1183.TerminalJointSwitch
import Erdos1183.TerminalGiantTotal

/-! A single word-side test used for the two boundary copies, the
two ordered sides and the later incoming comparison. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {S : Finset ℕ} {primary p q : RunRow}
variable {n X C δ w A H k Z d e r h b m c K : ℕ} {ok : ℕ → Prop}

/-- A lower bound on the union accounts for all geometric
collisions, including those between different step sizes. -/
def Jointed (S : Finset ℕ) (key : ℤ → γ) (primary : RunRow) (ok : ℕ → Prop)
    (n A r m X C δ w : ℕ) :=
  ∀ p q : RunRow, ok p.step → ok q.step → r ≤ p.gaps + m → r ≤ q.gaps + m →
    p.gaps ≤ A → q.gaps ≤ A → 2*r ≤ (p.sites 0 ∪ q.sites 0).card + m →
      JointWins S key primary p q n X C δ w

theorem Jointed.switch (hh : Jointed S key primary ok n A r m X C δ w)
    (B : Budget U A H C k Z)
    (ht : ok e) (hp : 0 < h) (hs : h < e) (hr : r ≤ A) (hd : d ≤ H*n)
    (hw : w+δ+δ ≤ 2*r) (he : ((r*e+h:ℕ):ℤ) ≤ 3*M^2*(d:ℤ)) (b : ℕ) :
    (success S n [primary,⟨b,e,r⟩,⟨b+h,e,r⟩]).card ≤ X := by
  apply B.switch (w := w) (δ := δ) hp hs hr hd (by omega) he
  refine hh ⟨b,e,r⟩ ⟨b+h,e,r⟩ ht ht (Nat.le_add_right _ _) (Nat.le_add_right _ _) hr hr ?_
  rw [staggered b r hp hs]
  omega

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a s u v : ℕ} {Y : Finset α}

theorem Jointed.choice (hh : Jointed S key primary ok (weight wt Y) A r m X C δ w)
    (B : Budget U A H C k Z) (hd : d ≤ H*weight wt Y)
    (hw : w+δ+δ+2*c+m ≤ 2*r)
    (hk : LightCap wt Y K) (hmain : AllStarts S wt Y primary)
    (hp : AllStarts S wt Y p) (hq : AllStarts S wt Y q)
    (ht : ok p.step) (ht' : ok q.step)
    (hr : r ≤ p.gaps + m) (hr' : r ≤ q.gaps + m)
    (ha : p.gaps ≤ A) (ha' : q.gaps ≤ A)
    (hu : 2*r ≤ (p.sites 0 ∪ q.sites 0).card + m) :
    (Tree.traces Y).card ≤ X*K ∨
      ∃ t l i, ((t,l),i) ∈ Angle.nominees U p q c d ∧
        weight wt Y+1 ≤ k*(marks U p q d (weight wt Y) t l i).card := by
  have hwin := hh p q ht ht' hr hr' ha ha' hu
  rcases B.nominate (c := c) ha ha' hd (by omega) hwin with h | ⟨t,l,i,hm,h⟩
  · left
    exact hk.joint (by simpa using And.intro hmain (And.intro hp hq)) h
  · right
    exact ⟨t,l,i,hm,by rwa [card_marks]⟩

theorem Pair.choice (P : Rows wt cw u v ok r m σ.T)
    (hb : Suitable σ wt β) (hs : Band J wt σ.H σ.M s u v)
    (hl : σ.L ≤ weight wt (light J u v))
    (hpos : ∀ x, 0 < wt x)
    (hg : ∀ e, ok e → Legal (combined wt cw) σ.T σ.h σ.p e)
    (hcap : ∀ e, ok e → RowBound
       (idealWeights (inducedWeight (combined wt cw) (largeBlock α β u v))) e A)
    (hsite : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S)
    (he : (σ.E:ℤ) ≤ 3*M^2*(d:ℤ))
    (hh : Jointed S key primary ok (weight wt (light J u v)) A r m X C δ w)
    (B : Budget U A H C k Z) (hd : d ≤ H*weight wt (light J u v))
    (hw : w+δ+δ+2*(2*σ.h)+m ≤ 2*r)
    (hk : LightCap (combined wt cw) (liftBlock (light J u v) β) K)
    (hmain : AllStarts S (combined wt cw) (liftBlock (light J u v) β) primary) :
    (Tree.traces (liftBlock (light J u v) β)).card ≤ X*K ∨
      ∃ Y : Finset ℕ, weight wt (light J u v)+1 ≤ k*Y.card ∧
        ∀ z ∈ Y, Visible σ J wt cw U a d s z := by
  have hp := clock_patch (β := β) J hs.ordered hs.bound
  have heq := lift_weight wt cw (light J u v)
  rw [← heq] at hh hd
  have hc := hh.choice B hd hw hk hmain (hp.all_starts P.p hsite) (hp.all_starts P.q hsite)
    P.left P.right P.long₁ P.long₂ (P.p.cap (hcap _ P.left)) (P.q.cap (hcap _ P.right))
    (P.union_bound _)
  rw [heq] at hc
  rcases hc with hc | ⟨t,l,i,ho,hY⟩
  · exact Or.inl hc
  right
  refine ⟨_,hY,?_⟩
  intro z hz
  obtain ⟨hlit,e,hf,hsig⟩ := P.tickets hb hs hl hpos hg he ho hz
  exact ⟨hlit,i,e,hf,hsig⟩

end Erdos1183.Terminal.Giant
