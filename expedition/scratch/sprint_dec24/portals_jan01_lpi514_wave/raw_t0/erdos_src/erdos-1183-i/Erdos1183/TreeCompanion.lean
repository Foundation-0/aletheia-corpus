import Erdos1183.TreeDuet
import Erdos1183.TreeFocal
import Erdos1183.TreeAnchor

/-! A fixed incoming row may be attached to every light start. Only
the case of comparable or smaller steps needs geometric input. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote Erdos1183.Angle
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Erdos1183.Angle.Frame ι M key} {Y : ι → ℕ}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Extension α}
    {u v t s j k d e a z x n N B Z : ℕ}
    {σ : Scope} {K G : Finset β} {S D A : Finset ℕ}
    {E : Finset (Finset (α ⊕ β))} {p q : RunRow} {R : Plan}

def CrossTests (R : Plan) (σ : Scope) (S : Finset ℕ) (key : ℤ → γ) :=
  ∀ p, R.Main p → ∀ n, σ.L ≤ n → n < σ.M → ∀ q : RunRow,
    0 < q.step → q.step < R.ratio*R.d → q.gaps = 2*R.b →
    (Before p q → JointWins S key p p q n (R.wins n p.gaps)
      R.rare R.deficit (R.threshold p.gaps)) ∧
    (Before q p → JointWins S key p q p n (R.wins n p.gaps)
      R.rare R.deficit (R.threshold p.gaps))

structure Companion (wt : α → ℕ) (cw : β → ℕ) (a N B : ℕ) (S A : Finset ℕ)
    (R : Plan) (U : Erdos1183.Angle.Frame ι M key) (Y : ι → ℕ) where
  base : ℕ
  step : ℕ
  pos : 0 < step
  span : weight wt univ < N
  support : ∀ I, IsIdeal I → ∀ y ∈ row base step (2*R.b), y+weight wt I ∈ S
  named : base ∈ A
  names : ∀ K, IsIdeal K → a+weight cw K ∈ A
  loss : R.deficit ≤ 2*R.b
  small : R.cap*2 ≤ B
  short : 2*R.b*R.ratio ≤ B
  apart : step < R.ratio*R.d → ∀ K, IsIdeal K →
    a+weight cw K+B*R.d < base ∨ base+B*R.d < a+weight cw K
  clear : step < R.ratio*R.d → ∀ K, IsIdeal K → ∀ t ≤ 2*R.b, ∀ x < N, ∀ y < N, ∀ i,
    ¬Slow (U.data i) (Y i) N (reading (a+weight cw K+x) (base+t*step+y))

theorem ClearPair.rev (h : ClearPair U Y N n p q) : ClearPair U Y N n q p :=
  fun _ hj _ ht _ hl i hh => h _ hj _ hl _ ht i hh.reverse

namespace Companion
variable (C : Companion wt cw a N B S A R U Y)

def follower (x : ℕ) : RunRow := ⟨C.base+x,C.step,2*R.b⟩

theorem attach (hx : Centre J wt cw u v x) :
    AllStarts S (combined wt cw) (liftBlock (light J u v) β) (C.follower x) :=
  hx.attach C.support

theorem cleans (hf : C.step < R.ratio*R.d)
    (hp : Centred J wt cw u v a p) (hx : Centre J wt cw u v x) :
    ClearPair U Y N (weight wt (light J u v)) p (C.follower x) := by
  intro j hj t ht l hl i
  obtain ⟨y,K,hy,hK,he⟩ := hp t ht
  have hx' := hx.fits.trans_lt C.span
  have hy' := hy.fits.trans_lt C.span
  rw [lift_weight] at hx' hy'
  have h₁ : point p j t = a+weight cw K+(y+j) := by unfold point;omega
  have h₂ : point (C.follower x) j l = C.base+l*C.step+(x+j) := by
    simp only [point,follower]
    omega
  rw [h₁,h₂]
  exact C.clear hf K hK l hl _ (by omega) _ (by omega) i

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem interval (hf : C.step < R.ratio*R.d) (hm : R.Main p)
    (hK : IsIdeal K) (he : p.base = a+weight cw K+x) :
    p.gaps*p.step ≤ B*R.d ∧ (C.follower x).gaps*(C.follower x).step ≤ B*R.d ∧
      (Before p (C.follower x) ∨ Before (C.follower x) p) := by
  have h₁ : p.gaps*p.step ≤ B*R.d :=
    (Nat.mul_le_mul hm.2.2 hm.1.2.2.le).trans
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ C.small)
  have h₂ : 2*R.b*C.step ≤ B*R.d :=
    (Nat.mul_le_mul_left _ hf.le).trans
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ C.short)
  refine ⟨h₁,h₂,?_⟩
  simp only [Before,follower]
  have := C.apart hf K hK
  omega


include C in
theorem passage (hg : R.Good σ U) (ht : R.Tests σ S key) (hc : CrossTests R σ S key)
    (hp : Prepared R σ J wt cw S E D u v p) (hh : Centred J wt cw u v a p)
    (hn : σ.L ≤ weight wt (light J u v)) :
    E.card ≤ R.err ∨ ∃ x, Centre J wt cw u v x ∧
      Crowd U Y N (weight wt (light J u v)) R.d B x R.event A := by
  have he := lift_weight wt cw (light J u v)
  have hn' := hn.trans he.ge
  obtain ⟨x,K,hx,hK,hp₀⟩ := hh 0 (Nat.zero_le _)
  rw [Nat.zero_mul,Nat.add_zero] at hp₀
  have hq := C.attach hx
  rcases le_or_gt (R.ratio*R.d) C.step with hf|hf
  · exact Or.inl (hp.overlap hg ht hn' hf hq)
  have hb := hp.budget hg
  have hm := hp.main
  have ha := hm.2.1
  have hloss := C.loss
  have hfit := (hg.fit _ hm.2).meet
  have hs : R.threshold p.gaps+R.deficit+R.deficit ≤ p.gaps+1+(2*R.b+1) := by omega
  have hu := hc _ hm _ hn' hp.span (C.follower x) C.pos hf rfl
  rw [he] at hu
  have hd := hg.reach.trans (Nat.mul_le_mul_left _ hn)
  have h₀ : x+weight wt (light J u v) < N := by
    rw [← he]
    exact hx.fits.trans_lt C.span
  have hclear := C.cleans hf hh hx
  obtain ⟨h₁,h₂,ho⟩ := C.interval hf hm hK hp₀
  rcases ho with ho|ho
  · rcases duet hb (hu.1 ho) le_rfl ha hd hm.1.1 C.pos hs hp₀ rfl
      (C.names _ hK) C.named h₀ h₁ h₂ ho hclear with h|h
    · rw [← he] at h
      exact Or.inl (hp.saved hg hn' (hp.rank.joint (by simpa using And.intro hp.starts hq) h))
    exact Or.inr ⟨x,hx,h⟩
  · have hs' : R.threshold p.gaps+R.deficit+R.deficit ≤ (C.follower x).gaps+1+(p.gaps+1) :=
      hs.trans (Nat.add_comm _ _).le
    rcases duet hb (hu.2 ho) ha le_rfl hd C.pos hm.1.1 hs' rfl hp₀
      C.named (C.names _ hK) h₀ h₂ h₁ ho hclear.rev with h|h
    · rw [← he] at h
      exact Or.inl (hp.saved hg hn' (hp.rank.joint
        (by simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
          and_true];exact ⟨hp.starts,hq,hp.starts⟩) h))
    exact Or.inr ⟨x,hx,h⟩

end Companion
end
end Erdos1183.Tree.Compare


