import Erdos1183.TreeGather
import Erdos1183.TerminalGiantChoice

/-! At a fixed pair of disjoint rows the simultaneous test
either saves a margin or forces many rapid events. The latter are
recorded at the common horizontal centre, independent of the
chosen temporal positions. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Remote Erdos1183.Angle
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Erdos1183.Angle.Frame ι M key} {Y : ι → ℕ}
    {N n d J x a b j X C A H k Z δ w : ℕ} {S R : Finset ℕ}
    {p q v : RunRow}

def Before (p q : RunRow) := p.base+p.gaps*p.step < q.base

theorem Before.union_size (h : Before p q) (hp : 0 < p.step) (hq : 0 < q.step) :
    (p.sites 0 ∪ q.sites 0).card = (p.gaps+1)+(q.gaps+1) := by
  rw [card_union_of_disjoint]
  · unfold RunRow.sites
    rw [row_card hp,row_card hq]
  apply disjoint_left.mpr
  intro z hz hy
  obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hz
  obtain ⟨l,hl,he⟩ := RunRow.mem_sites.mp hy
  have := Nat.mul_le_mul_right p.step ht
  unfold Before at h
  omega

def ClearPair (U : Erdos1183.Angle.Frame ι M key) (Y : ι → ℕ)
    (N n : ℕ) (p q : RunRow) :=
  ∀ j ≤ n, ∀ t ≤ p.gaps, ∀ l ≤ q.gaps, ∀ i,
    ¬Slow (U.data i) (Y i) N (reading (point p j t) (point q j l))

def Crowd (U : Erdos1183.Angle.Frame ι M key) (Y : ι → ℕ)
    (N n d J x k : ℕ) (R : Finset ℕ) :=
  ∃ T ⊆ range (n+1), n+1 ≤ k*T.card ∧ ∀ j ∈ T, x+j ∈ events U Y N d J R

theorem duet (hB : Budget U A H C k Z) (ht : JointWins S key v p q n X C δ w)
    (hp : p.gaps ≤ A) (hq : q.gaps ≤ A) (hd : d ≤ H*n)
    (hv : 0 < p.step) (hu : 0 < q.step) (hr : w+δ+δ ≤ p.gaps+1+(q.gaps+1))
    (ha : p.base = a+x) (hb : q.base = b+x)
    (hs : a ∈ R) (hs' : b ∈ R) (hn : x+n < N)
    (h₁ : p.gaps*p.step ≤ J*d) (h₂ : q.gaps*q.step ≤ J*d)
    (ho : Before p q) (hc : ClearPair U Y N n p q) :
    (success S n [v,p,q]).card ≤ X ∨ Crowd U Y N n d J x k R := by
  have hw : w+δ+δ+2*0 ≤ (p.sites 0 ∪ q.sites 0).card := by
    rw [ho.union_size hv hu];omega
  rcases hB.nominate hp hq hd hw ht with h | ⟨t,l,i,ht,hsz⟩
  · exact Or.inl h
  obtain ⟨_,ht',_,hl,hg⟩ := nominated ht
  have he : 3*M^2*(d:ℤ) < (columns p q 0 t l).offset := by
    have hp' := Nat.mul_le_mul_right p.step ht'
    change 3*M^2*(d:ℤ) < |((q.base+0+l*q.step:ℕ):ℤ)-((p.base+0+t*p.step:ℕ):ℤ)| at hg
    change 3*M^2*(d:ℤ) < ((q.base+0+l*q.step:ℕ):ℤ)-((p.base+0+t*p.step:ℕ):ℤ)
    unfold Before at ho
    rwa [abs_of_pos (by omega)] at hg
  refine Or.inr ⟨_,filter_subset _ _,hsz,?_⟩
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have hsig := signal_of_long ht' hl hj he
  refine Rapid.mark (J := J)
    ⟨_,_,hsig,hc j hj' t ht' l hl i,?_⟩ (by omega) hs hs'
  have := (Nat.mul_le_mul_right _ ht').trans h₁
  have := (Nat.mul_le_mul_right _ hl).trans h₂
  unfold point
  omega

end
end Erdos1183.Tree.Compare
