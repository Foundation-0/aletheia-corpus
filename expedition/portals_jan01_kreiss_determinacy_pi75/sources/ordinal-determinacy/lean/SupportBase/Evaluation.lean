import SupportBase.Actions

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
variable {t u v w p q r s e h k l M G : Z} {ι : Type}

def key (t i j k l : Z) := pair (pair t t) (pair (pair i j) (pair k l))

def Formed (D t i j k l e : Z) :=
  ∃ p ∈ D, ∃ q ∈ D, ∃ r ∈ D, ∃ s ∈ D,
    p = pair t t ∧ q = pair i j ∧ r = pair k l ∧ s = pair q r ∧ e = pair p s

def Row (D G e x : Z) :=
  (∃ t ∈ D, Join.Numeral 0 t ∧ e = pair t x) ∨
  ∃ t ∈ D, ∃ i ∈ D, ∃ j ∈ D, ∃ k ∈ D, ∃ l ∈ D, Formed D t i j k l e ∧
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, ∃ d ∈ D,
    pair i a ∈ G ∧ pair j b ∈ G ∧ pair k c ∈ G ∧ pair l d ∈ G ∧ Active D t a b c d x

def Safe (D G : Z) := ∀ e ∈ D, ∀ x ∈ D, pair e x ∈ G → Row D G e x

def Eval (D e x : Z) := ∃ G ∈ D, Safe D G ∧ pair e x ∈ G

theorem row_code (g i x : ι) : Expressible (fun M v => Row M (v g) (v i) (v x)) := by
  unfold Row Formed
  firstOrder


theorem eval_code (i x : ι) : Expressible (fun M v => Eval M (v i) (v x)) := by
  unfold Eval Safe
  firstOrder


theorem Formed.key_eq (r : Formed D t i j k l e) : e = key t i j k l := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,q⟩ := r
  exact q

theorem ranks (x y : Z) : x.rank < (pair x y).rank ∧ y.rank < (pair x y).rank := by
  have p := rank_lt_of_mem (show ({x,y} : Z) ∈ pair x y by simp [pair])
  exact ⟨(rank_lt_of_mem (show x ∈ ({x,y} : Z) by simp)).trans p,
    (rank_lt_of_mem (show y ∈ ({x,y} : Z) by simp)).trans p⟩

theorem different (t x : Z) : natZ 0 ≠ pair t x := by
  rw [show natZ 0 = ∅ by simp [natZ]]
  intro h
  exact notMem_empty _ (h.symm ▸ (show ({t,x} : Z) ∈ pair t x by simp [pair]))

theorem deterministic (m : ModelsZF D) (p : Eval D e x) (q : Eval D e y) : y = x := by
  obtain ⟨G,hg,u,r⟩ := p
  obtain ⟨F,hf,v,s⟩ := q
  suffices all : ∀ (α : Ord), ∀ i : Z, i.rank = α → ∀ x y, pair i x ∈ G → pair i y ∈ F →
      y = x from all _ e rfl x y r s
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rintro e rfl x y px py
    have h := m.trans _ hg px
    have he := fst_in m.trans h
    have hy := snd_in m.trans (m.trans _ hf py)
    have one := u _ he _ (snd_in m.trans h) px
    have two := v _ he _ hy py
    rcases one with ⟨t,_,a,rfl⟩|⟨t,_,i,_,j,_,k,_,l,_,f,a,_,b,_,c,_,d,_,p₁,p₂,p₃,p₄,act⟩
    · obtain rfl := Join.numeral_iff.mp a
      rcases two with ⟨_,_,_,d⟩|⟨_,_,_,_,_,_,_,_,_,_,d,_⟩
      · exact (pair_inj.mp d).2.symm
      exact (different _ _ (pair_inj.mp d.key_eq).1).elim
    obtain rfl := f.key_eq
    rcases two with ⟨_,_,n,z⟩|⟨t',_,i',_,j',_,k',_,l',_,z,a',_,b',_,c',_,d',_,q₁,q₂,q₃,q₄,bct⟩
    · obtain rfl := Join.numeral_iff.mp n
      exact (different _ _ (pair_inj.mp z.symm).1).elim
    have eq := z.key_eq
    simp only [key,pair_inj] at eq
    obtain ⟨⟨rfl,_⟩,⟨rfl,rfl⟩,rfl,rfl⟩ := eq
    have high := (ranks (pair t t) (pair (pair i j) (pair k l))).2
    have lft := (ranks (pair i j) (pair k l)).1.trans high
    have rgt := (ranks (pair i j) (pair k l)).2.trans high
    have a₁ := ih _ ((ranks i j).1.trans lft) i rfl _ _ p₁ q₁
    have a₂ := ih _ ((ranks i j).2.trans lft) j rfl _ _ p₂ q₂
    have a₃ := ih _ ((ranks k l).1.trans rgt) k rfl _ _ p₃ q₃
    have a₄ := ih _ ((ranks k l).2.trans rgt) l rfl _ _ p₄ q₄
    rw [a₁,a₂,a₃,a₄] at bct
    exact active_det hy act bct

end Names
end
end VerificationMaster.Support
