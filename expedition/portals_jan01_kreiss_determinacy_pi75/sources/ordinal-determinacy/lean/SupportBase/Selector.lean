import SupportBase.Index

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

def Selected (D G i x : Z) := ∃ e ∈ D, pair i e ∈ G ∧ Eval D e x

def chooseOp : Operation := fun M X I G _ p =>
  ∃ a ∈ M, a ⊆ X ∧ ∃ y ∈ a, p = pair a y ∧ ∃ i ∈ I,
    Selected M G i y ∧ ∀ j ∈ i, ∀ u ∈ a, ¬ Selected M G j u

theorem choose_code : OrdinalDefinition.Code chooseOp := by
  intro ι i j k l r
  unfold chooseOp Selected
  firstOrder

theorem choice_result (m : ModelsZF D) (h : Local D H X) (p : Local D H I)
    (o : I.IsOrdinal) (q : Local D H G) (e : UniqueValues G)
    (k : ∀ x ∈ X, ∃ i ∈ I, Selected D G i x) :
    ∃ w : Selection D X, Local D H w.graph := by
  obtain ⟨Y,v,b⟩ := separate m choose_code h p q h (m.product (m.power _ h.1) h.1)
    (by rintro _ _ ⟨_,a,r,_,l,rfl,_⟩; exact pair_mem_prod.mpr ⟨mem_powers.mpr ⟨a,r⟩,r l⟩)
  refine ⟨⟨Y,v.1,?_⟩,v⟩
  intro a ha s n
  have w : ∃ i ∈ I, ∃ y ∈ a, Selected D G i y := by
    obtain ⟨x,r⟩ := n
    obtain ⟨j,t,u⟩ := k _ (s r)
    exact ⟨_,t,_,r,u⟩
  obtain ⟨i,⟨g,y,l,u⟩,first⟩ := ZFSet.mem_wf.has_min
    {i | i ∈ I ∧ ∃ y ∈ a, Selected D G i y} w
  have low : ∀ j ∈ i, ∀ x ∈ a, ¬ Selected D G j x :=
    fun j jv x xv z => first j ⟨o.isTransitive _ g jv,x,xv,z⟩ jv
  have r := m.ordered ha (m.trans _ ha l)
  refine ⟨_,l,(b _ r).mpr ⟨_,ha,s,_,l,rfl,_,g,u,low⟩,?_⟩
  intro z hz
  obtain ⟨a',_,_,w,t,f,j,l',u',low'⟩ := (b _ (m.trans _ v.1 hz)).mp hz
  obtain ⟨rfl,rfl⟩ := pair_inj.mp f
  rcases (o.mem g).mem_trichotomous (o.mem l') with r|rfl|r
  · exact (low' _ r _ l u).elim
  · obtain ⟨c,_,c₁,c₂⟩ := u
    obtain ⟨d,_,d₁,d₂⟩ := u'
    obtain rfl := e c₁ d₁
    exact deterministic m c₂ d₂
  exact (low _ r _ t u').elim

theorem Base.selector (z : Base D H) (a : A ∈ H) (h : H = sectionL D ∅ A)
    (inside : H = sectionL H ∅ A) (bound : Local D H X) (cover : ∀ y ∈ X, Local D H y) :
    ∃ w : Selection D X, Local D H w.graph := by
  obtain ⟨I,i,o,G,g,u,k⟩ := z.index a h inside bound.1 cover
  exact choice_result z.m bound (z.atom i) o (z.atom g) u k

end Names
end
end VerificationMaster.Support
