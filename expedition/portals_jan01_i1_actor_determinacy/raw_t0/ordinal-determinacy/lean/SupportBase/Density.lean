import SupportBase.Relations

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Pool
open Names OrdinalDefinition SmallRange.Prefix
variable {P Q T Y E J S N R t u v w p q r s e h k l M G a b c d n : Z} {ι : Type}

def restrict (F : Operation) : Operation := fun M Q x y z s => s ∈ Q ∧ F M Q x y z s

theorem Family.realize {F : Operation} (m : ModelsZF D) (f : Family D H K Q P B)
    (c : OrdinalDefinition.Code F) (x' : Local D H x) (y' : Local D H y) (z' : Local D H z)
    (l : s ∈ Q) (v : F D Q x y z s)
    (mono : ∀ s ∈ Q, ∀ t ∈ Q, s ⊆ t → F D Q x y z s → F D Q x y z t) :
    ∃ p ∈ P, ∀ s ∈ Q, pair p s ∈ B ↔ F D Q x y z s := by
  have q := f.packets.1
  have r : OrdinalDefinition.Code (restrict F) :=
    fun i j k l u => Expressible.conj (Expressible.member u i) (c i j k l u)
  obtain ⟨C,b,h⟩ := separate m r q x' y' z' q.1 (fun _ _ h => h.1)
  have sub : C ⊆ Q := fun _ a => ((h _ (m.trans _ b.1 a)).mp a).1
  have d (s) (a : s ∈ Q) : s ∈ C ↔ F D Q x y z s :=
    (h s (m.trans _ q.1 a)).trans (and_iff_right a)
  obtain ⟨p,k,u⟩ := f.contains C b sub
    ⟨⟨_,l,(d s l).mpr v⟩,fun i a t j w =>
      (d _ j).mpr (mono i (sub a) t j w ((d i (sub a)).mp a))⟩
  exact ⟨_,k,fun _ l => (u _ l).trans (d _ l)⟩

def badOp : Operation := fun _ Q E B _ s =>
  ∀ t ∈ Q, s ⊆ t → ∀ p ∈ E, pair p t ∉ B

theorem bad_code : OrdinalDefinition.Code badOp := by
  intro ι i j k l r
  unfold badOp
  firstOrder

theorem Family.dense (m : ModelsZF D) (f : Family D H K Q P B)
    (o : Order D H Q P R B) (e : Local D H E) (d : Dense (· ∈ P) (relates R) E)
    (a : s ∈ Q) : ∃ t ∈ Q, s ⊆ t ∧ ∃ p ∈ E, pair p t ∈ B := by
  by_contra h
  have bad : badOp D Q E B E s := fun t k l p u w => h ⟨_,k,l,_,u,w⟩
  obtain ⟨p,k,u⟩ := f.realize m bad_code e f.read e a bad
    (fun _ _ _ _ l b _ g t => b _ g (fun _ j => t (l j)))
  obtain ⟨q,y,v⟩ := d.2.1 _ k
  have qp := d.1 q y
  obtain ⟨t,i,r⟩ := f.starts q qp
  have no := (u _ i).mp ((o.test q qp p k).mp v t i r)
  exact no t i (fun _ j => j) q y r

def meetOp : Operation := fun _ _ B p q s => pair p s ∈ B ∧ pair q s ∈ B

theorem meet_code : OrdinalDefinition.Code meetOp := by
  intro ι i j k l r
  unfold meetOp
  firstOrder

theorem Family.joint (m : ModelsZF D) (ok : K.IsOrdinal) (f : Family D H K Q P B)
    (o : Order D H Q P R B) (a : s ∈ Q) (i : p ∈ P) (j : q ∈ P)
    (u : pair p s ∈ B) (v : pair q s ∈ B) :
    ∃ r ∈ P, relates R r p ∧ relates R r q ∧ pair r s ∈ B := by
  have b (p : Z) (k : p ∈ P) : Local D H p := Names.atom (m.trans _ f.conditions.1 k)
    (.inl (ok.mem (f.subset k)))
  obtain ⟨r,t,h⟩ := f.realize m meet_code f.read (b p i) (b q j) a ⟨u,v⟩
    (fun s his t hit l w => ⟨f.extend p i s his w.1 t hit l,f.extend q j s his w.2 t hit l⟩)
  exact ⟨_,t,(o.test _ t _ i).mpr (fun _ k z => ((h _ k).mp z).1),
    (o.test _ t _ j).mpr (fun _ k z => ((h _ k).mp z).2),(h _ a).mpr ⟨u,v⟩⟩

end Pool
end
end VerificationMaster.Support
