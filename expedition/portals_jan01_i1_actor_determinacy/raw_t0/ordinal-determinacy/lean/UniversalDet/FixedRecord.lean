import UniversalDet.FixedRule

/-!
# The ground test

For a fixed trace z, E records some decisions to put countable subsets
into the club. Its only requirements are local density along z and a
prediction about the second name whenever a condition covers the trace.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

def Offers (V z E t a : Z) :=
  ∃ b ∈ z, b ∈ V ∧ Included a b ∧ pair t b ∈ E

def Local (P R q V z E : Z) :=
  ∀ a ∈ z, a ∈ V → ∀ t ∈ z, t ∈ P → relates R t q →
    ∃ r ∈ z, r ∈ P ∧ relates R r t ∧ Offers V z E r a

def Hit (P R V z E t a : Z) :=
  a ∈ V → ∃ r ∈ P, relates R t r ∧ Offers V z E r a

def Covers (P R V z E t : Z) := ∀ a ∈ z, Hit P R V z E t a

def Positive (P R q V z E B : Z) :=
  ∀ t ∈ P, relates R t q → Covers P R V z E t →
    ∃ r ∈ P, relates R r t ∧ pair r z ∈ B

def found (D P R q V L B : Z) :=
  L.sep fun z => ∃ E ∈ D, Local P R q V z E ∧ Positive P R q V z E B

theorem found_in (b : Base D P R) (hq : q ∈ P) (hv : V ∈ D) (hl : L ∈ D)
    (hb : B ∈ D) : found D P R q V L B ∈ D := by
  have code : Expressible (fun M (v : Option (Fin 5) → Z) =>
      ∃ E ∈ M, Local (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none) E ∧
        Positive (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none) E (v (some 4))) := by
    unfold Local Positive Covers Hit Offers Included relates
    firstOrder
  exact code.sep b.model hl ![P,R,q,V,B] (by
    intro i; fin_cases i
    · exact b.order.conditions
    · exact b.order.order
    · exact b.point hq
    · exact hv
    · exact hb)

def cone (P R q z : Z) := P.sep fun t => t ∈ z ∧ relates R t q

theorem cone_in (b : Base D P R) (hq : q ∈ P) (hz : z ∈ D) :
    cone P R q z ∈ D := by
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      v none ∈ v (some 0) ∧ relates (v (some 1)) (v none) (v (some 2))) := by
    unfold relates
    firstOrder
  exact code.sep b.model b.order.conditions ![z,R,q]
    (by intro i; fin_cases i; exact hz; exact b.order.order; exact b.point hq)

theorem induced_base (b : Base D P R) (ha : A ∈ D) (sub : A ⊆ P) :
    Base D A (induced R A) := by
  refine ⟨b.model,ha,b.model.intersection b.order.order (b.model.product ha ha),
    fun _ l => (mem_inter.mp l).2,fun _ u => imposed.mpr ⟨b.reflexive (sub u),u,u⟩,?_⟩
  intro x y z l k
  exact imposed.mpr ⟨b.chain (imposed.mp l).1 (imposed.mp k).1,
    (imposed.mp l).2.1,(imposed.mp k).2.2⟩

theorem Hit.mono {u : Z} (b : Base D P R) (h : Hit P R V z E t a)
    (ut : relates R u t) : Hit P R V z E u a := by
  intro k
  obtain ⟨r,hr,l,w⟩ := h k
  exact ⟨r,hr,b.chain ut l,w⟩

theorem Local.step (b : Base D P R) (h : Local P R q V z E) (ha : a ∈ z)
    (ht : t ∈ cone P R q z) :
    ∃ u ∈ cone P R q z, relates R u t ∧ Hit P R V z E u a := by
  obtain ⟨pt,zt,tq⟩ := mem_sep.mp ht
  by_cases k : a ∈ V
  · obtain ⟨r,zr,pr,rt,w⟩ := h a ha k t zt pt tq
    exact ⟨r,mem_sep.mpr ⟨pr,zr,b.chain rt tq⟩,rt,fun _ => ⟨r,pr,b.reflexive pr,w⟩⟩
  exact ⟨t,ht,b.reflexive pt,fun av => (k av).elim⟩

end
end UniversalDet.Fixed
