import VerificationMaster.Evaluate

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

open Iteration

def Always (P R p : Z) (Q : Z → Z → Prop) :=
  ∀ i ∈ omegaZ, ∀ q ∈ P, relates R q p → ∃ r ∈ P, relates R r q ∧ Q r i
def Bad (P R : Z) (Q : Z → Z → Prop) :=
  P.sep fun q => ∃ i ∈ omegaZ, ¬∃ r ∈ P, relates R r q ∧ Q r i

theorem lower {Q : Z → Z → Prop} (d : Base M P R) (gen : Generic M P R g)
    (c : Bad P R Q ∈ M)
    (h : ∀ i ∈ omegaZ, ∀ q ∈ g, ∃ r ∈ P, relates R r q ∧ Q r i) :
    ∃ p ∈ g, Always P R p Q := by
  rcases d.decide gen c with ⟨p,k,a⟩|⟨p,k,a⟩
  · obtain ⟨i,l,z⟩ := (mem_sep.mp a).2
    exact (z (h i l p k)).elim
  refine ⟨p,k,?_⟩
  intro i l q z w
  by_contra no
  exact a ⟨q,mem_sep.mpr ⟨z,_,l,no⟩,w⟩

variable (d : Base M P R) (gen : Generic M P R g)
include d gen

omit d gen in
theorem Name.down (d : Base M P R) (n : Name M omegaZ P R p X a) (k : relates R q p) :
    Name M omegaZ P R q X a := fun i h r u l => n i h r u (d.chain l k)

theorem graph_name (v : Graph g a X x) (ha : a ∈ M) (hx : X ∈ M) :
    ∃ p ∈ g, Name M omegaZ P R p X a := by
  apply lower (Q := fun q i => Works M P R a q i X) d gen
  · have c : Expressible (fun W (v : Option (Fin 5) → Z) =>
        ∃ i ∈ v (some 0), ¬∃ r ∈ v (some 1), relates (v (some 2)) r (v none) ∧
          Works W (v (some 1)) (v (some 2)) (v (some 3)) r i (v (some 4))) := by
      unfold relates
      apply Expressible.bounded
      apply Expressible.neg
      apply Expressible.bounded
      apply Expressible.conj
      · firstOrder
      apply works_code
    exact c.sep d.model d.order.conditions ![omegaZ,P,R,a,X] (by
      intro i; fin_cases i; exact d.model.omega_mem; exact d.order.conditions; exact d.order.order
      exact ha; exact hx)
  intro i l q k
  obtain ⟨y,h,_⟩ := v.1.2 _ l
  obtain ⟨s,b,t⟩ := (v.2 _ l _).mp h
  obtain ⟨r,z,u,w⟩ := gen.directed _ k _ b
  refine ⟨r,gen.cond _ z,u,⟨y,(pair_mem_prod.mp (v.1.1 h)).2,_,gen.cond _ b,w,t⟩,?_⟩
  intro A _ B _ f g
  exact (UniversalDet.isFunc_iff.mp v.1).2.1
    ((v.2 _ l _).mpr (active gen z f)) ((v.2 _ l _).mpr (active gen z g))

theorem nice (z : x ∈ extension M g) (v : IsFunc omegaZ X x) (hx : X ∈ M) :
    ∃ a ∈ M, Graph g a X x := by
  obtain ⟨τ,w,rfl⟩ := (eval_extension M g _).mp z
  obtain ⟨t,ht⟩ := gen.nonempty
  have m := d.model
  let B := prod omegaZ X
  have h := m.product m.omega_mem hx
  let L := Forcing.table M P R t τ B
  have l : L ∈ M := table_mem d (d.point (gen.cond _ ht)) w h
  let A := filterPairs (prod P B) fun p z => pair z p ∈ L
  have c : A ∈ M := by
    have f : Forcing.Definable (α := Fin 1) (fun _ u x y => pair y x ∈ u 0) := by
      intro β u x y; firstOrder
    exact TA.internal_pairs m (m.product d.order.conditions h) (@f) (v := fun _ => L) (fun _ => l)
  have q := Forcing.reads d gen ht w h
  refine ⟨A,c,v,?_⟩
  intro i _ y
  constructor
  · intro r
    obtain ⟨p,k,a⟩ := (q.truth _ (v.1 r)).mp r
    exact ⟨p,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨gen.cond _ k,v.1 r⟩,a⟩⟩
  rintro ⟨p,k,r⟩
  obtain ⟨b,z⟩ := pair_filterPairs.mp r
  exact (q.truth _ (pair_mem_prod.mp b).2).mpr ⟨_,k,z⟩

end
end VerificationMaster.Nice
