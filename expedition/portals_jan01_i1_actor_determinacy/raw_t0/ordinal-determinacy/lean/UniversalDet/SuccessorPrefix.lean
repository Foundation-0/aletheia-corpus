import UniversalDet.SuccessorLower

/-!
# Simultaneous prefix refinement

The original sequence is old. For each n use the dense set of prefix
conditions that either extend all prefix consequences of p_n or cannot
be strengthened to do so. Genericity and countable closure give a
single prefix extending every such consequence, still in the filter.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {P R A S M g p q r : Z}

def tail (P R A S g : Z) :=
  P.sep fun p => ∃ q ∈ g, Admits A R S p q

theorem admits_mono (a : Base M A S) (h : Admits A R S p q) (le : relates S r q) :
    Admits A R S p r := fun _ hx k => a.chain le (h _ hx k)

def decides (A R S p q : Z) :=
  Admits A R S p q ∨ ¬ ∃ r ∈ A, relates S r q ∧ Admits A R S p r

theorem common_prefix (m : ModelsZFC M) (b : Base M P R) (a : Base M A S)
    (cl : LiteralClosed M A S) (gen : Generic M A S g)
    (f : Play (Letter P)) (hf : playZ f ∈ M) (ok : ∀ i, (f i).val ∈ tail P R A S g) :
    ∃ q ∈ g, ∀ i, Admits A R S (f i).val q := by
  let Y := (prod omegaZ A).sep (fun z => ∃ n ∈ omegaZ, ∃ q ∈ A, z = pair n q ∧
    ∃ p ∈ P, pair n p ∈ playZ f ∧ decides A R S p q)
  have hy : Y ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 6) → Z) =>
        ∃ n ∈ v (some 0), ∃ q ∈ v (some 1), v none = pair n q ∧
          ∃ p ∈ v (some 2), pair n p ∈ v (some 3) ∧
            decides (v (some 1)) (v (some 4)) (v (some 5)) p q) := by
      unfold decides Admits relates
      firstOrder
    exact code.sep m.1 (m.1.product m.1.omega_mem a.order.conditions)
      ![omegaZ,A,P,playZ f,R,S] (by
        intro i; fin_cases i
        · exact m.1.omega_mem
        · exact a.order.conditions
        · exact b.order.conditions
        · exact hf
        · exact b.order.order
        · exact a.order.order)
  have d : ListDense A S Y := by
    intro n hn x hx
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    have entry (y) (k : y ∈ A) (h : decides A R S (f i).val y) :
        pair (natZ i) y ∈ Y :=
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hn,k⟩,_,hn,_,k,rfl,_,(f i).property,
        mem_range.mpr ⟨i,rfl⟩,h⟩
    by_cases he : ∃ y ∈ A, relates S y x ∧ Admits A R S (f i).val y
    · obtain ⟨y,k,l,u⟩ := he
      exact ⟨y,k,l,entry y k (.inl u)⟩
    exact ⟨x,hx,a.reflexive hx,entry x hx (.inr he)⟩
  obtain ⟨q,hq,le⟩ := meet_list a (dc_zfc m) cl gen hy d
  refine ⟨q,hq,?_⟩
  intro i
  obtain ⟨y,_,l,h⟩ := le _ (natZ_in_omega i)
  obtain ⟨n,_,z,_,e,p,_,k,t⟩ := (mem_sep.mp h).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  have ep : (f i).val = p := (at_nat f i).mp k
  subst p
  rcases t with u|u
  · exact admits_mono a u l
  obtain ⟨r,hr,k⟩ := (mem_sep.mp (ok i)).2
  obtain ⟨s,hs,sq,sr⟩ := gen.directed _ hq _ hr
  exact (u ⟨s,gen.cond _ hs,a.chain sq l,admits_mono a k sr⟩).elim

theorem joint_in_tail (m : ModelsZFC M) (b : Base M P R) (a : Base M A S)
    (π : Projection P R A S) (paste : Paste P R A S)
    (cp : LiteralClosed M P R) (ca : LiteralClosed M A S) (gen : Generic M A S g)
    (f : Play (Letter P)) (hf : playZ f ∈ M)
    (dec : ∀ i, relates R (f (i+1)).val (f i).val)
    (ok : ∀ i, (f i).val ∈ tail P R A S g) :
    ∃ p ∈ tail P R A S g, ∀ i, relates R p (f i).val := by
  obtain ⟨q,hq,all⟩ := common_prefix m b a ca gen f hf ok
  let E := A.sep (fun x => ∃ r ∈ P, Admits A R S r x ∧
    ∀ n ∈ omegaZ, ∀ p ∈ P, pair n p ∈ playZ f → relates R r p)
  have he : E ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 6) → Z) =>
        ∃ r ∈ v (some 2), Admits (v (some 1)) (v (some 4)) (v (some 5)) r (v none) ∧
          ∀ n ∈ v (some 0), ∀ p ∈ v (some 2), pair n p ∈ v (some 3) →
            relates (v (some 4)) r p) := by
      unfold Admits relates
      firstOrder
    exact code.sep m.1 a.order.conditions ![omegaZ,A,P,playZ f,R,S] (by
      intro i; fin_cases i
      · exact m.1.omega_mem
      · exact a.order.conditions
      · exact b.order.conditions
      · exact hf
      · exact b.order.order
      · exact a.order.order)
  have hit (s) (hs : s ∈ A) (sq : relates S s q) : ∃ x ∈ E, relates S x s := by
    obtain ⟨p,hp,ps,l⟩ := joint_lower m b cp a paste hs f hf dec
      (fun i => admits_mono a (all i) sq)
    obtain ⟨x,hx,_,adm,_⟩ := π.proj _ hp
    refine ⟨x,mem_sep.mpr ⟨hx,p,hp,adm,?_⟩,adm _ hs ps⟩
    intro n hn t _ k
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    exact (at_nat f i).mp k ▸ l i
  obtain ⟨x,hx,k⟩ := a.below gen he hq hit
  obtain ⟨p,hp,h,le⟩ := (mem_sep.mp k).2
  exact ⟨p,mem_sep.mpr ⟨hp,_,hx,h⟩,fun i => le _ (natZ_in_omega i)
    _ (f i).property (mem_range.mpr ⟨i,rfl⟩)⟩

end
end UniversalDet.Successor
