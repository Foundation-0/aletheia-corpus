import Continuum.SplitWitness
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G

theorem old_of_no_fork (o : Base M P R) (g : Generic M P R G)
    (h : K ∈ M) (l : T ∈ M) (d : Down K R T) (i' : p ∈ G)
    (n : ¬ ∃ x ∈ K, Fork P R T p x) : readBits K G T ∈ M := by
  let A := K.sep fun x => ∃ q ∈ P, pair q p ∈ R ∧ pair x q ∈ T
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ q ∈ v (some 0), pair q (v (some 1)) ∈ v (some 2) ∧ pair (v none) q ∈ v (some 3)) := by
    firstOrder
  have k' := o.order.conditions
  have a' : A ∈ M := e.sep o.model h ![P,p,R,T] (by
    intro i; fin_cases i; exact k'; exact o.point (g.cond _ i'); exact o.order.order; exact l)
  have eq : readBits K G T = A := by
    ext x
    constructor
    · intro v
      obtain ⟨u,q,w,t'⟩ := mem_sep.mp v
      obtain ⟨r,s',y',z'⟩ := g.directed _ i' _ w
      exact mem_sep.mpr ⟨u,r,g.cond _ s',y',d u z' t'⟩
    intro v
    obtain ⟨u,q,w,t',f'⟩ := mem_sep.mp v
    let D := P.sep fun r => pair x r ∈ T
    have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
    have b' : D ∈ M := c.sep o.model k' ![x,T] (by
      intro i; fin_cases i; exact o.model.trans _ h u; exact l)
    have dense (r) (a : r ∈ P) (b : relates R r p) : ∃ s ∈ D, relates R s r := by
      have z' : ¬ NoBit P R T x r := fun no => n ⟨x,u,q,w,r,a,t',b,f',no⟩
      obtain ⟨s,i,j,k⟩ := Classical.byContradiction z'
      exact ⟨s,mem_sep.mpr ⟨i,k⟩,j⟩
    obtain ⟨s,i,j⟩ := o.below g b' i' dense
    exact mem_sep.mpr ⟨u,s,i,(mem_sep.mp j).2⟩
  exact eq.symm ▸ a'

theorem trace (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (h : K ∈ M) (v : x ∈ V₁) (s' : x ⊆ K) (n : x ∉ M) :
    ∃ A ∈ M, A ⊆ K ∧ (∃ F ∈ M, Approx.Surjects P A F) ∧ x ∩ A ∉ M := by
  have ne : K.Nonempty := by
    by_contra z'
    have eq : x = ∅ := ZFSet.ext fun _ =>
      ⟨fun i => (z' ⟨_,s' i⟩).elim,fun i => (notMem_empty _ i).elim⟩
    exact n (eq.symm ▸ m.1.empty)
  obtain ⟨T,a',d,rfl⟩ := (nice_iff o g h s').mp v
  have l := (mem_inter.mp a').2
  obtain ⟨F,i',f',w⟩ := choose m o h ne l
  let A := K.sep fun y => ∃ p ∈ P, pair p y ∈ F
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), pair p (v none) ∈ v (some 1)) := by firstOrder
  have k' : A ∈ M := e.sep m.1 h ![P,F] (by intro i; fin_cases i; exact o.order.conditions; exact i')
  have a (p x) (j' : pair p x ∈ F) : x ∈ A := by
    obtain ⟨b,c⟩ := pair_mem_prod.mp (f'.1 j')
    exact mem_sep.mpr ⟨c,p,b,j'⟩
  refine ⟨A,k',sep_subset,⟨F,i',⟨?_,f'.2⟩,fun _ i => (mem_sep.mp i).2⟩,?_⟩
  · intro z j'
    obtain ⟨p,b,x,_,rfl⟩ := mem_prod.mp (f'.1 j')
    exact pair_mem_prod.mpr ⟨b,a _ _ j'⟩
  intro c
  have eq : readBits K G T ∩ A = readBits A G T := by
    ext y
    rw [mem_inter]
    exact ⟨fun i => mem_sep.mpr ⟨i.2,(mem_sep.mp i.1).2⟩,fun i =>
      ⟨mem_sep.mpr ⟨(mem_sep.mp (mem_sep.mp i).1).1,(mem_sep.mp i).2⟩,(mem_sep.mp i).1⟩⟩
  rw [eq] at c
  have sub : A ⊆ K := sep_subset
  obtain ⟨p,u,t'⟩ := fixed o g k' l (fun {_ _ _} j => d (sub j)) c
  obtain ⟨y,r',_⟩ := f'.2 _ (g.cond _ u)
  exact n (old_of_no_fork o g h l d u (fun j => t' ⟨_,a _ _ r',w _ (g.cond _ u) _ r' j⟩))
end
end CanonicalContinuum.Gap
