import Comparison.Minimum

/-! A witness in a hull forces strict inequality there.
The list intersected in the value measure is a graph in D. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

def restrictList (U f b : Z) :=
  (prod omegaZ U).sep fun p => ∃ i ∈ omegaZ, ∃ B ∈ U,
    p = pair i B ∧ ∃ q ∈ f, ∃ v ∈ q, ∃ A ∈ v, q = pair i A ∧ Slice A b B

theorem restrict_in (m : ModelsZF D) (hu : U ∈ D) (hf : f ∈ D) (hb : b ∈ D) :
    restrictList U f b ∈ D := by
  have p : Expressible (fun _ (w : Option (Fin 4) → Z) =>
      ∃ i ∈ w (some 0), ∃ B ∈ w (some 1), w none = pair i B ∧
      ∃ q ∈ w (some 2), ∃ v ∈ q, ∃ A ∈ v, q = pair i A ∧ Slice A (w (some 3)) B) := by
    unfold Slice
    firstOrder
  exact p.sep m (m.product m.omega_mem hu) ![omegaZ,U,f,b]
    (by intro j; fin_cases j; exact m.omega_mem; exact hu; exact hf; exact hb)

theorem restrict_iff :
    pair i B ∈ restrictList U f b ↔
      (i ∈ omegaZ ∧ B ∈ U) ∧ ∃ A, pair i A ∈ f ∧ B = A ∩ b := by
  constructor
  · intro h
    obtain ⟨k,j,_,C,_,e,q,t,_,_,A,_,rfl,r⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨pair_mem_prod.mp k,A,t,slice_iff.mp r⟩
  · rintro ⟨⟨hi,hb⟩,A,k,e⟩
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hb⟩,i,hi,B,hb,rfl,_,k,{i,A},
      by simp [pair],A,mem_pair.mpr (.inr rfl),rfl,slice_iff.mpr e⟩

theorem restrict_unique (u : UniqueValues f) : UniqueValues (restrictList U f b) := by
  intro i x y h k
  obtain ⟨A,p,rfl⟩ := (restrict_iff.mp h).2
  obtain ⟨B,q,rfl⟩ := (restrict_iff.mp k).2
  rw [u p q]

theorem lower_bound (m : ModelsZF D) (tU : IsMeasure D I T)
    (hs : s ∈ CountableIn D X) (hb : b ∈ T)
    (agree : ∀ A ∈ s, A ∈ U → A ∩ b ∈ T) :
    ∃ a ∈ b, Hits U s a := by
  obtain ⟨f,hf,un,c⟩ := lists_of_count hs m
  have old := restrict_in m tU.internal hf (tU.parts hb).1
  obtain ⟨S,hS,k⟩ := tU.meet_partial m old (restrict_unique un)
  obtain ⟨x,hx⟩ := tU.nonempty (tU.inter _ hS _ hb)
  refine ⟨x,(mem_inter.mp hx).2,?_⟩
  intro A ha hA
  obtain ⟨i,hi,p⟩ := c _ ha
  have e := agree _ ha hA
  have h := k _ e ⟨i,hi,restrict_iff.mpr ⟨⟨hi,e⟩,_,p,rfl⟩⟩ (mem_inter.mp hx).1
  exact (mem_inter.mp h).1

def Represents (D I U V F : Z) :=
  F ∈ D ∧ IsFunc I (measures D I) F ∧
    ∀ A ∈ powers D I, A ∈ U ↔ test I (measures D I) F A ∈ V

theorem Context.reverse_point (c : Context D I Y M) (hm : M ∈ CountableIn D Y)
    (u : IsMeasure D I U) (hF : F ∈ M) (r : Represents D I U V F)
    (p : Least I U (trace D I M) a) (q : Realizes I M V b) : a ∈ b := by
  obtain ⟨T,ht,e⟩ := (isFunc_iff.mp r.2.1).2.2 _ q.1
  have agree (A : Z) (ha : A ∈ M) (k : A ∈ U) : A ∩ b ∈ T := by
    have h := c.large.test_mem c.zf c.sub c.domain c.family hF ha c.algebra
    exact (test_iff r.2.1 e).mp ((q.2 _ h sep_subset).mpr ((r.2.2 _ (u.onAlgebra k)).mp k))
  have hb := agree I c.domain u.unit
  have eq : I ∩ b = b := by
    ext x
    rw [mem_inter]
    exact ⟨And.right,fun k => ⟨c.ord.mem_trans k q.1,k⟩⟩
  rw [eq] at hb
  obtain ⟨z,hz,k⟩ := lower_bound c.zf (measures_iff.mp ht) (c.count hm) hb
    (fun A h => agree A (mem_inter.mp h).1)
  exact (c.ord.mem p.1).mem_of_subset_of_mem (c.ord.mem q.1)
    (p.le c.ord (c.ord.mem_trans hz q.1) k) hz

theorem Context.reverse (c : Context D I Y M) (hm : M ∈ CountableIn D Y)
    (u : IsMeasure D I U) (v : IsMeasure D I V) (hF : F ∈ M)
    (r : Represents D I U V F) : trace D I M ∈ comparisonSet D I U V := by
  obtain ⟨a,p⟩ := least_exists c.zf c.ord u (c.count hm)
  obtain ⟨b,q⟩ := least_exists c.zf c.ord v (c.count hm)
  exact mem_sep.mpr ⟨c.count hm,(earlier_iff c.ord p q).mpr
    (c.reverse_point hm u hF r p (c.realizes_min v q))⟩

end
end UniversalDet.TA
