import Comparison.Measure
import Comparison.Ranks

/-! The order on minimum functions is computed in D. An internal
descending sequence gives an internal list of comparison sets. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

variable {Q R G : Z}

def cone (D X a : Z) := (CountableIn D X).sep fun s => a ∈ s
def Fine (D X Q : Z) := ∀ a ∈ X, cone D X a ∈ Q
def Before (D I Q U V : Z) := comparisonSet D I U V ∈ Q

theorem IsMeasure.somewhere (u : IsMeasure D I U) (a : A ∈ U) (b : B ∈ U) :
    ∃ x ∈ I, x ∈ A ∧ x ∈ B := by
  obtain ⟨x,hx⟩ := u.nonempty (u.inter _ a _ b)
  exact ⟨x,(u.parts a).2 (mem_inter.mp hx).1,mem_inter.mp hx⟩

structure Scale (D I Q : Z) : Prop where
  zf : ModelsZF D
  dom : I ∈ D
  ord : I.IsOrdinal
  ultra : IsMeasure D (traces D I) Q
  fine : Fine D (powers D I) Q

def Decision (I T U V A : Z) := ∀ s ∈ T, s ∈ A ↔ earlier I U V s

theorem decision_iff (sub : A ⊆ traces D I) :
    Decision I (traces D I) U V A ↔ A = comparisonSet D I U V := by
  constructor
  · intro h
    ext x
    rw [comparisonSet,mem_sep]
    exact ⟨fun e => ⟨sub e,(h x (sub e)).mp e⟩,fun e => (h x e.1).mpr e.2⟩
  · rintro rfl s hs
    exact mem_sep.trans (and_iff_right hs)

def descent (D I Q : Z) :=
  let L := measures D I
  filterPairs (prod L L) fun V U => ∃ A ∈ Q, Decision I (traces D I) U V A

def steps (w L T I Q f : Z) :=
  filterPairs (prod w Q) fun i A =>
    ∃ j ∈ w, Search.Code.Succ i j ∧ ∃ V ∈ L, ∃ U ∈ L,
      pair i V ∈ f ∧ pair j U ∈ f ∧ Decision I T U V A

theorem steps_internal (m : ModelsZF D) (hl : L ∈ D) (ht : T ∈ D) (hi : I ∈ D)
    (hq : Q ∈ D) (hf : f ∈ D) : steps omegaZ L T I Q f ∈ D := by
  let j := fun i : Fin 5 => some (some (some i))
  have code : Expressible (fun _ (v : Option (Option (Option (Fin 5))) → Z) =>
      ∃ k ∈ v (j 0), Search.Code.Succ (v (some none)) k ∧ ∃ V ∈ v (j 1), ∃ U ∈ v (j 1),
        pair (v (some none)) V ∈ v (j 4) ∧ pair k U ∈ v (j 4) ∧
          Decision (v (j 3)) (v (j 2)) U V (v none)) := by
    unfold Search.Code.Succ Decision earlier Least Hits
    firstOrder
  obtain ⟨φ,p⟩ := code
  have w : InModel D ![omegaZ,L,T,I,f] := by
    intro i; fin_cases i; exact m.omega_mem; exact hl; exact ht; exact hi; exact hf
  have t := m.product m.omega_mem hq
  apply m.filter t _ _ w φ
  intro x hx y hy z hz
  exact p D m.trans _ _ (((w.cons (m.trans _ t hz)).cons hx).cons hy)

namespace Scale
variable (c : Scale D I Q)
include c

theorem apart (u : IsMeasure D I U) (v : IsMeasure D I V) (ne : U ≠ V) :
    ∃ S ∈ Q, ∀ s ∈ S, ∀ a, Least I U s a → ¬ Least I V s a := by
  have split (A : Z) (k : A ∈ U) (t : A ∉ V) :
      ∃ S ∈ Q, ∀ s ∈ S, ∀ a, Least I U s a → ¬ Least I V s a := by
    have l := (v.decides A (u.onAlgebra k)).resolve_left t
    refine ⟨_,c.ultra.inter _ (c.fine _ (u.onAlgebra k)) _ (c.fine _ (v.onAlgebra l)),?_⟩
    intro s hs a p q
    obtain ⟨r,z⟩ := mem_inter.mp hs
    exact (mem_sdiff.mp (q.2.1 _ (mem_sep.mp z).2 l)).2 (p.2.1 _ (mem_sep.mp r).2 k)
  by_contra no
  apply ne
  ext A
  refine ⟨fun k => Classical.byContradiction fun t => no (split A k t),?_⟩
  intro k
  exact (u.decides A (v.onAlgebra k)).resolve_right
    (fun t => no (split _ t (v.excludes k)))

theorem total (u : IsMeasure D I U) (v : IsMeasure D I V) (ne : U ≠ V) :
    Before D I Q U V ∨ Before D I Q V U := by
  have neg {A B : Z} (h : IsMeasure D I A) (k : IsMeasure D I B) (n : ¬ Before D I Q A B) :
      traces D I \ comparisonSet D I A B ∈ Q :=
    (c.ultra.decides _ (mem_powers.mpr
      ⟨comparison_internal c.zf c.dom h.internal k.internal,sep_subset⟩)).resolve_left n
  by_contra! bad
  obtain ⟨S,hs,diff⟩ := c.apart u v ne
  obtain ⟨s,t,x,y⟩ := c.ultra.somewhere hs
    (c.ultra.inter _ (neg u v bad.1) _ (neg v u bad.2))
  obtain ⟨a,p⟩ := least_exists c.zf c.ord u t
  obtain ⟨b,q⟩ := least_exists c.zf c.ord v t
  rcases (c.ord.mem p.1).mem_trichotomous (c.ord.mem q.1) with h|h|h
  · exact (mem_sdiff.mp (mem_inter.mp y).1).2
      (mem_sep.mpr ⟨t,(earlier_iff c.ord p q).mpr h⟩)
  · exact diff _ x _ p (h.symm ▸ q)
  · exact (mem_sdiff.mp (mem_inter.mp y).2).2
      (mem_sep.mpr ⟨t,(earlier_iff c.ord q p).mpr h⟩)

theorem descent_in : descent D I Q ∈ D := by
  let j := fun i : Fin 3 => some (some (some i))
  have code : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      ∃ A ∈ v (j 0), Decision (v (j 1)) (v (j 2)) (v none) (v (some none)) A) := by
    unfold Decision earlier Least Hits
    firstOrder
  obtain ⟨φ,p⟩ := code
  have w : InModel D ![Q,I,traces D I] := by
    intro i; fin_cases i; exact c.ultra.internal; exact c.dom; exact countable_in c.zf (c.zf.power _ c.dom)
  have hl := measures_internal c.zf c.dom
  have t := c.zf.product hl hl
  apply c.zf.filter t _ _ w φ
  intro x hx y hy z hz
  exact p D c.zf.trans _ _ (((w.cons (c.zf.trans _ t hz)).cons hx).cons hy)

theorem edge (u : U ∈ measures D I) (v : V ∈ measures D I) :
    pair V U ∈ descent D I Q ↔ Before D I Q U V := by
  constructor
  · intro h
    obtain ⟨_,A,k,e⟩ := pair_filterPairs.mp h
    unfold Before
    exact (decision_iff (c.ultra.parts k).2).mp e ▸ k
  · exact fun h => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨v,u⟩,_,h,
      (decision_iff (c.ultra.parts h).2).mpr rfl⟩

end Scale

end
end UniversalDet.TA
