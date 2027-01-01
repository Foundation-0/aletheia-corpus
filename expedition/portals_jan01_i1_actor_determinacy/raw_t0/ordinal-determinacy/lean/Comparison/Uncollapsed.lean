import Comparison.Normal

/-! No Łoś principle is used. Quantify over all internal function
representatives, including the ones whose ranges are not well-orderable.
Equality and membership modulo V mean agreement on some member of V. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


structure Rep (D I K f : Z) : Prop where
  bound : K ∈ D
  graph : f ∈ D
  fn : IsFunc I K f

def Belongs (V f F : Z) :=
  ∃ S ∈ V, ∀ i ∈ S, ∀ x, pair i x ∈ f → ∀ y, pair i y ∈ F → x ∈ y

def CutClass (V f A : Z) :=
  ∃ S ∈ V, ∀ i ∈ S, ∀ x, pair i x ∈ f → x = A ∩ i

/-- The members of a single point of the uncollapsed ultrapower
are exactly the classes of the elements of U. For normal V use
the usual identification A ↦ [i ↦ A ∩ i]. -/
def Mitchell (D I U V : Z) :=
  ∃ L F, Rep D I L F ∧ ∀ K f, Rep D I K f →
    (Belongs V f F ↔ ∃ A ∈ U, CutClass V f A)

theorem cuts (m : ModelsZF D) (hi : I ∈ D) (ha : A ∈ powers D I) (v : IsMeasure D I V) :
    ∃ f, Rep D I (powers D I) f ∧ CutClass V f A := by
  have p : Definable (α := Fin 1) (fun _ v i x => x ∈ v 0 ∧ x ∈ i) := by
    intro β k i x; firstOrder
  obtain ⟨f,hf,fn,t⟩ := section_graph m hi hi (@p) (v := ![A])
    (by intro i; fin_cases i; exact (mem_powers.mp ha).1)
  refine ⟨_,⟨m.power _ hi,hf,fn⟩,_,v.unit,?_⟩
  intro i h x e
  rw [(fn.2 _ h).unique e (t _ h)]
  ext j
  rw [mem_sep,mem_inter]
  exact and_iff_right_of_imp (fun k => (mem_powers.mp ha).2 k.1)

theorem CutClass.test_iff (h : CutClass V f A) (m : ModelsZF D)
    (hi : I ∈ D) (v : IsMeasure D I V) (ha : A ∈ D) (r : Rep D I K f) (u : Rep D I L F) :
    Belongs V f F ↔ test I L F A ∈ V := by
  obtain ⟨S,s,p⟩ := h
  constructor
  · rintro ⟨T,t,q⟩
    apply v.upward _ (v.inter _ s _ t) _
      (mem_powers.mpr ⟨test_internal m hi u.bound u.graph ha,sep_subset⟩)
    intro i e
    obtain ⟨a,b⟩ := mem_inter.mp e
    have j := (v.parts s).2 a
    obtain ⟨x,w,_⟩ := r.fn.2 _ j
    obtain ⟨y,k,_⟩ := u.fn.2 _ j
    exact (TA.test_iff u.fn k).mpr (p i a x w ▸ q _ b _ w _ k)
  · intro e
    refine ⟨_,v.inter _ s _ e,?_⟩
    intro i a x w y k
    obtain ⟨b,c⟩ := mem_inter.mp a
    rw [p i b x w]
    exact (TA.test_iff u.fn k).mp c

theorem Mitchell.reduces (h : Mitchell D I U V) (m : ModelsZF D)
    (hi : I ∈ D) (u : IsMeasure D I U) (v : OrdNormal D I V) : Reduces D I U V := by
  obtain ⟨L,F,r,t⟩ := h
  refine ⟨_,r.bound,_,r.graph,?_⟩
  intro A ha
  obtain ⟨f,w,e⟩ := cuts m hi ha v.toIsMeasure
  rw [← e.test_iff m hi v.toIsMeasure (mem_powers.mp ha).1 w r,t _ _ w]
  refine ⟨fun a => ⟨_,a,e⟩,?_⟩
  rintro ⟨B,b,T,q,g⟩
  obtain ⟨S,s,p⟩ := e
  have eq : A = B := by
    apply v.separate (mem_powers.mp ha).2 (u.parts b).2 (v.inter _ s _ q)
    intro i z
    obtain ⟨a,c⟩ := mem_inter.mp z
    obtain ⟨x,hx,_⟩ := w.fn.2 _ ((v.toIsMeasure.parts s).2 a)
    exact (p _ a _ hx).symm.trans (g _ c _ hx)
  exact eq.symm ▸ b

theorem OrdNormal.collapse (v : OrdNormal D I V) (m : ModelsZF D) (hi : I ∈ D)
    (o : I.IsOrdinal) (r : Rep D I K f)
    (b : ∃ T ∈ V, ∀ i ∈ T, ∀ x, pair i x ∈ f → x ⊆ i) :
    ∃ A ∈ powers D I, CutClass V f A := by
  have p : Definable (α := Fin 2) (fun _ t i x => ∃ y ∈ t 0, pair i y ∈ t 1 ∧ x ∈ y) := by
    intro β g i x; firstOrder
  have t := internal_pairs m (m.product hi hi) (@p) (v := ![K,f])
    (by intro i; fin_cases i; exact r.bound; exact r.graph)
  obtain ⟨A,ha,S,s,a⟩ := v.predict m hi o t
  obtain ⟨T,hT,k⟩ := b
  refine ⟨_,ha,_,v.inter _ s _ hT,?_⟩
  intro i e x u
  obtain ⟨is',it⟩ := mem_inter.mp e
  obtain ⟨j,hx⟩ := pair_mem_prod.mp (r.fn.1 u)
  ext y
  rw [mem_inter]
  constructor
  · intro h
    have l := k _ it _ u h
    exact ⟨(a i is' y l).mp (pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨j,o.mem_trans l j⟩,_,hx,u,h⟩),l⟩
  · rintro ⟨l,g⟩
    obtain ⟨_,z,_,p,q⟩ := pair_filterPairs.mp ((a i is' y g).mpr l)
    exact (r.fn.2 _ j).unique p u ▸ q

end
end UniversalDet.TA
