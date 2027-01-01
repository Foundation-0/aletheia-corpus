import UniversalDet.IterationDC
import UniversalDet.ForcingRegular

/-! Simultaneously meeting an internal ordinal list of dense sets.
Use a full-history choice at every stage, and the closure assumption
only on internal descending lists. -/
namespace UniversalDet.Iteration
open ZFSet Search.Code Forcing
noncomputable section
variable {M P R D p G I J F : Z} {τ : Ord}

def Descends (I P R F : Z) : Prop :=
  ∀ i ∈ I, ∀ j ∈ i, ∀ x ∈ P, ∀ y ∈ P, pair i x ∈ F → pair j y ∈ F → relates R x y

def BelowList (I P R F t : Z) : Prop :=
  ∀ i ∈ I, ∀ x ∈ P, pair i x ∈ F → relates R t x

def OrdinalClosed (M P R : Z) (τ : Ord) : Prop :=
  ∀ α ≤ τ, ∀ f ∈ M, IsFunc α.toZFSet P f → Descends α.toZFSet P R f →
    ∃ t ∈ P, BelowList α.toZFSet P R f t

def DenseAt (I P R D : Z) : Prop :=
  ∀ i ∈ I, ∀ p ∈ P, ∃ q ∈ P, relates R q p ∧ pair i q ∈ D

def MeetsAt (I P R D p : Z) : Prop :=
  ∀ i ∈ I, ∃ q ∈ P, relates R p q ∧ pair i q ∈ D

def Ready (P R D p f i t : Z) : Prop :=
  relates R t p ∧ pair i t ∈ D ∧ BelowList i P R f t

def chooseBelow (M I P R D p : Z) :=
  filterPairs (prod (histories M I P) P) fun f t =>
    ∃ i ∈ I, IsFunc i P f ∧
      ((¬ ∃ s ∈ P, Ready P R D p f i s) ∨ Ready P R D p f i t)

theorem chooseBelow_mem (b : Base M P R) (hi : I ∈ M) (hd : D ∈ M) (hp : p ∈ P) :
    chooseBelow M I P R D p ∈ M := by
  let v := ![I,P,R,D,p]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact hi
    · exact b.order.conditions
    · exact b.order.order
    · exact hd
    · exact b.point hp
  let k := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun _ (u : Option (Option (Option (Fin 5))) → Z) =>
      ∃ i ∈ u (k 0), IsFunc i (u (k 1)) (u (some none)) ∧
        ((¬ ∃ s ∈ u (k 1), Ready (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) (u (some none)) i s)
        ∨ Ready (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) (u (some none)) i (u none))) := by
    unfold Ready BelowList relates
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := b.model.product (histories_mem b.model hi b.order.conditions) b.order.conditions
  apply b.model.filter bound _ v hv φ
  intro f hf y hy z hz
  apply hφ M b.model.trans _ (bindVar y (bindVar f (bindVar z v)))
  rintro (_|_|_|j)
  · exact hy
  · exact hf
  · exact b.model.trans _ bound hz
  · exact hv j

theorem chooseBelow_total (hp : p ∈ P) (tr : I.IsTransitive) :
    ∀ i ∈ I, ∀ f ∈ M, IsFunc i P f → ∃ y ∈ P, pair f y ∈ chooseBelow M I P R D p := by
  intro i hi f hf fct
  have hist := in_histories (tr _ hi) hf fct
  by_cases good : ∃ s ∈ P, Ready P R D p f i s
  · obtain ⟨s,hs,h⟩ := good
    exact ⟨s,hs,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hist,hs⟩,i,hi,fct,.inr h⟩⟩
  · exact ⟨p,hp,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hist,hp⟩,i,hi,fct,.inl good⟩⟩

theorem bound_and_seed (b : Base M P R) (hp : p ∈ P)
    (f : IsFunc I P F) (below : ∀ i ∈ I, ∀ y, pair i y ∈ F → relates R y p)
    (bound : ∃ t ∈ P, BelowList I P R F t) : ∃ t ∈ P, relates R t p ∧ BelowList I P R F t := by
  by_cases h : I.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨x,hx,_⟩ := f.2 i hi
    obtain ⟨t,ht,low⟩ := bound
    exact ⟨t,ht,b.chain (low _ hi _ (pair_mem_prod.mp (f.1 hx)).2 hx) (below _ hi _ hx),low⟩
  · exact ⟨p,hp,b.reflexive hp,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem dense_ordinal (b : Base M P R) (hi : τ.toZFSet ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ)
    (hd : D ∈ M) (dense : DenseAt τ.toZFSet P R D) :
    Dense (fun p => p ∈ P) (relates R) (P.sep (MeetsAt τ.toZFSet P R D)) := by
  refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
  · intro p hp
    have tr := (isOrdinal_toZFSet τ).isTransitive
    obtain ⟨F,hf,f,step⟩ := dc _ b.order.conditions _ (chooseBelow_mem b hi hd hp)
      (chooseBelow_total hp tr)
    have all : ∀ i ∈ τ.toZFSet, ∀ y, pair i y ∈ F → Ready P R D p F i y := by
      intro i
      induction i using ZFSet.inductionOn with
      | _ i ih =>
        intro hI y hy
        have low : ∀ j ∈ i, ∀ x, pair j x ∈ takeBelow i F → Ready P R D p F j x :=
          fun j hj x hx => ih j hj (tr _ hI hj) x (take_pair.mp hx).1
        have desc : Descends i P R (takeBelow i F) := by
          intro j hj k hk x _ u hu hx hu'
          exact (low j hj x hx).2.2 k hk u hu (take_pair.mp hu').1
        have hcut := take_mem b.model (b.model.trans _ hi hI) hf
        have cut := take_function f (tr _ hI)
        obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hI
        obtain ⟨s,hs,hsp,lower⟩ := bound_and_seed b hp cut
          (fun j hj x hx => (low j hj x hx).1) (closed α hα.le _ hcut cut desc)
        obtain ⟨t,ht,hts,hit⟩ := dense _ hI s hs
        have good : ∃ t ∈ P, Ready P R D p (takeBelow α.toZFSet F) α.toZFSet t :=
          ⟨_,ht,b.chain hts hsp,hit,fun j hj x hx h => b.chain hts (lower j hj x hx h)⟩
        obtain ⟨_,k,_,g,h⟩ := pair_filterPairs.mp (step _ hI _ hy)
        rw [equal_length g cut] at h
        obtain ⟨h₁,h₂,h₃⟩ := h.resolve_left (fun no => no good)
        exact ⟨h₁,h₂,fun j hj x hx h => h₃ _ hj _ hx (take_pair.mpr ⟨h,hj⟩)⟩
    have desc : Descends τ.toZFSet P R F :=
      fun i hI j hj x _ y hy hx he => (all i hI _ hx).2.2 j hj y hy he
    obtain ⟨r,hr,hrp,bound⟩ := bound_and_seed b hp f
      (fun i hI y hy => (all i hI y hy).1) (closed _ le_rfl _ hf f desc)
    refine ⟨r,mem_sep.mpr ⟨hr,?_⟩,hrp⟩
    intro i hI
    obtain ⟨x,hx,_⟩ := f.2 _ hI
    have hxP := (pair_mem_prod.mp (f.1 hx)).2
    exact ⟨_,hxP,bound _ hI _ hxP hx,(all _ hI _ hx).2.1⟩
  · intro p h q hq l
    refine mem_sep.mpr ⟨hq,?_⟩
    intro i hI
    obtain ⟨r,hr,k,hr'⟩ := (mem_sep.mp h).2 i hI
    exact ⟨r,hr,b.chain l k,hr'⟩

theorem meet_ordinal (b : Base M P R) (hi : τ.toZFSet ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (gen : Generic M P R G)
    (hd : D ∈ M) (dense : DenseAt τ.toZFSet P R D) :
    ∃ r ∈ G, MeetsAt τ.toZFSet P R D r := by
  let v := ![τ.toZFSet,P,R,D]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact hi
    · exact b.order.conditions
    · exact b.order.order
    · exact hd
  have e : Expressible (fun _ (u : Option (Fin 4) → Z) =>
      MeetsAt (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3)) (u none)) := by
    unfold MeetsAt relates
    firstOrder
  have h : P.sep (MeetsAt τ.toZFSet P R D) ∈ M :=
    e.sep b.model b.order.conditions v hv
  obtain ⟨r,hr,k⟩ := gen.meet _ h (dense_ordinal b hi dc closed hd dense)
  exact ⟨r,hr,(mem_sep.mp k).2⟩

end
end UniversalDet.Iteration
