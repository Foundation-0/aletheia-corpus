import UniversalDet.IterationTagged
import UniversalDet.SeedRun

/-! Internal full-history decisions. The next queried open set can
depend on the entire previous history. The relation S may also be
arbitrary, so the negative alternative rules out *all* stronger positive
answers, not merely a designated one. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section
variable {M P R S G I p : Z} {τ : Ord}

def Settled (P R S f y : Z) :=
  pair f y ∈ S ∨ ¬ ∃ z ∈ P, relates R z y ∧ pair f z ∈ S

def Prepared (P R S p f i y : Z) :=
  relates R y p ∧ BelowList i P R f y ∧ Settled P R S f y

def choosePrepared (M I P R S p : Z) :=
  filterPairs (prod (histories M I P) P) fun f y =>
    ∃ i ∈ I, IsFunc i P f ∧
      ((¬ ∃ t ∈ P, Prepared P R S p f i t) ∨ Prepared P R S p f i y)

theorem prepare_mem (b : Base M P R) (hi : I ∈ M) (hs : S ∈ M) (hp : p ∈ P) :
    choosePrepared M I P R S p ∈ M := by
  let v := ![I,P,R,S,p]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact hi
    · exact b.order.conditions
    · exact b.order.order
    · exact hs
    · exact b.point hp
  let k := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun _ (u : Option (Option (Option (Fin 5))) → Z) =>
      ∃ i ∈ u (k 0), IsFunc i (u (k 1)) (u (some none)) ∧
        ((¬ ∃ t ∈ u (k 1), Prepared (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) (u (some none)) i t)
        ∨ Prepared (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) (u (some none)) i (u none))) := by
    unfold Prepared BelowList Settled relates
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

theorem prepare_total (hp : p ∈ P) (tr : I.IsTransitive) :
    ∀ i ∈ I, ∀ f ∈ M, IsFunc i P f → ∃ y ∈ P, pair f y ∈ choosePrepared M I P R S p := by
  intro i hi f hf h
  have hist := in_histories (tr _ hi) hf h
  by_cases good : ∃ t ∈ P, Prepared P R S p f i t
  · obtain ⟨t,ht,k⟩ := good
    exact ⟨t,ht,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨hist,ht⟩,i,hi,h,.inr k⟩⟩
  · exact ⟨p,hp,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨hist,hp⟩,i,hi,h,.inl good⟩⟩

def Witnessed (M I P R S t : Z) :=
  ∃ F ∈ M, IsFunc I P F ∧ ∀ i ∈ I, ∀ y ∈ P, pair i y ∈ F →
    relates R t y ∧ ∃ f ∈ M, IsFunc i P f ∧ (∀ z ∈ f, z ∈ F) ∧ Settled P R S f y

theorem witness_mem (b : Base M P R) (hi : I ∈ M) (hs : S ∈ M) :
    P.sep (Witnessed M I P R S) ∈ M := by
  have e : Expressible (fun W (u : Option (Fin 4) → Z) =>
      Witnessed W (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3)) (u none)) := by
    unfold Witnessed Settled relates
    firstOrder
  exact e.sep b.model b.order.conditions ![I,P,R,S] (by
    intro j; fin_cases j; exact hi; exact b.order.conditions; exact b.order.order; exact hs)

theorem witness_below (b : Base M P R) (hi : τ.toZFSet ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (hs : S ∈ M) (hp : p ∈ P) :
    ∃ t ∈ P, Witnessed M τ.toZFSet P R S t ∧ relates R t p := by
  have tr := (isOrdinal_toZFSet τ).isTransitive
  obtain ⟨F,hf,f,step⟩ := dc _ b.order.conditions _ (prepare_mem b hi hs hp) (prepare_total hp tr)
  have all : ∀ i ∈ τ.toZFSet, ∀ y, pair i y ∈ F → Prepared P R S p (takeBelow i F) i y := by
    intro i
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro hI y hy
      have low : ∀ j ∈ i, ∀ x, pair j x ∈ takeBelow i F → Prepared P R S p (takeBelow j F) j x :=
        fun j hj x hx => ih j hj (tr _ hI hj) x (take_pair.mp hx).1
      have desc : Descends i P R (takeBelow i F) := by
        intro j hj k hk x _ u hu hx hu'
        exact (low j hj x hx).2.1 k hk u hu (take_pair.mpr ⟨(take_pair.mp hu').1,hk⟩)
      have hcut := take_mem b.model (b.model.trans _ hi hI) hf
      have cut := take_function f (tr _ hI)
      obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hI
      obtain ⟨s,hs,hsp,lower⟩ := bound_and_seed b hp cut
        (fun j hj x hx => (low j hj x hx).1) (closed α hα.le _ hcut cut desc)
      have good : ∃ t ∈ P, Prepared P R S p (takeBelow α.toZFSet F) α.toZFSet t := by
        by_cases h : ∃ z ∈ P, relates R z s ∧ pair (takeBelow α.toZFSet F) z ∈ S
        · obtain ⟨z,hz,l,k⟩ := h
          exact ⟨z,hz,b.chain l hsp,fun j hj x hx r => b.chain l (lower j hj x hx r),.inl k⟩
        · exact ⟨s,hs,hsp,lower,.inr h⟩
      obtain ⟨_,k,_,g,h⟩ := pair_filterPairs.mp (step _ hI _ hy)
      rw [equal_length g cut] at h
      exact h.resolve_left (fun no => no good)
  have desc : Descends τ.toZFSet P R F :=
    fun i hI j hj x _ y hy hx he => (all i hI _ hx).2.1 j hj y hy (take_pair.mpr ⟨he,hj⟩)
  obtain ⟨r,hr,hrp,bound⟩ := bound_and_seed b hp f
    (fun i hI y hy => (all i hI y hy).1) (closed _ le_rfl _ hf f desc)
  refine ⟨r,hr,⟨F,hf,f,?_⟩,hrp⟩
  intro i hI y hy l
  exact ⟨bound _ hI _ hy l,_,take_mem b.model (b.model.trans _ hi hI) hf,
    take_function f (tr _ hI),fun _ h => by unfold takeBelow filterPairs at h; exact (mem_sep.mp h).1,(all _ hI _ l).2.2⟩

theorem plan_dc (b : Base M P R) (hi : τ.toZFSet ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (gen : Generic M P R G)
    (hs : S ∈ M) : ∃ F ∈ M, IsFunc τ.toZFSet P F ∧
    ∀ i ∈ τ.toZFSet, ∀ y, pair i y ∈ F → y ∈ G ∧ Settled P R S (takeBelow i F) y := by
  obtain ⟨r,hr,k⟩ := b.meet gen (witness_mem b hi hs) (by
    intro p hp
    obtain ⟨t,ht,h,l⟩ := witness_below b hi dc closed hs (gen.cond _ hp)
    exact ⟨t,mem_sep.mpr ⟨ht,h⟩,l⟩)
  obtain ⟨F,hf,f,step⟩ := (mem_sep.mp k).2
  refine ⟨F,hf,f,?_⟩
  intro i hI y hy
  have hP := (pair_mem_prod.mp (f.1 hy)).2
  obtain ⟨l,u,_,g,sub,h⟩ := step _ hI _ hP hy
  rw [Seed.restrict_eq g f (fun _ z => sub _ z) ((isOrdinal_toZFSet τ).isTransitive _ hI)] at h
  exact ⟨gen.upward r hr y hP l,h⟩

end
end UniversalDet.Iteration
