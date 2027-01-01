import MLTail

/-! Transfinite recursion in D for the positive tables. At a cut k the
    old history is used only to transport rows strictly before k. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages
variable {D H A B p q Y : Z} {a i k j : Ord} {α : Type} {L : Z → Z}

def Yes (D H A a B k p q : Z) :=
  (∃ u ∈ D, ∃ v ∈ D, IsSlice D a p u ∧ IsSlice D a q v ∧ pair u v ∈ A) ∧
    ∀ i ∈ k, i ∉ a → ∀ w ∈ D, pair i w ∈ q ↔ TestRow D H B i p w

theorem yes_code (h a b k p q r : α) :
    Expressible (fun M v => Yes M (v h) (v a) (v b) (v k) (v p) (v q) (v r)) := by
  unfold Yes
  apply Expressible.conj
  · unfold IsSlice; firstOrder
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply testRow_code

def recipe : Recurrence.Rule := fun M z k B Y =>
  ∃ H ∈ M, ∃ X ∈ M, z = pair H X ∧ ∃ A ∈ M, ∃ a ∈ M, X = pair A a ∧
    Over M H k fun P _ _ _ _ => ∀ t ∈ M, t ∈ Y ↔
      ∃ p ∈ P, ∃ q ∈ P, t = pair p q ∧ Yes M H A a B k p q

theorem recipe_code : Recurrence.Code recipe := by
  intro α z k b y
  unfold recipe
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  openStage
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply yes_code

def plan (D H A : Z) (a : Ord) := Recurrence.process recipe D (pair H (pair A a.toZFSet))

def step (D H A B : Z) (a k : Ord) :=
  filterPairs (prod (P D k) (P D k)) (Yes D H A a.toZFSet B k.toZFSet)

def AtLevel (D A : Z) (a : Ord) (L : Z → Z) (k : Ord) :=
  ∀ p q, pair p q ∈ L k.toZFSet ↔
    p ∈ P D k ∧ q ∈ P D k ∧ pair (part a p) (part a q) ∈ A ∧ Matches D a k L p q

variable (u : Run D) (hj : j.toZFSet ∈ D)
    (tab : Table D (S D) j H) (ha : a.toZFSet ∈ D) (hA : A ∈ D)
include u hj tab ha hA

theorem step_formula (lt : k < j) (hy : Y ∈ D) :
    recipe D (pair H (pair A a.toZFSet)) k.toZFSet B Y ↔ Y = step D H A B a k := by
  have m := u.basis.model
  have c := u.prior hj
  have h := (c.ctx _ lt).base.order.conditions
  constructor
  · rintro ⟨T,_,X,_,r,U,_,b,_,s,z⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp s
    have y := (over_iff c.toBackground tab lt _).mp z
    ext t
    constructor
    · intro w
      obtain ⟨p,hp,q,hq,rfl,i⟩ := (y t (m.trans _ hy w)).mp w
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hp,hq⟩,i⟩
    intro w
    unfold step filterPairs at w
    obtain ⟨k,p,q,rfl,i⟩ := mem_sep.mp w
    obtain ⟨hp,hq⟩ := pair_mem_prod.mp k
    exact (y _ (m.trans _ (m.product h h) k)).mpr ⟨p,hp,q,hq,rfl,i⟩
  rintro rfl
  refine ⟨H,tab.mem,_,m.ordered hA ha,rfl,A,hA,_,ha,rfl,
    (over_iff c.toBackground tab lt _).mpr ?_⟩
  intro t _
  constructor
  · intro w
    unfold step filterPairs at w
    obtain ⟨k,p,q,rfl,i⟩ := mem_sep.mp w
    obtain ⟨hp,hq⟩ := pair_mem_prod.mp k
    exact ⟨p,hp,q,hq,rfl,i⟩
  rintro ⟨p,hp,q,hq,rfl,i⟩
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hp,hq⟩,i⟩

theorem calculate (lt : k < j) :
    let L := plan D H A a
    graphOn k.toZFSet L ∈ D ∧ L k.toZFSet ∈ D ∧
      L k.toZFSet = step D H A (graphOn k.toZFSet L) a k := by
  let L := plan D H A a
  have m := u.basis.model
  have z := m.ordered tab.mem (m.ordered hA ha)
  have c := u.prior hj
  have hk := c.ordinal lt.le
  have h := (c.ctx _ lt).base.order.conditions
  have b : graphOn k.toZFSet L ∈ D := (Recurrence.graph recipe_code m z
    (isOrdinal_toZFSet k) hk).1
  have code : Definable (α := Fin 5) (fun M v => Yes M (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    intro β f x y
    apply yes_code
  have r : step D H A (graphOn k.toZFSet L) a k ∈ D :=
    internal_pairs m (m.product h h) (@code) (v := ![H,A,a.toZFSet,graphOn k.toZFSet L,k.toZFSet])
      (by intro i; fin_cases i; exact tab.mem; exact hA; exact ha; exact b; exact hk)
  have e : L k.toZFSet = step D H A (graphOn k.toZFSet L) a k :=
    Recurrence.process_eq recipe_code m z (isOrdinal_toZFSet k) hk r
      ⟨(step_formula u hj tab ha hA lt r).mpr rfl,fun _ y =>
        (step_formula u hj tab ha hA lt y).mp⟩
  exact ⟨b,show L k.toZFSet ∈ D from e.symm ▸ r,e⟩

theorem at_step (lt : k < j) (e : Earlier D a k (plan D H A a)) :
    AtLevel D A a (plan D H A a) k := by
  have c := u.prior hj
  have hk := c.ordinal lt.le
  have m := u.basis.model
  have t := tab.below lt.le
  intro p q
  rw [(calculate u hj tab ha hA lt).2.2,step,pair_filterPairs,pair_mem_prod]
  constructor
  · rintro ⟨⟨hp,hq⟩,⟨r,_,s,_,x,y,v⟩,d⟩
    have b := (c.ctx _ lt).base
    rw [(slice_iff m (b.point hp)).mp x,(slice_iff m (b.point hq)).mp y] at v
    refine ⟨hp,hq,v,(agrees_iff u hk e hp hq).mp ?_⟩
    intro i ai ik
    have w := d _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ik)
      (mt Ordinal.toZFSet_mem_toZFSet_iff.mp ai.not_gt)
    ext z
    rw [rowAt,in_line]
    exact ⟨fun l => (testRow_iff u hk t e hp ai ik).mp
      ((w z (snd_in m.trans (m.trans _ (b.point hq) l))).mp l),
      fun l => (w z (m.trans _ (rowFacts u hk e hp ai ik).1 l)).mpr
        ((testRow_iff u hk t e hp ai ik).mpr l)⟩
  rintro ⟨hp,hq,v,z⟩
  have b := (c.ctx _ lt).base
  refine ⟨⟨hp,hq⟩,⟨_,take_mem m ha (b.point hp),_,take_mem m ha (b.point hq),
    (slice_iff m (b.point hp)).mpr rfl,(slice_iff m (b.point hq)).mpr rfl,v⟩,?_⟩
  intro i ik ai w _
  obtain ⟨l,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ik
  have le := le_of_not_gt (mt Ordinal.toZFSet_mem_toZFSet_iff.mpr ai)
  rw [← in_line,testRow_iff u hk t e hp le h]
  exact (agrees_iff u hk e hp hq).mpr z l le h ▸ Iff.rfl

#print axioms calculate
#print axioms at_step
end
end UniversalDet.MitchellChoice.Relabel
