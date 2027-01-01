import MLDense

/-! Complete induction on all stages. In the initial case, equality of
    the whole table uses the product bound as well as the pair test. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages
variable {D H A G W : Z} {a k j : Ord} {L : Z → Z}

theorem initial (u : Run D) (ha : a.toZFSet ∈ D) (f : Flip D (P D a) (R D a) A)
    (at_a : AtLevel D A a L a) (bd : L a.toZFSet ⊆ prod (P D a) (P D a)) :
    L a.toZFSet = A := by
  have fix (p : Z) (hp : p ∈ P D a) : part a p = p :=
    (((u.built ha).law.carrier _).mp hp).tidy.fixed
  ext x
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (bd h)
    have z := ((at_a p q).mp h).2.2.1
    rwa [fix p hp,fix q hq] at z
  intro h
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (f.bound h)
  exact (at_a p q).mpr ⟨hp,hq,by rwa [fix p hp,fix q hq],fun _ l r => (l.not_gt r).elim⟩

theorem linked_all (u : Run D) (hj : j.toZFSet ∈ D) (tab : Table D (S D) j H)
    (ha : a.toZFSet ∈ D) (f : Flip D (P D a) (R D a) A) (r : OpenRight (R D a) A) :
    let L := plan D H A a
    ∀ k, a ≤ k → k < j →
      AtLevel D A a L k ∧ Flip D (P D k) (R D k) (L k.toZFSet) ∧
        (a < k → Link D A a k L) := by
  let L := plan D H A a
  intro l k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro le lt
    have e : Earlier D a k L :=
      fun i ai ik => (ih i ik ai (ik.trans lt)).2.1
    obtain ⟨b,n,eq⟩ := calculate u hj tab ha f.inside lt
    have bound : L k.toZFSet ⊆ prod (P D k) (P D k) := by
      unfold L
      rw [eq]
      unfold step filterPairs
      exact sep_subset
    have h := at_step u hj tab ha f.inside lt e
    refine ⟨h,?_⟩
    rcases le.eq_or_lt with eq'|ak
    · subst k
      refine ⟨?_,fun w => (lt_irrefl _ w).elim⟩
      change Flip D (P D a) (R D a) (L a.toZFSet)
      unfold L
      rwa [initial u ha f h bound]
    have hk := (u.prior hj).ordinal lt.le
    have c : Link D A a k L := by
      refine ⟨u,hk,ak,n,f,r,e,?_,?_⟩
      · intro i ai ik
        rcases ik.eq_or_lt with y|y
        · subst i
          exact h
        exact (ih i y ai (y.trans lt)).1
      intro p hp
      obtain ⟨q,hq,z⟩ := tail_exists u hk (tab.below lt.le) e ak.le b hp
      exact ⟨q,hq,(agrees_iff u hk e hp hq).mp z⟩
    exact ⟨c.flip bound,fun _ => c⟩

theorem lift_generic (u : Run D) (hk : k.toZFSet ∈ D) (ak : a < k)
    (h : Here D k G) (y : Here D a H) (eq : extension D H = extension D (G ∩ P D a)) :
    ∃ J, Here D k J ∧ J ∩ P D a = H ∧ extension D J = extension D G := by
  have c := (u.older hk _ ak).success
  have old := (u.legal.nested ak hk).proj.restrict_generic (u.built hk).success.ctx.base h
  obtain ⟨A,f,d,r⟩ := swap c.ctx.base c.top old y eq.symm
  have m := u.basis.model
  have hj : (k+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin hk hk
  have ha := (u.prior hk).ordinal ak.le
  obtain ⟨_,z,x⟩ := linked_all u hj (u.process.table hj) ha f d k ak.le (Order.lt_succ k)
  have l := x ak
  exact ⟨_,z.generic _ h,(l.exact_start h).trans r,z.same l.base h⟩

theorem all_lifts (a : Actual D W G) : Lifts D G := by
  intro i j lt hj H h e
  have v := a.stage hj
  have eq : extension D H = extension D (G ∩ (series D j).P ∩ P D i) := by
    rw [P,S,a.restrictStage lt hj]
    exact e
  exact lift_generic a.run hj lt v h eq

#print axioms lift_generic
#print axioms all_lifts
end
end UniversalDet.MitchellChoice.Relabel
