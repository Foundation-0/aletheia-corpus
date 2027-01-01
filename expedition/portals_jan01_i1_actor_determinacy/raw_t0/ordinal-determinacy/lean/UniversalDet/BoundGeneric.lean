import UniversalDet.BoundOrder

/-! A generic for any summand yields a generic of the lottery
sum with exactly the same universe of interpretations. -/
namespace UniversalDet.Bound.Lottery
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {M A R g E p D : Z}

def lift (R g : Z) := insert (∅ : Z) (prod ({R} : Z) g)

theorem mem_lift : pair R p ∈ lift R g ↔ p ∈ g := by
  rw [lift,mem_insert_iff,or_iff_right (nonempty _ _),pair_mem_prod,
    and_iff_right (mem_singleton.mpr rfl)]

theorem parts (h : p ∈ lift R g) : p = ∅ ∨ ∃ i ∈ g, p = pair R i := by
  rcases mem_insert_iff.mp h with k|k
  · exact .inl k
  obtain ⟨S,s,i,hi,rfl⟩ := mem_prod.mp k
  obtain rfl := mem_singleton.mp s
  exact .inr ⟨i,hi,rfl⟩

def sectionAt (A R D : Z) := A.sep fun i => pair R i ∈ D

theorem section_mem (m : ModelsZF M) (ha : A ∈ M) (hr : R ∈ M) (hd : D ∈ M) :
    sectionAt A R D ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact c.sep m ha ![R,D] (by intro j; fin_cases j; exact hr; exact hd)

theorem dense (o : GroundOrder M A R) (d : Dense (fun i => i ∈ sum M A)
    (relates (relation M A)) D) :
    Dense (fun i => i ∈ A) (relates R) (sectionAt A R D) := by
  have h := (mem_orders o.conditions).mpr o
  refine ⟨fun _ k => (mem_sep.mp k).1,?_,?_⟩
  · intro i hi
    obtain ⟨p,hp,e⟩ := d.2.1 _ (tag h hi)
    obtain ⟨q,hq,rfl,t⟩ := below e
    exact ⟨_,mem_sep.mpr ⟨hq,hp⟩,t⟩
  intro i hi j hj e
  obtain ⟨a,k⟩ := mem_sep.mp hi
  exact mem_sep.mpr ⟨hj,d.2.2 _ k _ (tag h hj) (branch h hj a e)⟩

theorem generic (m : ModelsZF M) (o : GroundOrder M A R) (k : Generic M A R g) :
    Generic M (sum M A) (relation M A) (lift R g) := by
  have h := (mem_orders o.conditions).mpr o
  have b : Base M (sum M A) (relation M A) := ⟨m,order m o.conditions⟩
  have sub : lift R g ⊆ sum M A := by
    intro p hp
    rcases parts hp with rfl|⟨i,hi,rfl⟩
    · exact (top M A).1
    exact tag h (k.cond _ hi)
  have a : (∅ : Z) ∈ lift R g := mem_insert _ _
  refine ⟨⟨_,a⟩,fun _ t => sub t,?_,?_,?_⟩
  · intro p hp q _ e
    rcases parts hp with rfl|⟨i,hi,rfl⟩
    · rcases (step.mp e).2.2 with rfl|⟨R,_,j,_,_,_,x,_⟩
      · exact a
      exact (nonempty R j x.symm).elim
    rcases above e with rfl|⟨j,hj,rfl,t⟩
    · exact a
    exact mem_lift.mpr (k.upward _ hi _ hj t)
  · intro p hp q hq
    rcases parts hp with rfl|⟨i,hi,rfl⟩
    · exact ⟨_,hq,(top M A).2 _ (sub hq),b.reflexive (sub hq)⟩
    rcases parts hq with rfl|⟨j,hj,rfl⟩
    · exact ⟨_,hp,b.reflexive (sub hp),(top M A).2 _ (sub hp)⟩
    obtain ⟨s,hs,l,r⟩ := k.directed _ hi _ hj
    exact ⟨_,mem_lift.mpr hs,branch h (k.cond _ hs) (k.cond _ hi) l,
      branch h (k.cond _ hs) (k.cond _ hj) r⟩
  intro D hd d
  obtain ⟨p,hp,e⟩ := k.meet _ (section_mem m o.conditions o.order hd) (dense o d)
  exact ⟨_,mem_lift.mpr hp,(mem_sep.mp e).2⟩

theorem extension_same (m : ModelsZF M) (o : GroundOrder M A R) (k : Generic M A R g) :
    extension M (lift R g) = extension M g := by
  have a : Base M A R := ⟨m,o⟩
  have b : Base M (sum M A) (relation M A) := ⟨m,order m o.conditions⟩
  have f := generic m o k
  have h : lift R g ∈ extension M g := (a.zf k).adjoin (a.zf k).empty
    ((a.zf k).product ((a.zf k).sing (a.ground k o.order)) (a.generic_mem k))
  have e : sectionAt A R (lift R g) = g := by
    ext x
    rw [sectionAt,mem_sep,mem_lift]
    exact and_iff_right_of_imp fun u => k.cond _ u
  have u := section_mem (b.zf f) (b.ground f o.conditions) (b.ground f o.order) (b.generic_mem f)
  rw [e] at u
  ext x
  rw [eval_extension,eval_extension]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (eval_extension _ _ _).mp (val_mem (a.zf k) h (a.ground k ht))
  · rintro ⟨t,ht,rfl⟩
    exact (eval_extension _ _ _).mp (val_mem (b.zf f) u (b.ground f ht))

theorem includes (m : ModelsZF M) (o : GroundOrder M A R)
    (h : ∃ g, Generic M A R g ∧ Evaluates M E g) :
    ∃ g, Generic M (sum M A) (relation M A) g ∧ Evaluates M E g := by
  obtain ⟨g,k,e⟩ := h
  refine ⟨_,generic m o k,?_⟩
  rw [Small.extension_eq e,← extension_same m o k]
  exact eval_extension _ _

end
end UniversalDet.Bound.Lottery
