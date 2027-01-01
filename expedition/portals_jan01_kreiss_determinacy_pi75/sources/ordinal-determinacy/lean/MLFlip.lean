import MLAssign

/-! A ground-coded involution of the class of generics interchanges any
    two giving the same extension. It need not permute the conditions. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Reread
variable {D P R g h p t A U V : Z}

structure Flip (D P R A : Z) : Prop where
  inside : A ∈ D
  bound : A ⊆ prod P P
  generic : ∀ g, Generic D P R g → Generic D P R (Iteration.pull P A g)
  twice : ∀ g, Generic D P R g → Iteration.pull P A (Iteration.pull P A g) = g

theorem Flip.same (f : Flip D P R A) (b : Base D P R) (gen : Generic D P R g) :
    extension D (Iteration.pull P A g) = extension D g := by
  have i := action_inclusion (G := g) b.model f.inside f.bound
  have j := action_inclusion (G := Iteration.pull P A g) b.model f.inside f.bound
  rw [f.twice g gen] at j
  exact ZFSet.ext fun _ => ⟨fun x => i x,fun x => j x⟩

theorem maximal (b : Base D P R) (f : Generic D P R g) (e : Generic D P R h)
    (sub : g ⊆ h) : g = h := by
  refine ZFSet.ext fun x => ⟨fun k => sub k,fun k => ?_⟩
  have hx := e.cond _ k
  let T := P.sep fun y => pair y x ∈ R
  have m : T ∈ D := (Expressible.link none (some 0) (some 1)).sep b.model
    b.order.conditions ![x,R] (by intro i; fin_cases i; exact b.point hx; exact b.order.order)
  have d : ∀ p ∈ g, ∃ q ∈ T, relates R q p := by
    intro u hu
    obtain ⟨q,hq,r,s⟩ := e.directed x k u (sub hu)
    exact ⟨_,mem_sep.mpr ⟨e.cond _ hq,r⟩,s⟩
  obtain ⟨q,hq,s⟩ := b.meet f m d
  exact f.upward _ hq x hx (mem_sep.mp s).2

def Edge (p U V g h : Z) :=
  (p ∈ g ∧ p ∉ h ∧ val g U = h ∧ val h V = g) ∨
  (p ∉ g ∧ p ∈ h ∧ val g V = h ∧ val h U = g)

theorem Edge.rev (e : Edge p U V g h) : Edge p U V h g := by
  rcases e with ⟨a,c,d,f⟩|⟨a,c,d,f⟩
  · exact .inr ⟨c,a,f,d⟩
  exact .inl ⟨c,a,f,d⟩

theorem Edge.unique {k : Z} (e : Edge p U V g h) (f : Edge p U V g k) : h = k := by
  rcases e with ⟨a,_,d,_⟩|⟨a,_,d,_⟩ <;> rcases f with ⟨b,_,r,_⟩|⟨b,_,r,_⟩
  · exact d.symm.trans r
  · exact (b a).elim
  · exact (a b).elim
  exact d.symm.trans r

def Linked (W P R Y p U V g h : Z) :=
  Meets P R Y h ∧ ((p ∈ g ∧ p ∉ h ∧ Value W g U h ∧ Value W h V g) ∨
    (p ∉ g ∧ p ∈ h ∧ Value W g V h ∧ Value W h U g))

theorem linked_code {α : Type} (a r y p u v g h : α) :
    Expressible (fun W z => Linked W (z a) (z r) (z y) (z p) (z u) (z v) (z g) (z h)) := by
  unfold Linked
  apply Expressible.conj
  · apply meets_code
  unfold Value PartialVal
  firstOrder

def Exchange (W g x : Z) (v : Fin 6 → Z) :=
  (∃ h ∈ W, Linked W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) g h ∧ x ∈ h) ∨
  (x ∈ g ∧ ¬ ∃ h ∈ W, Linked W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) g h)

theorem exchange_code : Expressible (fun W (v : Two (Fin 6) → Z) =>
      Exchange W (v (some none)) (v none) (v ∘ some ∘ some)) := by
  unfold Exchange
  simp only [Function.comp_apply]
  apply Expressible.disj
  · apply Expressible.bound
    apply Expressible.conj
    · apply linked_code
    firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.neg
  apply Expressible.bound
  apply linked_code

theorem swap_edges (b : Base D P R) (top : IsTop P R t) (hp : p ∈ D)
    (u : U ∈ D) (v : V ∈ D) :
    ∃ A, Flip D P R A ∧ OpenRight R A ∧ ∀ g, Generic D P R g →
      (∀ h, Generic D P R h → Edge p U V g h → Iteration.pull P A g = h) ∧
      ((¬ ∃ h, Generic D P R h ∧ Edge p U V g h) → Iteration.pull P A g = g) := by
  have k := b.order.conditions
  obtain ⟨A,a,s,d,r⟩ := uniform_pull b top (V := Exchange) exchange_code
    (v := ![P,R,powers D P,p,U,V]) (by
      intro i; fin_cases i
      exact k; exact b.order.order; exact b.model.power _ k; exact hp; exact u; exact v)
  let J := Iteration.pull P A
  have core (x : Z) (f : Generic D P R x) :
      (∀ h, Generic D P R h → Edge p U V x h → J x = h) ∧
      ((¬ ∃ h, Generic D P R h ∧ Edge p U V x h) → J x = x) := by
    have m := b.zf f
    have z := b.generic_mem f
    have read (y : Z) (hy : y ∈ extension D x) :
        Linked (extension D x) P R (powers D P) p U V x y ↔
          Generic D P R y ∧ Edge p U V x y := by
      unfold Linked Edge
      rw [meets_iff,value_iff m z (b.ground f u),value_iff m hy (b.ground f v),
        value_iff m z (b.ground f v),value_iff m hy (b.ground f u)]
    constructor
    · intro y e h
      have hy : y ∈ extension D x := by
        rcases h with ⟨_,_,l,_⟩|⟨_,_,l,_⟩
        · exact (eval_extension _ _ _).mpr ⟨_,u,l⟩
        exact (eval_extension _ _ _).mpr ⟨_,v,l⟩
      have w := (read y hy).mpr ⟨e,h⟩
      ext q
      constructor
      · intro qx
        rcases (r x f q (mem_sep.mp qx).1).mp qx with ⟨l,hl,o,i⟩|⟨_,c⟩
        · exact (h.unique ((read l hl).mp o).2).symm ▸ i
        exact (c ⟨y,hy,w⟩).elim
      intro qy
      exact (r x f q (e.cond _ qy)).mpr (.inl ⟨y,hy,w,qy⟩)
    intro ne
    have no : ¬ ∃ y ∈ extension D x, Linked (extension D x) P R (powers D P) p U V x y :=
      fun ⟨y,h,o⟩ => ne ⟨y,(read y h).mp o⟩
    ext q
    constructor
    · intro qx
      rcases (r x f q (mem_sep.mp qx).1).mp qx with ⟨l,hl,o,_⟩|⟨i,_⟩
      · exact (no ⟨l,hl,o⟩).elim
      exact i
    exact fun i => (r x f q (f.cond _ i)).mpr (.inr ⟨i,no⟩)
  have laws (x : Z) (f : Generic D P R x) : Generic D P R (J x) ∧ J (J x) = x := by
    by_cases h : ∃ y, Generic D P R y ∧ Edge p U V x y
    · obtain ⟨y,k',e⟩ := h
      rw [(core _ f).1 _ k' e]
      exact ⟨k',(core _ k').1 _ f e.rev⟩
    rw [(core _ f).2 h]
    exact ⟨f,(core _ f).2 h⟩
  exact ⟨A,⟨a,s,fun x f => (laws _ f).1,fun x f => (laws _ f).2⟩,d,core⟩

theorem swap (b : Base D P R) (top : IsTop P R t) (f : Generic D P R g)
    (e : Generic D P R h) (same : extension D g = extension D h) :
    ∃ A, Flip D P R A ∧ OpenRight R A ∧ Iteration.pull P A g = h := by
  obtain ⟨U,u,hU⟩ := (eval_extension D g h).mp (same.symm ▸ b.generic_mem e)
  obtain ⟨V,v,hV⟩ := (eval_extension D h g).mp (same ▸ b.generic_mem f)
  by_cases l : g ⊆ h
  · have eq := maximal b f e l
    obtain ⟨A,a,d,w⟩ := swap_edges b top (b.point top.1) u v
    refine ⟨A,a,d,((w _ f).2 ?_).trans eq⟩
    rintro ⟨x,m,⟨_,n,_⟩|⟨n,_⟩⟩
    · exact n (top.member m)
    exact n (top.member f)
  have z : ∃ p ∈ g, p ∉ h := by
    by_contra! k
    exact l (fun x y => k x y)
  obtain ⟨p,hp,n⟩ := z
  obtain ⟨A,a,d,w⟩ := swap_edges b top (b.point (f.cond _ hp)) u v
  exact ⟨A,a,d,(w _ f).1 _ e (.inl ⟨hp,n,hU,hV⟩)⟩

#print axioms swap
end
end UniversalDet.MitchellChoice.Relabel
