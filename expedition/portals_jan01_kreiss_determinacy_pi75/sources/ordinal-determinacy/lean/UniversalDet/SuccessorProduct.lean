import UniversalDet.SuccessorSwap

/-!
# Producing the two presentations

One generic G is fixed. In the countable exterior, choose H meeting
the lifts of all the dense sets in the restoration by G as well.
Its projections are generic over that restoration. The converse
follows by bounded names and symmetry of ordinary set generics.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {D U G H P R A S t W : Z} {s : Presentation} {b : Ord}

def Across (s : Presentation) (D P R G H : Z) :=
  ∀ b A S t, CutOrder s D P R b A S t → Generic (extension D G) A S (H ∩ A)

def liftDense (P R E : Z) := P.sep (fun r => ∃ a ∈ E, relates R r a)

theorem lifts (o : GroundOrder U P R) (h : Projection P R A S) {E : Z}
    (d : Dense (fun p => p ∈ A) (relates S) E) :
    Dense (fun p => p ∈ P) (relates R) (liftDense P R E) := by
  refine ⟨fun _ k => sep_subset k,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,_,_,lift⟩ := h.proj _ hp
    obtain ⟨x,hx,le⟩ := d.2.1 _ ha
    obtain ⟨r,hr,rp,rx⟩ := lift _ (d.1 _ hx) le
    exact ⟨r,mem_sep.mpr ⟨hr,x,hx,rx⟩,rp⟩
  · intro p hp q hq le
    obtain ⟨x,hx,l⟩ := (mem_sep.mp hp).2
    exact mem_sep.mpr ⟨hq,x,hx,o.trans _ _ _ le l⟩

theorem partner (u : Presented s U D G P R) (count : (U : Set Z).Countable) :
    ∃ H, Presented s U D H P R ∧ Across s D P R G H := by
  let W := extension D G
  have cw : (W : Set Z).Countable :=
    extension_countable (count.mono (fun _ h => u.trans _ u.ground h)) G
  let family := ZFSet.range (fun z : W => liftDense P R z.val)
  have cnt : ((U ∪ family : Z) : Set Z).Countable := by
    apply (count.union (cw.image (liftDense P R))).mono
    intro E h
    rcases mem_union.mp h with k|k
    · exact Or.inl k
    obtain ⟨e,rfl⟩ := mem_range.mp k
    exact Or.inr ⟨e.val,e.property,rfl⟩
  obtain ⟨p,hp⟩ := u.generic.nonempty
  obtain ⟨H,gen,_⟩ := Forcing.through cnt ⟨_,mem_union.mpr (.inl u.ground)⟩
    (C := fun p => p ∈ P) (le := relates R) (fun _ h => u.trans _ u.order.conditions h)
    u.order.refl (fun a b c _ _ _ => u.order.trans a b c) (u.generic.cond _ hp)
  have ug := generic_restrict (show U ⊆ U ∪ family from fun _ h => mem_union.mpr (.inl h)) gen
  have v : Presented s U D H P R := { u with generic := ug }
  refine ⟨H,v,?_⟩
  intro b A S t h
  have k := v.prefix_generic h
  refine ⟨k.nonempty,k.cond,k.upward,k.directed,?_⟩
  intro E he d
  have mem : liftDense P R E ∈ family := mem_range.mpr ⟨⟨E,he⟩,rfl⟩
  obtain ⟨r,rh,l⟩ := gen.meet _ (mem_union.mpr (.inr mem)) (lifts u.order h.proj d)
  obtain ⟨a,ha,le⟩ := (mem_sep.mp l).2
  exact ⟨a,mem_inter.mpr ⟨ug.upward _ rh _ (h.proj.sub (d.1 _ ha)) le,d.1 _ ha⟩,ha⟩

theorem bounded_name (u : Presented s U D G P R) (c : CofinalCuts s D G P R)
    {x : Z} (hx : x ∈ extension D G) :
    ∃ b A S t, CutOrder s D P R b A S t ∧ x ∈ PrefixWorld D G A := by
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
  obtain ⟨b,lt,A,S,t,h,_⟩ := c _ (u.union.model.rankOrdinal hn)
  have same := val_restrict h.union.model.trans (u.restrict h) n (rankIn_iff.mpr ⟨hn,lt⟩)
  exact ⟨b,A,S,t,h,(eval_extension _ _ _).mpr ⟨n,hn,same⟩⟩

theorem filter_in (u : Presented s U D G P R) (h : CutOrder s D P R b A S t) :
    G ∩ A ∈ extension D G := by
  have m := u.union.model
  have a : Base D A S := ⟨m,h.base⟩
  have ht := (mem_inter.mp (h.top.member (u.prefix_generic h))).1
  have hm := a.point h.top.1
  let name := ZFSet.range fun q : A => ZFSet.pair (check t q.val) q.val
  have code : Expressible (fun W (w : Two (Fin 1) → Z) =>
      ∃ y ∈ W, Trace Collects W (w (some (some 0))) (w (some none)) y ∧
      w none = ZFSet.pair y (w (some none))) := by
    apply Expressible.bound
    apply Expressible.conj
    · apply trace_code collects_code
    · apply Expressible.ordered
  have hn : name ∈ D := by
    apply image_in m a.order.conditions (fun _ => t) (fun _ => hm) code
      (fun q => ZFSet.pair (check t q) q)
      (fun q hq => m.ordered (check_mem m hm (a.point hq)) (a.point hq))
    intro q hq y _
    constructor
    · rintro ⟨z,hz,k,e⟩
      have l := (check_iff m hm (a.point hq) hz).mp k
      exact (congrArg (fun x => ZFSet.pair x q) l.symm).trans e.symm
    · intro eq
      obtain ⟨k,l⟩ := (check_recursive m hm).total (a.point hq)
      exact ⟨_,k,l,eq.symm⟩
  apply (eval_extension _ _ _).mpr
  refine ⟨name,hn,?_⟩
  ext z
  rw [mem_val,mem_inter]
  constructor
  · rintro ⟨n,q,hq,e,rfl⟩
    obtain ⟨y,k⟩ := mem_range.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    rw [val_check ht]
    exact ⟨hq,y.property⟩
  rintro ⟨hz,k⟩
  exact ⟨_,z,hz,mem_range.mpr ⟨⟨z,k⟩,rfl⟩,val_check ht z⟩

theorem prefix_in (u : Presented s U D G P R) (c : CofinalCuts s D G P R)
    (h : CutOrder s D P R b A S t) : PrefixWorld D G A ⊆ extension D G := by
  intro x hx
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
  exact val_mem (u.model c).1 (filter_in u h) (u.sub hn)

theorem Across.symm (u : Presented s U D G P R) (v : Presented s U D H P R)
    (c : CofinalCuts s D G P R) (d : CofinalCuts s D H P R)
    (count : (U : Set Z).Countable) (across : Across s D P R G H) :
    Across s D P R H G := by
  intro b A S t h
  have k := u.prefix_generic h
  refine ⟨k.nonempty,k.cond,k.upward,k.directed,?_⟩
  intro E he dense
  obtain ⟨e,B,T,w,r,mem⟩ := bounded_name v d he
  have cnt : (D : Set Z).Countable := count.mono (fun _ j => u.trans _ u.ground j)
  have gen := swap ⟨u.union.model,h.base⟩ ⟨u.union.model,r.base⟩ r.top cnt k
    (generic_restrict (prefix_in u c h) (across _ _ _ _ r))
  exact gen.meet _ mem dense

end
end UniversalDet.Successor
