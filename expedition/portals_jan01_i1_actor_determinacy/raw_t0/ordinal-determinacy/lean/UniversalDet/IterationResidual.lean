import UniversalDet.IterationSeparative
import UniversalDet.IterationDecide

/-! The residual poset is definable from the full order, the initial
segment and its generic filter. Its separative modification represents
exactly the order used in the guarded-union argument. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E W G : Z}
    {C : Coding D T} {p q s : P} {b : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P}

def cone (a : Alphabet C) (b : Ord) :=
  filterPairs (prod (a.earlier b) C.poset) fun s p =>
    ∀ t ∈ a.earlier b, relates a.relation p t → relates a.relation s t

theorem cone_mem (d : ModelsZF D) (a : Alphabet C) (hb : b < T.endPt) :
    cone a b ∈ D := by
  let v := ![a.earlier b,a.relation]
  have hm := a.earlier_mem d hb
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact hm
    · exact (a.groundOrder d).order
  let k := fun j : Fin 2 => some (some (some j))
  have h : Expressible (fun _ (r : Option (Option (Option (Fin 2))) → Z) =>
      ∀ t ∈ r (k 0), relates (r (k 1)) (r none) t → relates (r (k 1)) (r (some none)) t) := by
    unfold relates
    firstOrder
  obtain ⟨φ,hφ⟩ := h
  have bound := d.product hm C.known
  apply d.filter bound _ v hv φ
  intro x hx y hy z hz
  apply hφ D d.trans _ (bindVar y (bindVar x (bindVar z v)))
  rintro (_|_|_|i)
  · exact hy
  · exact hx
  · exact d.trans _ bound hz
  · exact hv i

theorem cone_iff (A : T.Presentation) (a : Alphabet C) (hb : b < T.endPt)
    (hs : C.code s ∈ a.earlier b) :
    pair (C.code s) (C.code p) ∈ cone a b ↔ s ≤ T.proj b p := by
  rw [cone,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨hs,a.contains p⟩)]
  constructor
  · intro h
    exact (a.relates_code _ _).mp (h _ ((a.earlier_iff hb _).mpr (proj_proj A le_rfl hb.le p))
      ((a.relates_code _ _).mpr (A.proj_le hb.le _)))
  · intro h z hz l
    obtain ⟨t,rfl⟩ := C.range _ (mem_sep.mp hz).1
    have tfix := (a.earlier_iff hb t).mp hz
    have u := proj_monotone A hb.le ((a.relates_code _ _).mp l)
    rw [tfix] at u
    exact (a.relates_code _ _).mpr (h.trans u)

def prefixData (A : T.Presentation) (d : ModelsZF D) (a : Alphabet C) (hb : b < T.endPt)
    (rank : ∀ h ∈ C.cuts, b < h → (a.earlier b).rank < h) : PrefixData C b where
  base := a.earlier b
  base_mem := a.earlier_mem d hb
  subset := sep_subset
  fixed := a.earlier_iff hb
  leGraph := cone a b
  le_mem := cone_mem d a hb
  below := fun _ _ hs => cone_iff A a hb hs
  rank := rank

def residual (a : Alphabet C) (b : Ord) (G : Z) : Z :=
  C.poset.sep fun p => ∃ s ∈ G, pair s p ∈ cone a b

def restricted (a : Alphabet C) (Q : Z) := a.relation ∩ prod Q Q

theorem residual_mem (d : ModelsZF D) (a : Alphabet C) (hb : b < T.endPt)
    (w : PrefixWorld C b g) : residual a b w.generic.G ∈ w.row.W := by
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ s ∈ v (some 0), pair s (v none) ∈ v (some 1)) := by firstOrder
  have hv : InModel w.row.W ![w.generic.G,cone a b] := by
    intro j
    fin_cases j
    · exact w.generic.internal
    · exact w.extendsGround (cone_mem d a hb)
  exact h.sep w.row.model (w.extendsGround C.known) _ hv

theorem residual_iff (A : T.Presentation) (a : Alphabet C) (hb : b < T.endPt)
    (hg : g ∈ T.worlds) (w : PrefixWorld C b g) (p : P) :
    C.code p ∈ residual a b w.generic.G ↔ p ∈ T.quotient b g := by
  rw [residual,mem_sep,and_iff_right (a.contains p)]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨s,rfl⟩ := C.range _ (w.generic.sub hz)
    obtain ⟨hs,hs'⟩ := (w.generic.gate s).mp hz
    exact (A.filter g hg).up hs' ((cone_iff A a hb ((a.earlier_iff hb _).mpr hs)).mp h)
  · intro hp
    have fix := proj_proj A le_rfl hb.le p
    exact ⟨_,(w.generic.gate _).mpr ⟨fix,hp⟩,
      (cone_iff A a hb ((a.earlier_iff hb _).mpr fix)).mpr le_rfl⟩

theorem restrictedOrder_iff {x y Q : Z} (a : Alphabet C) :
    relates (restricted a Q) x y ↔ relates a.relation x y ∧ x ∈ Q ∧ y ∈ Q := by
  rw [restricted,relates,mem_inter,pair_mem_prod]
  rfl

theorem residual_base (d : ModelsZF D) (a : Alphabet C) (hb : b < T.endPt)
    (w : PrefixWorld C b g) :
    Base w.row.W (residual a b w.generic.G) (restricted a (residual a b w.generic.G)) := by
  have h := residual_mem d a hb w
  have k := a.groundOrder d
  refine ⟨w.row.model,h,w.row.model.intersection (w.extendsGround k.order)
    (w.row.model.product h h),fun _ l => (mem_inter.mp l).2,?_,?_⟩
  · exact fun _ hp => (restrictedOrder_iff a).mpr ⟨k.refl _ (mem_sep.mp hp).1,hp,hp⟩
  · intro x y z l u
    obtain ⟨l',hx,_⟩ := (restrictedOrder_iff a).mp l
    obtain ⟨u',_,hz⟩ := (restrictedOrder_iff a).mp u
    exact (restrictedOrder_iff a).mpr ⟨k.trans _ _ _ l' u',hx,hz⟩

def residualStar (a : Alphabet C) (b : Ord) (G : Z) :=
  sepOrder (residual a b G) (restricted a (residual a b G))

theorem residualStar_iff (A : T.Presentation) (a : Alphabet C) (hb : b < T.endPt)
    (hg : g ∈ T.worlds) (w : PrefixWorld C b g) (hp : p ∈ T.quotient b g)
    (hq : q ∈ T.quotient b g) :
    relates (residualStar a b w.generic.G) (C.code p) (C.code q) ↔ T.sepLE b g p q := by
  have mem := residual_iff A a hb hg w
  have hp' := (mem _).mpr hp
  have hq' := (mem _).mpr hq
  rw [residualStar,sepOrder_iff,and_iff_right ⟨hp',hq'⟩]
  constructor
  · intro h r hr l
    have hr' := (mem _).mpr hr
    obtain ⟨z,hz,u,v⟩ := h _ hr' ((restrictedOrder_iff a).mpr ⟨(a.relates_code _ _).mpr l,hr',hp'⟩)
    obtain ⟨s,rfl⟩ := C.range _ (mem_sep.mp hz).1
    exact ⟨s,(mem _).mp hz,(a.relates_code _ _).mp ((restrictedOrder_iff a).mp u).1,
      (a.relates_code _ _).mp ((restrictedOrder_iff a).mp v).1⟩
  · intro h z hz l
    obtain ⟨r,rfl⟩ := C.range _ (mem_sep.mp hz).1
    obtain ⟨s,hs,u,v⟩ := h _ ((mem _).mp hz)
      ((a.relates_code _ _).mp ((restrictedOrder_iff a).mp l).1)
    have hs' := (mem _).mpr hs
    exact ⟨_,hs',(restrictedOrder_iff a).mpr ⟨(a.relates_code _ _).mpr u,hs',hz⟩,
      (restrictedOrder_iff a).mpr ⟨(a.relates_code _ _).mpr v,hs',hq'⟩⟩

end
end UniversalDet.Iteration.Frame
