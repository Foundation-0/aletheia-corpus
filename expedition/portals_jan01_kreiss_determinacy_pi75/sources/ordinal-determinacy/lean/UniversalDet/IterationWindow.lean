import UniversalDet.IterationFactor

/-! Localize an arbitrary internal descending sequence on a cone of
initial-segment conditions. A name for the initial generic is used to
check in each world that the name for the quotient still has its intended
meaning. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section

def filterName (B : Z) : Z := ZFSet.range fun q : B => pair (check q.val q.val) q.val

theorem filterName_mem {D B : Z} (d : ModelsZF D) (hb : B ∈ D) : filterName B ∈ D := by
  have h : Expressible (fun W (w : Option (Option (Fin 1)) → Z) =>
      ∃ y ∈ W, Trace Collects W (w (some none)) (w (some none)) y ∧
        w none = pair y (w (some none))) := by
    apply Expressible.bound
    apply Expressible.conj
    · apply trace_code collects_code
    · apply Expressible.ordered
  have m : ∀ q ∈ B, q ∈ D := fun _ hq => d.trans _ hb hq
  apply image_in d hb (fun _ => B) (fun _ => hb) h (fun q => pair (check q q) q)
    (fun q hq => d.ordered (check_mem d (m _ hq) (m _ hq)) (m _ hq))
  intro q hq y _
  constructor
  · rintro ⟨a,ha,k,e⟩
    have l := (check_iff d (m _ hq) (m _ hq) ha).mp k
    exact (congrArg (fun x => pair x q) l.symm).trans e.symm
  · intro eq
    obtain ⟨k,l⟩ := (check_recursive d (m _ hq)).total (m _ hq)
    exact ⟨_,k,l,eq.symm⟩

theorem val_filterName {B G : Z} (h : G ⊆ B) : val G (filterName B) = G := by
  ext z
  rw [mem_val]
  constructor
  · rintro ⟨u,q,hq,e,rfl⟩
    obtain ⟨a,k⟩ := mem_range.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    rwa [val_check hq]
  · intro hz
    exact ⟨_,z,hz,mem_range.mpr ⟨⟨z,h hz⟩,rfl⟩,val_check hz z⟩

def Window (I P R L H Q f : Z) : Prop :=
  (∀ x ∈ Q, x ∈ P) ∧
  (∀ x ∈ P, x ∈ Q ↔ ∃ s ∈ H, pair s x ∈ L) ∧ IsFunc I Q f ∧
  (∀ i ∈ I, ∀ j ∈ i, ∀ x ∈ Q, ∀ y ∈ Q, pair i x ∈ f → pair j y ∈ f → BelowStar Q R x y)

theorem window_code : Expressible (fun _ (v : Fin 7 → Z) =>
    Window (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold Window BelowStar relates
  firstOrder

namespace Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E H Q I f : Z}
    {C : Coding D T} {p q s : P} {b τ : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P}

theorem window_iff (a : Alphabet C) (b : Ord) :
    Window I C.poset a.relation (cone a b) H Q f ↔
      Q = residual a b H ∧ IsFunc I Q f ∧ Descends I Q (residualStar a b H) f := by
  constructor
  · rintro ⟨sub,mem,func,desc⟩
    have eq : Q = residual a b H := by
      ext x
      rw [residual,mem_sep]
      exact ⟨fun h => ⟨sub x h,(mem _ (sub x h)).mp h⟩,fun h => (mem _ h.1).mpr h.2⟩
    subst Q
    refine ⟨rfl,func,?_⟩
    intro i hi j hj x hx y hy l k
    refine sepOrder_iff.mpr ⟨⟨hx,hy⟩,?_⟩
    intro r hr u
    obtain ⟨t,ht,v,w⟩ := desc _ hi _ hj _ hx _ hy l k _ hr ((restrictedOrder_iff a).mp u).1
    exact ⟨t,ht,(restrictedOrder_iff a).mpr ⟨v,ht,hr⟩,(restrictedOrder_iff a).mpr ⟨w,ht,hy⟩⟩
  · rintro ⟨rfl,func,desc⟩
    refine ⟨fun _ h => (mem_sep.mp h).1,fun _ hx => mem_sep.trans (and_iff_right hx),func,?_⟩
    intro i hi j hj x hx y hy l k r hr u
    obtain ⟨t,ht,v,w⟩ := (sepOrder_iff.mp (desc _ hi _ hj _ hx _ hy l k)).2
      _ hr ((restrictedOrder_iff a).mpr ⟨u,hr,hx⟩)
    exact ⟨t,ht,((restrictedOrder_iff a).mp v).1,((restrictedOrder_iff a).mp w).1⟩

def windowArgs (a : Alphabet C) (b : Ord) (I t Y z : Z) : Fin 7 → Z :=
  ![check t I,check t C.poset,check t a.relation,check t (cone a b),
    filterName (a.earlier b),Y,z]

theorem window_args_iff {t Y z : Z} (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (ht : t ∈ (worlds.atCut b hb g hg).generic.G)
    (hi : I ∈ D) (hy : Y ∈ D) (hz : z ∈ D) :
    let v := worlds.atCut b hb g hg
    let G := v.generic.G
    Holds v.row.W window_code.choose (val G ∘ windowArgs a b I t Y z) ↔
      val G Y = residual a b G ∧ IsFunc I (val G Y) (val G z) ∧
        Descends I (val G Y) (residualStar a b G) (val G z) := by
  let v := worlds.atCut b hb g hg
  let G := v.generic.G
  have ev := w.evaluated _ hb _ hg
  have eq : val G ∘ windowArgs a b I t Y z =
      ![I,C.poset,a.relation,cone a b,G,val G Y,val G z] := by
    funext i
    fin_cases i
    · exact val_check ht _
    · exact val_check ht _
    · exact val_check ht _
    · exact val_check ht _
    · exact val_filterName (fun _ h => (prefixGeneric w hb hg).cond _ h)
    · rfl
    · rfl
  have hv : InModel v.row.W ![I,C.poset,a.relation,cone a b,G,val G Y,val G z] := by
    intro i
    fin_cases i
    · exact v.extendsGround hi
    · exact v.extendsGround C.known
    · exact v.extendsGround (a.groundOrder d).order
    · exact v.extendsGround (cone_mem d a hb)
    · exact v.generic.internal
    · exact (ev _).mpr ⟨_,hy,rfl⟩
    · exact (ev _).mpr ⟨_,hz,rfl⟩
  dsimp only
  rw [eq]
  exact (window_code.choose_spec _ v.row.model.trans _ _ hv).trans (window_iff a b)

theorem window (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (hi : I ∈ D) {z : Z} (hz : z ∈ D)
    (func : IsFunc I (residual a b (worlds.atCut b hb g hg).generic.G)
      (val (worlds.atCut b hb g hg).generic.G z))
    (desc : Descends I (residual a b (worlds.atCut b hb g hg).generic.G)
      (residualStar a b (worlds.atCut b hb g hg).generic.G)
      (val (worlds.atCut b hb g hg).generic.G z)) :
    ∃ q ∈ g, T.proj b q = q ∧ ∀ u, ∀ hu : u ∈ T.worlds, q ∈ u →
      let G := (worlds.atCut b hb u hu).generic.G
      IsFunc I (residual a b G) (val G z) ∧
        Descends I (residual a b G) (residualStar a b G) (val G z) := by
  let v := worlds.atCut b hb g hg
  obtain ⟨Y,hy,he⟩ := (w.evaluated _ hb _ hg _).mp (residual_mem d a hb v)
  obtain ⟨t,ht⟩ := (prefixGeneric w hb hg).nonempty
  have hm := (prefixBase d a hb).point ((prefixGeneric w hb hg).cond _ ht)
  have hv : InModel D (windowArgs a b I t Y z) := by
    intro i
    fin_cases i
    · exact check_mem d hm hi
    · exact check_mem d hm C.known
    · exact check_mem d hm (a.groundOrder d).order
    · exact check_mem d hm (cone_mem d a hb)
    · exact filterName_mem d (a.earlier_mem d hb)
    · exact hy
    · exact hz
  have holds := (window_args_iff d w hb hg ht hi hy hz).mpr ⟨he,by rwa [he],by rwa [he]⟩
  obtain ⟨r,hr,fix,forces⟩ := singleDecision d w hb hg _ hv holds
  obtain ⟨s,rfl⟩ := C.range _ (v.generic.sub ht)
  obtain ⟨fs,hs⟩ := (v.generic.gate _).mp ht
  obtain ⟨l,hl,lr,ls⟩ := (A.filter g hg).meet hr hs
  refine ⟨_,(A.filter g hg).up hl (A.proj_le hb.le l),proj_proj A le_rfl hb.le l,?_⟩
  intro u hu hl'
  have above : ∀ t, T.proj b t = t → l ≤ t → t ∈ u := by
    intro x fx lx
    have h := proj_monotone A hb.le lx
    rw [fx] at h
    exact (A.filter _ hu).up hl' h
  have ht' := ((worlds.atCut b hb u hu).generic.gate _).mpr ⟨fs,above _ fs ls⟩
  have statement := (prefixForces A d w hb fix _ hv).mp forces _ hu (above _ fix lr)
  obtain ⟨eq,f',d'⟩ := (window_args_iff d w hb hu ht' hi hy hz).mp statement
  rw [eq] at f' d'
  exact ⟨f',d'⟩

end Frame
end
end UniversalDet.Iteration
