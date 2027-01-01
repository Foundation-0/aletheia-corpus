import Continuum.ShiftSymmetry
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationFactor and IterationListNames. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G : Z}
    {C : Coding D T} {p q s : P} {b : Ord} {a : Alphabet C} {worlds : Bundle C}
    {g : Set P}

theorem factor (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) :
    let f := worlds.atCut b hb _ hg
    Generic f.row.W (residual a b f.generic.G) (restricted a (residual a b f.generic.G)) G := by
  let f := worlds.atCut b hb _ hg
  let Q := residual a b f.generic.G
  have full : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  have pre := prefixGeneric w hb hg
  have mem := residual_iff A a hb hg f
  have cond : G ⊆ Q := by
    intro z hz
    obtain ⟨p,rfl⟩ := C.range _ (gen.cond _ hz)
    exact (mem p).mpr ((A.filter _ hg).up (show p ∈ Alphabet.fromWorld (C := C) G from hz)
      (A.proj_le hb.le p))
  refine ⟨gen.nonempty,fun _ h => cond h,?_,?_,?_⟩
  · intro x hx y hy l
    exact gen.upward x hx y (mem_sep.mp hy).1 ((restrictedOrder_iff a).mp l).1
  · intro x hx y hy
    obtain ⟨z,hz,u,v⟩ := gen.directed _ hx _ hy
    exact ⟨z,hz,(restrictedOrder_iff a).mpr ⟨u,cond hz,cond hx⟩,
      (restrictedOrder_iff a).mpr ⟨v,cond hz,cond hy⟩⟩
  · intro F hF dense
    obtain ⟨t,ht,J,hJ,read⟩ := trace_set (prefixBase d a hb) pre (w.evaluated _ hb _ hg) hF C.known
    have internal := common_mem full (a.earlier_mem d hb) ht hJ
    have hit : ∃ x ∈ G, x ∈ common D (a.earlier b) C.poset a.relation t J := by
      apply full.meet gen internal
      intro y hy
      obtain ⟨z,hz,l⟩ := dense.2.1 _ (cond hy)
      have hm := dense.1 _ hz
      obtain ⟨p,rfl⟩ := C.range _ (mem_sep.mp hm).1
      obtain ⟨s,hs,h⟩ := (read _ (a.contains _)).mp hz
      obtain ⟨u,rfl⟩ := C.range _ (f.generic.sub hs)
      obtain ⟨fix,hu⟩ := (f.generic.gate _).mp hs
      obtain ⟨r,rp,ru⟩ := residual_merge A d a hb hg ((mem p).mp hm) hu fix
      have rp' := (a.relates_code _ _).mpr rp
      exact ⟨_,mem_sep.mpr ⟨a.contains r,_,a.contains p,_,pre.cond _ hs,
        _,fst_in d.trans (d.trans _ hJ h),rfl,h,rp',(a.relates_code _ _).mpr ru⟩,
        full.chain rp' ((restrictedOrder_iff a).mp l).1⟩
    obtain ⟨x,hx,he⟩ := hit
    obtain ⟨_,p,hp,s,hs,_,_,rfl,h,xp,xs⟩ := mem_sep.mp he
    have hs' : s ∈ f.generic.G := by
      rw [filter_prefix_eq a hb f.generic]
      exact mem_inter.mpr ⟨gen.upward x hx s (mem_sep.mp hs).1 xs,hs⟩
    exact ⟨p,gen.upward x hx p hp xp,(read _ hp).mpr ⟨s,hs',h⟩⟩

end
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E z : Z}
    {C : Coding D T} {p q s : P} {b τ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {g : Set P} {u : Set P → Set.Iio τ → P}

def ReadsList (worlds : Bundle C) (hb : b < T.endPt) (q : P) (z : Z)
    (u : Set P → Set.Iio τ → P) : Prop :=
  ∀ g, ∀ hg : g ∈ T.worlds, ∀ i : Set.Iio τ, ∀ p : P,
    let G := (worlds.atCut b hb g hg).generic.G
    Reads i.val.toZFSet (C.code p) (C.code q) G (val G z) ↔ u g i = p

def ListCone (worlds : Bundle C) (a : Alphabet C) (hb : b < T.endPt)
    (q : P) (τ : Ord) (z : Z) : Prop :=
  ∀ g, ∀ hg : g ∈ T.worlds, q ∈ g →
    let G := (worlds.atCut b hb g hg).generic.G
    IsFunc τ.toZFSet (residual a b G) (val G z) ∧
      Descends τ.toZFSet (residual a b G) (residualStar a b G) (val G z)

theorem list_reading (A : T.Presentation) (a : Alphabet C) (hb : b < T.endPt)
    (fix : T.proj b q = q) (good : ListCone worlds a hb q τ z) :
    ∃ u : Set P → Set.Iio τ → P, ReadsList worlds hb q z u := by
  have h : ∀ g, ∀ i : Set.Iio τ, ∃ p : P, ∀ hg : g ∈ T.worlds, ∀ r,
      let G := (worlds.atCut b hb g hg).generic.G
      Reads i.val.toZFSet (C.code r) (C.code q) G (val G z) ↔ p = r := by
    intro g i
    by_cases hg : g ∈ T.worlds
    · let v := worlds.atCut b hb g hg
      by_cases hq : q ∈ g
      · have hq' := (v.generic.gate q).mpr ⟨fix,hq⟩
        have f := (good _ hg hq).1
        obtain ⟨x,hx,_⟩ := f.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property)
        obtain ⟨p,rfl⟩ := C.range _ (mem_sep.mp (pair_mem_prod.mp (f.1 hx)).2).1
        refine ⟨p,fun _ r => ?_⟩
        constructor
        · rintro (⟨_,hr⟩|⟨k,_⟩)
          · exact code_injective A a (isFunc_unique f hx hr)
          · exact (k hq').elim
        · rintro rfl
          exact .inl ⟨hq',hx⟩
      · have hq' : C.code q ∉ v.generic.G := fun h => hq ((v.generic.gate _).mp h).2
        refine ⟨q,fun _ r => ?_⟩
        constructor
        · rintro (⟨h,_⟩|⟨_,e⟩)
          · exact (hq' h).elim
          · exact code_injective A a e.symm
        · rintro rfl
          exact .inr ⟨hq',rfl⟩
    · exact ⟨q,fun h => (hg h).elim⟩
  choose u hu using h
  exact ⟨u,fun g hg i => hu g i hg⟩

omit [Preorder P] in
theorem ReadsList.entry {hb : b < T.endPt} (h : ReadsList worlds hb q z u)
    (hg : g ∈ T.worlds) (fix : T.proj b q = q) (hq : q ∈ g) (i : Set.Iio τ) :
    pair i.val.toZFSet (C.code (u g i)) ∈ val (worlds.atCut b hb g hg).generic.G z := by
  have hq' := ((worlds.atCut b hb g hg).generic.gate q).mpr ⟨fix,hq⟩
  rcases (h _ hg i _).mpr rfl with ⟨_,h⟩|⟨k,_⟩
  · exact h
  · exact (k hq').elim

theorem list_decides (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (fix : T.proj b q = q) (hi : τ.toZFSet ∈ D) (hz : z ∈ D)
    (read : ReadsList worlds hb q z u) (hg : g ∈ T.worlds) (hq : q ∈ g) (i : Set.Iio τ) :
    ∃ s, T.proj b s ∈ g ∧ ∀ v ∈ T.worlds, T.proj b s ∈ v → u v i = u g i := by
  let v := worlds.atCut b hb g hg
  have hq' := (v.generic.gate _).mpr ⟨fix,hq⟩
  have hv := reading_mem d (d.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property))
    (d.trans _ C.known (a.contains (u g i))) (d.trans _ C.known (a.contains q))
    (d.trans _ C.known (a.contains q)) (filterName_mem d (a.earlier_mem d hb)) hz
  have test := (read_filter v.row.model (w.evaluated _ hb _ hg)
    (fun _ h => (prefixGeneric w hb hg).cond _ h) hq' hv).mpr ((read _ hg i _).mpr rfl)
  obtain ⟨r,hr,fr,force⟩ := singleDecision d w hb hg _ hv test
  obtain ⟨l,hl,lr,lq⟩ := (A.filter _ hg).meet hr hq
  refine ⟨l,(A.filter g hg).up hl (A.proj_le hb.le l),?_⟩
  intro t ht hl'
  have above : ∀ x, T.proj b x = x → l ≤ x → x ∈ t := by
    intro x fx lx
    have h := proj_monotone A hb.le lx
    rw [fx] at h
    exact (A.filter _ ht).up hl' h
  have q' := ((worlds.atCut b hb t ht).generic.gate q).mpr ⟨fix,above _ fix lq⟩
  have h := (prefixForces A d w hb fr _ hv).mp force _ ht (above _ fr lr)
  exact (read _ ht i _).mp ((read_filter (worlds.atCut b hb t ht).row.model
    (w.evaluated _ hb _ ht) (fun _ h => (prefixGeneric w hb ht).cond _ h) q' hv).mp h)

theorem list_named (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (fix : T.proj b q = q) (hi : τ.toZFSet ∈ D) (hz : z ∈ D)
    (read : ReadsList worlds hb q z u) (good : ListCone worlds a hb q τ z) :
    T.NamedList b q u := by
  constructor
  · intro g hg hq i
    rw [fix] at hq
    have h := pair_mem_prod.mp ((good _ hg hq).1.1 (read.entry hg fix hq i))
    exact (residual_iff A a hb hg (worlds.atCut b hb g hg) _).mp h.2
  · intro g hg hq
    rw [fix] at hq
    exact list_decides A d w hb fix hi hz read hg hq

theorem list_descending (A : T.Presentation) (a : Alphabet C)
    (hb : b < T.endPt) (fix : T.proj b q = q)
    (read : ReadsList worlds hb q z u) (good : ListCone worlds a hb q τ z) :
    ∀ g ∈ T.worlds, T.proj b q ∈ g → ∀ i l, i ≤ l → T.sepLE b g (u g l) (u g i) := by
  intro g hg hq i l hil
  rw [fix] at hq
  rcases hil.eq_or_lt with rfl|lt
  · exact fun r hr le => ⟨r,hr,le_rfl,le⟩
  · have mem (j : Set.Iio τ) := (pair_mem_prod.mp ((good _ hg hq).1.1 (read.entry hg fix hq j))).2
    let v := worlds.atCut b hb g hg
    have quot (j : Set.Iio τ) := (residual_iff A a hb hg v _).mp (mem j)
    apply (residualStar_iff A a hb hg v (quot l) (quot i)).mp
    exact (good _ hg hq).2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l.property)
      _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) _ (mem l) _ (mem i) (read.entry hg fix hq l)
      (read.entry hg fix hq i)

def listTable (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (hi : τ.toZFSet ∈ D) (hz : z ∈ D)
    (read : ReadsList worlds hb q z u) (short : ∀ h ∈ C.cuts, b < h → τ < h) :
    ValueTable C b u where
  raw := publish D (a.earlier b) (prefixOrd a b) τ.toZFSet C.poset (C.code q)
    (filterName (a.earlier b)) z
  internal := publish_mem (prefixBase d a hb) hi C.known
    (d.trans _ C.known (a.contains q)) (filterName_mem d (a.earlier_mem d hb)) hz
  length := hi
  shorter := short
  verdict := by
    intro i s p fs
    have il := Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property
    have hq := d.trans _ C.known (a.contains q)
    have hv := reading_mem d (d.trans _ hi il) (d.trans _ C.known (a.contains p))
      (d.trans _ C.known (a.contains s)) hq (filterName_mem d (a.earlier_mem d hb)) hz
    rw [publish_iff (prefixBase d a hb) hi C.known hq il (a.contains p) ((a.earlier_iff hb _).mpr fs),
      prefixForces A d w hb fs _ hv]
    apply forall_congr'
    intro g
    apply forall_congr'
    intro hg
    apply forall_congr'
    intro hs
    let v := worlds.atCut b hb g hg
    exact (read_filter v.row.model (w.evaluated _ hb _ hg)
      (fun _ h => (prefixGeneric w hb hg).cond _ h) ((v.generic.gate s).mpr ⟨fs,hs⟩) hv).trans
        (read _ hg i p)

end

end
end CanonicalContinuum.Flat.Shift
