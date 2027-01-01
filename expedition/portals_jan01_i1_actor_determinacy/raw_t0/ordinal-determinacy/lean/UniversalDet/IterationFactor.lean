import UniversalDet.IterationResidual

/-! The original full generic is a quotient generic over the actual
prefix extension. Only density in that extension is required. The prefix
decision table for a dense set and the splicing lemma provide a ground
set of candidate simultaneous refinements. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section

theorem trace_set {D W B T H F P : Z} (b : Base D B T)
    (h : Generic D B T H) (ev : Evaluates D W H) (hf : F ∈ W) (hp : P ∈ D) :
    ∃ t ∈ D, ∃ J ∈ D, ∀ p ∈ P, p ∈ F ↔ ∃ s ∈ H, Presents J t p s := by
  obtain ⟨z,hz,rfl⟩ := (ev _).mp hf
  obtain ⟨t,ht⟩ := h.nonempty
  have hi := b.order.conditions
  have t' := h.cond _ ht
  have k := b.model.product hi hp
  refine ⟨t,b.point t',_,assertions_mem b hi hp (b.point t') hz k true,?_⟩
  intro p hP
  exact ((assertions_truth (f := prod B P) b h ht hi hp hz t' hP true).trans
    (and_iff_right (.inr (pair_mem_prod.mpr ⟨t',hP⟩)))).symm

def common (D B P R t J : Z) : Z :=
  P.sep fun q => ∃ p ∈ P, ∃ s ∈ B, ∃ e ∈ D, e = pair t p ∧ pair e s ∈ J ∧
    relates R q p ∧ relates R q s

theorem common_mem {D B P R t J : Z} (b : Base D P R)
    (hb : B ∈ D) (ht : t ∈ D) (hj : J ∈ D) : common D B P R t J ∈ D := by
  let v := ![B,P,R,t,J]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact hb
    · exact b.order.conditions
    · exact b.order.order
    · exact ht
    · exact hj
  have e : Expressible (fun W (r : Option (Fin 5) → Z) =>
      ∃ p ∈ r (some 1), ∃ s ∈ r (some 0), ∃ h ∈ W, h = pair (r (some 3)) p ∧
        pair h s ∈ r (some 4) ∧ relates (r (some 2)) (r none) p ∧
        relates (r (some 2)) (r none) s) := by
    unfold relates
    firstOrder
  exact e.sep b.model b.order.conditions v hv

namespace Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G : Z}
    {C : Coding D T} {p q s : P} {b : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P}

theorem residual_merge (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (hb : b < T.endPt) (hg : g ∈ T.worlds)
    (hp : p ∈ T.quotient b g) (hs : s ∈ g) (fix : T.proj b s = s) :
    ∃ r : P, r ≤ p ∧ r ≤ s := by
  obtain ⟨t,_,tp,ts⟩ := (A.filter g hg).meet (show T.proj b p ∈ g from hp) hs
  obtain ⟨r,rp,h,_⟩ := paste A (C.spliceNative A (fun _ hi => splice_ground d a hi)) hb.le tp
  have u := proj_monotone A hb.le ts
  rw [fix] at u
  exact ⟨r,rp,(A.proj_le hb.le r).trans ((h b le_rfl).le.trans u)⟩

theorem filter_prefix_eq (a : Alphabet C) (hb : b < T.endPt)
    (f : FilterCode C E b (Alphabet.fromWorld (C := C) G)) : f.G = G ∩ a.earlier b := by
  ext x
  rw [mem_inter]
  by_cases hx : x ∈ C.poset
  · obtain ⟨s,rfl⟩ := C.range _ hx
    rw [f.gate,a.earlier_iff hb]
    exact and_comm
  · exact iff_of_false (fun h => hx (f.sub h)) (fun h => hx (mem_sep.mp h.2).1)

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

end Frame
end
end UniversalDet.Iteration
