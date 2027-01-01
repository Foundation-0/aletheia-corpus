import UniversalDet.IterationRowGeneric

/-! Recovering the exact successor filter. If a row of a
representative lies in the projected filter, every member of the full
filter has an extension compatible with that representative through
the successor cut. The full filter then decides the ground cone. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code Order
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E B G H K Q W : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P} {v : PrefixWorld C b g} {p : P}

theorem through_next (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (hp : p ∈ T.quotient b (Alphabet.fromWorld (C := C) G)) (fix : T.proj (b+1) p = p)
    (hit : ∃ q ∈ Alphabet.fromWorld (C := C) G,
      T.entries p b (Alphabet.fromWorld (C := C) G) ⊆ T.entries q b (Alphabet.fromWorld (C := C) G)) :
    C.code p ∈ G := by
  obtain ⟨q,hq,incl⟩ := hit
  have full : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      relates (v (some 0)) (v none) (v (some 1))) := by unfold relates; firstOrder
  have hm := e.sep d C.known ![a.relation,C.code p] (by
    intro j; fin_cases j; exact full.order.order; exact full.point (a.contains _))
  obtain ⟨x,hx,l⟩ := full.meet gen hm (by
    intro z hz
    obtain ⟨s,rfl⟩ := C.range _ (gen.cond _ hz)
    have hs : s ∈ Alphabet.fromWorld (C := C) G := hz
    obtain ⟨t,ht,ts,tq⟩ := (A.filter _ hg).meet hs hq
    obtain ⟨u,ut,up⟩ := row_compatible A d tokens hb hg (residual_member A hb hg ht)
      hp (incl.trans (entries_mono A hb hg ht tq))
    rw [fix] at up
    exact ⟨_,mem_sep.mpr ⟨a.contains u,(a.relates_code _ _).mpr up⟩,
      (a.relates_code _ _).mpr (ut.trans ts)⟩)
  exact gen.upward _ hx _ (a.contains _) (mem_sep.mp l).2

def readBack (B Q H K : Z) := (B ∩ Q).sep fun p => ∃ y ∈ H, pair p y ∈ K

theorem readBack_mem (m : ModelsZF W) (hb : B ∈ W) (hq : Q ∈ W)
    (hh : H ∈ W) (hk : K ∈ W) : readBack B Q H K ∈ W := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1)) := by firstOrder
  exact e.sep m (m.intersection hb hq) ![H,K] (by intro i; fin_cases i; exact hh; exact hk)

theorem readBack_eq (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (h : ColumnAt (worlds.atCut b hb _ hg) δ)
    (k : RepresentsRow a (worlds.atCut b hb _ hg) δ K)
    (fix : ∀ p, C.code p ∈ B ↔ T.proj (b+1) p = p) :
    let v := worlds.atCut b hb _ hg
    readBack B (residual a b v.generic.G) (projectFilter G (alphabetAt v δ) K) K = G ∩ B := by
  intro v
  have mem := residual_iff A a hb hg v
  have hit := fun Y => projectFilter_iff (Y := Y) A hb gen hg rfl h k
  ext x
  rw [readBack,mem_sep,mem_inter,mem_inter]
  constructor
  · rintro ⟨⟨hb',hx⟩,y,hy,he⟩
    obtain ⟨p,rfl⟩ := C.range _ (mem_sep.mp hx).1
    obtain ⟨hy',q,hq,e⟩ := (hit y).mp hy
    have hp := (mem _).mp hx
    rw [(k.read _ hp _ hy').mp he] at e
    exact ⟨through_next A d tokens hb gen hg hp ((fix _).mp hb') ⟨q,hq,e⟩,hb'⟩
  · rintro ⟨hx,hb'⟩
    obtain ⟨p,rfl⟩ := C.range _ (gen.cond _ hx)
    have hp : p ∈ Alphabet.fromWorld (C := C) G := hx
    have pq := residual_member A hb hg hp
    obtain ⟨y,hy,he⟩ := k.total p pq
    exact ⟨⟨hb',(mem _).mpr pq⟩,y,(hit _).mpr ⟨hy,p,hp,he.subset⟩,(k.read _ pq _ hy).mpr he⟩

theorem projectFilter_next (A : T.Presentation) (hb : b < T.endPt)
    (gen : GenericOver a D G) (hg : g ∈ T.worlds) (link : g = Alphabet.fromWorld (C := C) G)
    (k : RepresentsRow a v δ K) (fix : ∀ p, C.code p ∈ B ↔ T.proj (b+1) p = p) :
    projectFilter G (alphabetAt v δ) K = projectFilter (G ∩ B) (alphabetAt v δ) K := by
  subst g
  have hk : b+1 ≤ T.endPt := succ_le_iff.mpr hb
  ext x
  rw [projectFilter,projectFilter,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,hz,r,hr,e,l⟩
    obtain ⟨p,rfl⟩ := C.range _ (gen.cond _ hz)
    have hp : p ∈ Alphabet.fromWorld (C := C) G := hz
    have hq := (A.filter _ hg).up hp (A.proj_le hk p)
    refine ⟨C.code (T.proj (b+1) p),mem_inter.mpr ⟨hq,(fix _).mpr (proj_proj A le_rfl hk p)⟩,
      r,hr,(k.read _ (residual_member A hb hg hq) _ hr).mpr ?_,l⟩
    rw [proj_entries A hk _ (lt_succ _) _]
    exact (k.read _ (residual_member A hb hg hp) _ hr).mp e
  · exact fun ⟨z,hz,h⟩ => ⟨z,(mem_inter.mp hz).1,h⟩

end
end UniversalDet.Iteration.Frame
