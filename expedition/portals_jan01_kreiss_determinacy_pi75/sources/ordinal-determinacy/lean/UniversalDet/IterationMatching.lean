import UniversalDet.IterationTables
import UniversalDet.IterationTransport

/-! Match the prefix extensions of two generics using the computed
permutation of the actual prefix order. -/
namespace UniversalDet.Iteration
open ZFSet Search.Code
noncomputable section

def transposeGraph (P A : Z) : Z := filterPairs (prod P P) fun x y => pair y x ∈ A

variable {P A R M : Z}

theorem transpose_mem (m : ModelsZF M) (hp : P ∈ M) (ha : A ∈ M) :
    transposeGraph P A ∈ M :=
  m.filter (m.product hp hp) _ (fun _ : Fin 1 => A) (fun _ => ha)
    (.link none (some none) (some (some (some 0))))
    (fun _ _ _ _ _ _ => Form.sat_link m.trans _ _ _ _ _ ha)

theorem Permutes.transposed (a : Permutes P R ∅ A) :
    Permutes P R ∅ (transposeGraph P A) := by
  have eq : ∀ x y, pair x y ∈ transposeGraph P A ↔ pair y x ∈ A := by
    intro x y
    rw [transposeGraph,pair_filterPairs,pair_mem_prod]
    exact and_iff_right_of_imp fun h => (pair_mem_prod.mp (a.func.1 h)).symm
  constructor
  · refine ⟨by unfold transposeGraph filterPairs; exact sep_subset,?_⟩
    intro x hx
    obtain ⟨y,hy,hyx⟩ := a.onto _ hx
    refine ⟨_,(eq _ _).mpr hyx,?_⟩
    intro z hz
    have h := (eq _ _).mp hz
    exact a.one _ (pair_mem_prod.mp (a.func.1 h)).1 _ hy _ hx h hyx
  · intro y hy
    obtain ⟨x,h,_⟩ := a.func.2 _ hy
    exact ⟨_,(pair_mem_prod.mp (a.func.1 h)).2,(eq _ _).mpr h⟩
  · intro x _ y _ z _ hx hy
    exact isFunc_unique a.func ((eq _ _).mp hx) ((eq _ _).mp hy)
  · intro x hx y hy u hu v hv h h'
    exact (a.respects _ hu _ hv _ hx _ hy ((eq _ _).mp h) ((eq _ _).mp h')).symm
  · exact fun _ h => (notMem_empty _ h).elim

theorem Permutes.pull_transpose (_a : Permutes P R ∅ A) {G : Z} (hg : G ⊆ P) :
    pull P (transposeGraph P A) G = push P A G := by
  ext x
  rw [pull,push,mem_sep,mem_sep]
  apply and_congr_right
  intro hx
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  rw [transposeGraph,pair_filterPairs,pair_mem_prod,and_iff_right ⟨hx,hg hy⟩]

theorem Permutes.pull_push (a : Permutes P R ∅ A) {G : Z} (hg : G ⊆ P) :
    pull P A (push P A G) = G := by
  ext x
  constructor
  · intro h
    obtain ⟨hx,y,hy,hxy⟩ := mem_sep.mp h
    obtain ⟨hy',z,hz,hzy⟩ := mem_sep.mp hy
    rwa [a.one _ hx _ (hg hz) _ hy' hxy hzy]
  · intro hx
    obtain ⟨y,hxy,_⟩ := a.func.2 _ (hg hx)
    have hy := (pair_mem_prod.mp (a.func.1 hxy)).2
    exact mem_sep.mpr ⟨hg hx,y,mem_sep.mpr ⟨hy,x,hx,hxy⟩,hxy⟩

namespace Frame
variable {Q : Type*} [Preorder Q] {T : Frame Ord Q Z Z} {D E : Z} {C : Coding D T}
    {a : Alphabet C} {i : Ord} {p q : Q} {b : Ord} {L : Action Q} {Y : Z}
    {worlds : Tower C}

/-- Data of all prefix generics, as available by projection. The row
forcing is a function of the intermediate model and the cut. -/
structure Realized (E : Z) (a : Alphabet C) (worlds : Tower C) : Prop where
  exterior : ModelsZF E
  contains : D ⊆ E
  generic : ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
    MeetsGround E (fun x => x ∈ a.earlier i) (relates a.relation)
      (worlds.atCut i hi g hg).generic.G
  through : ∀ i, ∀ hi : i < T.endPt, ∀ G,
    MeetsGround E (fun x => x ∈ a.earlier i) (relates a.relation) G →
      ∃ g, ∃ hg : g ∈ T.worlds, (worlds.atCut i hi g hg).generic.G = G
  evaluated : ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
    Evaluates D (worlds.atCut i hi g hg).row.W (worlds.atCut i hi g hg).generic.G
  kind : ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds, ∀ h, ∀ hh : h ∈ T.worlds,
    (worlds.atCut i hi g hg).row.W = (worlds.atCut i hi h hh).row.W →
      T.allowed i g = T.allowed i h ∧ T.small i g = T.small i h

theorem coded_pair (pres : T.Presentation) (a : Alphabet C) (hi : i < T.endPt)
    (rule : ∀ s t, L i s t ↔ T.MatchesAt L b p q i s t)
    (enc : ∀ s t, pair (C.code s) (C.code t) ∈ Y ↔ L i s t)
    (ch : T.Change L i) {g h : Set Q} {W₁ W₂ : Z}
    (fg : FilterCode C W₁ i g) (fh : FilterCode C W₂ i h) :
    T.Paired L i g h ↔ fg.G =
      pull (a.earlier i) (Y ∩ prod (a.earlier i) (a.earlier i)) fh.G := by
  let B := a.earlier i
  let U := Y ∩ prod B B
  have perm := change_perm pres a hi ch rule enc
  have edge (s t : Q) (hst : L i s t) : pair (C.code (T.proj i s)) (C.code (T.proj i t)) ∈ U :=
    mem_inter.mpr ⟨(enc _ _).mpr (cut_invariant pres hi.le rule hst),pair_mem_prod.mpr
      ⟨(a.earlier_iff hi _).mpr (proj_proj pres le_rfl hi.le _),
        (a.earlier_iff hi _).mpr (proj_proj pres le_rfl hi.le _)⟩⟩
  constructor
  · intro paired
    ext x
    constructor
    · intro hx
      obtain ⟨s,rfl⟩ := C.range _ (fg.sub hx)
      obtain ⟨hs,hsg⟩ := (fg.gate _).mp hx
      obtain ⟨t,hst⟩ := ch.forward s
      have h := edge s t hst
      rw [hs] at h
      exact mem_sep.mpr ⟨(a.earlier_iff hi _).mpr hs,_,
        (fh.gate _).mpr ⟨proj_proj pres le_rfl hi.le t,
          (paired _ _ hst).mp (hs.symm ▸ hsg)⟩,h⟩
    · intro hx
      obtain ⟨hX,y,hy,hxy⟩ := mem_sep.mp hx
      obtain ⟨s,rfl⟩ := C.range _ (mem_sep.mp hX).1
      obtain ⟨t,rfl⟩ := C.range _ (fh.sub hy)
      have hst := (enc _ _).mp (mem_inter.mp hxy).1
      have hs := (a.earlier_iff hi _).mp hX
      obtain ⟨ht,htg⟩ := (fh.gate _).mp hy
      have hsg := (paired _ _ hst).mpr (ht.symm ▸ htg)
      exact (fg.gate _).mpr ⟨hs,hs ▸ hsg⟩
  · intro he s t hst
    have h := edge _ _ hst
    have fixS := proj_proj pres le_rfl hi.le s
    have fixT := proj_proj pres le_rfl hi.le t
    have e : C.code (T.proj i s) ∈ fg.G ↔ T.proj i s ∈ g :=
      (fg.gate _).trans (and_iff_right fixS)
    rw [← e,he,pull,mem_sep]
    constructor
    · rintro ⟨_,y,hy,hxy⟩
      have e := isFunc_unique perm.func hxy h
      exact ((fh.gate _).mp (e ▸ hy)).2
    · intro ht
      exact ⟨(a.earlier_iff hi _).mpr fixS,_,(fh.gate _).mpr ⟨fixT,ht⟩,h⟩

theorem match_worlds (pres : T.Presentation) (d : ModelsZF D)
    (w : Realized E a worlds) (hi : i < T.endPt) (ch : T.Change L i)
    (rule : ∀ s t, L i s t ↔ T.MatchesAt L b p q i s t)
    (hy : Y ∈ D) (enc : ∀ s t, pair (C.code s) (C.code t) ∈ Y ↔ L i s t) :
    T.Complete L i ∧ T.Preserved L i := by
  let B := a.earlier i
  let U := Y ∩ prod B B
  have perm := change_perm pres a hi ch rule enc
  have hb := a.earlier_mem d hi
  have hu : U ∈ D := d.intersection hy (d.product hb hb)
  have ex := w.contains hb
  have exu := w.contains hu
  constructor
  · constructor
    · intro g hg
      have gen := w.generic i hi g hg
      have hg' := perm.transposed.generic w.exterior ex
        (transpose_mem w.exterior ex exu) gen
      have sub : (worlds.atCut i hi g hg).generic.G ⊆ B := fun x h => gen.cond x h
      rw [perm.pull_transpose sub] at hg'
      obtain ⟨h,hh,he⟩ := w.through i hi _ hg'
      refine ⟨h,hh,(coded_pair pres a hi rule enc ch
        (worlds.atCut i hi g hg).generic (worlds.atCut i hi h hh).generic).mpr ?_⟩
      rw [he,perm.pull_push sub]
    · intro h hh
      have gen := perm.generic w.exterior ex exu (w.generic i hi h hh)
      obtain ⟨g,hg,eq⟩ := w.through i hi _ gen
      exact ⟨g,hg,(coded_pair pres a hi rule enc ch
        (worlds.atCut i hi g hg).generic (worlds.atCut i hi h hh).generic).mpr eq⟩
  · intro g hg h hh pair
    let sg := worlds.atCut i hi g hg
    let sh := worlds.atCut i hi h hh
    have eq := (coded_pair pres a hi rule enc ch sg.generic sh.generic).mp pair
    have s := w.evaluated i hi g hg
    have mem := sg.generic.internal
    rw [show (worlds.atCut i hi g hg).generic.G = _ from eq] at s
    rw [eq] at mem
    apply w.kind _ hi g hg h hh
    exact (perm.same_extension hb hu (fun _ ht => (w.generic i hi h hh).cond _ ht)
      (w.evaluated i hi h hh) s sh.row.model sg.row.model sh.extendsGround sg.extendsGround
      sh.generic.internal mem).symm

end Frame
end
end UniversalDet.Iteration
