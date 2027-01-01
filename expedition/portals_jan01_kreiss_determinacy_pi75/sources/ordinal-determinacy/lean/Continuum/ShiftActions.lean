import Continuum.ShiftTransport
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationRawAction and IterationMatching. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {p q s t : P}
  {i k b : Ord} {g h : Set P} {D : Z} {C : Coding D T} {R : Action P}

variable {back : Bool} {v : Plan Ord P Z Z}


theorem valid_raw (r : RawAction C R b p q k back s v)
    (A : T.Presentation) (worlds : Bundle C) (hk : k ≤ T.endPt)
    (full : ∀ i < k, T.Complete R i) (pres : ∀ i < k, T.Preserved R i)
    (hi : i < k) (hh : h ∈ T.worlds) : T.ok i h (eval (v i) h (T.value i h)) := by
  obtain ⟨g,hg,t,ht,pair,rfl⟩ := (full i hi).through back hh
  have tower := fun j hj u hu => (worlds.atCut j hj u hu).row
  have he := hi.trans_le hk
  obtain ⟨eq,eq'⟩ := pres i hi g hg t ht pair
  have hp := global_valid A tower p he hg
  have hq := global_valid A tower q he ht
  have hpre : before back g t ∈ T.worlds := by
    unfold before
    split <;> assumption
  have hs := global_valid A tower s he hpre
  have hav : T.allowed i (after back g t) = T.allowed i g := by
    cases back
    · exact eq.symm
    · rfl
  have hbv : T.allowed i (before back g t) = T.allowed i g := by
    cases back
    · rfl
    · exact eq.symm
  have hsize : T.small i (after back g t) = T.small i (before back g t) := by
    cases back
    · exact eq'.symm
    · exact eq'
  rw [r.value i hi _ hg _ ht pair]
  unfold ok at hs hp hq ⊢
  rw [hav,hsize,rotate_domain]
  rw [hbv] at hs
  rw [← eq] at hq
  unfold rotate
  split
  · exact hs
  · exact ⟨switch_single hs.1,switch_allowed hp.2.1 hq.2.1 hs.2.1,hs.2.2⟩

theorem realize_raw (r : RawAction C R b p q k back s v)
    (A : T.Presentation) (worlds : Bundle C) (hk : k ≤ T.endPt)
    (full : ∀ i < k, T.Complete R i) (pres : ∀ i < k, T.Preserved R i) :
    ∃ t, ∀ i < k, ∀ g ∈ T.worlds, ∀ h ∈ T.worlds, T.Paired R i g h →
      T.entries t i (after back g h) =
        T.rotate b p q i g h (T.entries s i (before back g h)) := by
  have bounded : ∀ j ∈ C.cuts, Bounded v j := by
    intro j hj
    obtain ⟨α,ha,hs⟩ := C.bounded j hj s
    exact ⟨_,ha,fun i hi h => hs i hi (r.support A full (hi.trans_le (C.cutLe _ hj)) h)⟩
  have native := C.formation v r.internal r.typed bounded _ hk
  have valid : T.legal k v := fun _ hi _ hh _ => valid_raw r A worlds hk full pres hi hh
  refine ⟨T.stem k v,?_⟩
  intro i hi g hg h hh pair
  have hw : after back g h ∈ T.worlds := by
    unfold after
    split <;> assumption
  rw [entries,A.decode hk native valid i hi,
    T.normal_eval A hk native hi hw (valid_raw r A worlds hk full pres hi hw)]
  exact r.value i hi g hg h hh pair

theorem change_of_raw (A : T.Presentation) (worlds : Bundle C) (hk : k ≤ T.endPt)
    (rule : ∀ i ≤ k, ∀ s t, R i s t ↔ T.MatchesAt R b p q i s t)
    (full : ∀ i < k, T.Complete R i) (pres : ∀ i < k, T.Preserved R i)
    (plans : ∀ back s, ∃ v, RawAction C R b p q k back s v) : T.Change R k := by
  have f s t := rule k le_rfl s t
  constructor
  · intro s
    obtain ⟨v,r⟩ := plans false s
    obtain ⟨t,h⟩ := realize_raw r A worlds hk full pres
    exact ⟨t,(f s t).mpr h⟩
  · intro t
    obtain ⟨v,r⟩ := plans true t
    obtain ⟨s,h⟩ := realize_raw r A worlds hk full pres
    refine ⟨s,(f s t).mpr ?_⟩
    intro i hi g hg w hw pair
    have eq : T.entries s i g = T.rotate b p q i g w (T.entries t i w) := h i hi g hg w hw pair
    rw [eq,rotate_twice]
  · intro s t x y h1 h2
    exact ((f s t).mp h1).equivalent ((f x y).mp h2) A hk full
  · intro s t x y h1 h2
    have u := (f s t).mp h1
    exact u.order ((f x y).mp h2) A hk full
      (fun i hi => (rule i hi.le s t).mpr (u.lower hi.le))

end
section
variable {Q : Type*} [Preorder Q] {T : Frame Ord Q Z Z} {D E : Z} {C : Coding D T}
    {a : Alphabet C} {i : Ord} {p q : Q} {b : Ord} {L : Action Q} {Y : Z}
    {worlds : Bundle C}

structure Realized (E : Z) (a : Alphabet C) (worlds : Bundle C) : Prop where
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

end

end
end CanonicalContinuum.Flat.Shift
