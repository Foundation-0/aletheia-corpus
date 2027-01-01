import UniversalDet.IterationLedger

/-! From raw transformed labels to conditions at arbitrary cuts.
Support is inferred from evaluation through a condition appearing
in the label, with no external regularity assumption. -/
namespace UniversalDet.Iteration.Frame
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {p q s t : P}
  {i k b : Ord} {g h : Set P} {D : Z} {C : Coding D T} {R : Action P}

def before (back : Bool) (g h : Set P) := if back then h else g
def after (back : Bool) (g h : Set P) := if back then g else h

/-- The coordinate forcing depends just on the prefix extension,
which is unchanged under a prefix automorphism. -/
def Preserved (T : Frame Ord P Z Z) (R : Action P) (i : Ord) : Prop :=
  ∀ g ∈ T.worlds, ∀ h ∈ T.worlds, T.Paired R i g h →
    T.allowed i g = T.allowed i h ∧ T.small i g = T.small i h

structure RawAction (C : Coding D T) (R : Action P) (b : Ord) (p q : P)
    (k : Ord) (back : Bool) (s : P) (v : Plan Ord P Z Z) : Prop where
  internal : C.ground v
  typed : T.Typed v
  beyond : ∀ i, k ≤ i → i < T.endPt → v i = ∅
  value : ∀ i < k, ∀ g ∈ T.worlds, ∀ h ∈ T.worlds, T.Paired R i g h →
    eval (v i) (after back g h) (T.value i (after back g h)) =
      T.rotate b p q i g h (T.entries s i (before back g h))

omit [Preorder P] in
theorem Complete.through (e : T.Complete R i) (back : Bool) (hh : h ∈ T.worlds) :
    ∃ g₁ ∈ T.worlds, ∃ g₂ ∈ T.worlds, T.Paired R i g₁ g₂ ∧ h = after back g₁ g₂ := by
  cases back
  · obtain ⟨x,hx,h⟩ := e.right h hh
    exact ⟨_,hx,_,hh,h,rfl⟩
  · obtain ⟨x,hx,h⟩ := e.left h hh
    exact ⟨_,hh,_,hx,h,rfl⟩

variable {back : Bool} {v : Plan Ord P Z Z}

theorem RawAction.support (r : RawAction C R b p q k back s v)
    (A : T.Presentation) (full : ∀ i < k, T.Complete R i) (hi : i < T.endPt)
    (nonempty : (v i).Nonempty) : (T.read s i).Nonempty := by
  have dik : i < k := by
    by_contra h
    rw [r.beyond i (le_of_not_gt h) hi] at nonempty
    obtain ⟨_,he⟩ := nonempty
    exact he
  obtain ⟨⟨u,x,y⟩,hu⟩ := nonempty
  obtain ⟨w,hw,huw⟩ := A.through u
  obtain ⟨g,hg,h,hh,pair,rfl⟩ := (full i dik).through back hw
  have hx : x ∈ domain (eval (v i) (after back g h) (T.value i (after back g h))) :=
    ⟨_,u,huw,y,hu,rfl⟩
  rw [r.value i dik g hg h hh pair,rotate_domain] at hx
  obtain ⟨_,a,_,l,he,_⟩ := hx
  exact ⟨(a,x,l),he⟩

theorem RawAction.valid (r : RawAction C R b p q k back s v)
    (A : T.Presentation) (worlds : Tower C) (hk : k ≤ T.endPt)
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

theorem RawAction.realize (r : RawAction C R b p q k back s v)
    (A : T.Presentation) (worlds : Tower C) (hk : k ≤ T.endPt)
    (full : ∀ i < k, T.Complete R i) (pres : ∀ i < k, T.Preserved R i) :
    ∃ t, ∀ i < k, ∀ g ∈ T.worlds, ∀ h ∈ T.worlds, T.Paired R i g h →
      T.entries t i (after back g h) =
        T.rotate b p q i g h (T.entries s i (before back g h)) := by
  have bounded : ∀ j ∈ C.cuts, Bounded v j := by
    intro j hj
    obtain ⟨α,ha,hs⟩ := C.bounded j hj s
    exact ⟨_,ha,fun i hi h => hs i hi (r.support A full (hi.trans_le (C.cutLe _ hj)) h)⟩
  have native := C.formation v r.internal r.typed bounded _ hk
  have valid : T.legal k v := fun _ hi _ hh _ => r.valid A worlds hk full pres hi hh
  refine ⟨T.stem k v,?_⟩
  intro i hi g hg h hh pair
  have hw : after back g h ∈ T.worlds := by
    unfold after
    split <;> assumption
  rw [entries,A.decode hk native valid i hi,
    T.normal_eval A hk native hi hw (r.valid A worlds hk full pres hi hw)]
  exact r.value i hi g hg h hh pair

theorem change_of_raw (A : T.Presentation) (worlds : Tower C) (hk : k ≤ T.endPt)
    (rule : ∀ i ≤ k, ∀ s t, R i s t ↔ T.MatchesAt R b p q i s t)
    (full : ∀ i < k, T.Complete R i) (pres : ∀ i < k, T.Preserved R i)
    (plans : ∀ back s, ∃ v, RawAction C R b p q k back s v) : T.Change R k := by
  have f s t := rule k le_rfl s t
  constructor
  · intro s
    obtain ⟨v,r⟩ := plans false s
    obtain ⟨t,h⟩ := r.realize A worlds hk full pres
    exact ⟨t,(f s t).mpr h⟩
  · intro t
    obtain ⟨v,r⟩ := plans true t
    obtain ⟨s,h⟩ := r.realize A worlds hk full pres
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
end UniversalDet.Iteration.Frame
