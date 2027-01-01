import UniversalDet.IterationSwitch

/-! Coherent coordinate changes. The relation at k compares prefixes
of whole conditions, so the same proof works at a limit. Names may
evaluate differently on different earlier generics. -/
namespace UniversalDet.Iteration.Frame
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {p q s t s' t' : P}
  {i k b : Ord} {g h : Set P}

abbrev Action (P : Type*) := Ord → P → P → Prop

def Paired (T : Frame Ord P Z Z) (R : Action P) (i : Ord) (g h : Set P) : Prop :=
  ∀ u v, R i u v → (T.proj i u ∈ g ↔ T.proj i v ∈ h)

structure Change (T : Frame Ord P Z Z) (R : Action P) (k : Ord) : Prop where
  forward : ∀ s, ∃ t, R k s t
  backward : ∀ t, ∃ s, R k s t
  equivalent : ∀ s t s' t', R k s t → R k s' t' →
    (T.proj k s = T.proj k s' ↔ T.proj k t = T.proj k t')
  order : ∀ s t s' t', R k s t → R k s' t' →
    (T.proj k s ≤ T.proj k s' ↔ T.proj k t ≤ T.proj k t')

structure Complete (T : Frame Ord P Z Z) (R : Action P) (i : Ord) : Prop where
  left : ∀ g ∈ T.worlds, ∃ h ∈ T.worlds, T.Paired R i g h
  right : ∀ h ∈ T.worlds, ∃ g ∈ T.worlds, T.Paired R i g h

def rotate (T : Frame Ord P Z Z) (b : Ord) (p q : P) (i : Ord) (g h : Set P)
    (C : Graph Z Z) : Graph Z Z :=
  if i < b then C else switches (T.entries p i g) (T.entries q i h) C

omit [Preorder P] in
theorem rotate_twice {C : Graph Z Z} :
    T.rotate b p q i g h (T.rotate b p q i g h C) = C := by
  unfold rotate
  split
  · rfl
  · exact switch_twice

omit [Preorder P] in
theorem rotate_inj {C D : Graph Z Z} :
    T.rotate b p q i g h C = T.rotate b p q i g h D ↔ C = D :=
  ⟨fun he => by
    have e := congrArg (T.rotate b p q i g h) he
    rwa [rotate_twice,rotate_twice] at e,fun he => congrArg _ he⟩

omit [Preorder P] in
theorem rotate_order {C D : Graph Z Z} :
    T.rotate b p q i g h C ⊆ T.rotate b p q i g h D ↔ C ⊆ D := by
  unfold rotate
  split
  · exact Iff.rfl
  · exact switch_sub

omit [Preorder P] in
theorem rotate_domain {C : Graph Z Z} :
    domain (T.rotate b p q i g h C) = domain C := by
  unfold rotate
  split
  · rfl
  · exact switch_domain

def Carries (T : Frame Ord P Z Z) (R : Action P) (b : Ord) (p q : P) (i : Ord)
    (s t : P) : Prop :=
  ∀ g ∈ T.worlds, ∀ h ∈ T.worlds, T.Paired R i g h →
    T.entries t i h = T.rotate b p q i g h (T.entries s i g)

def MatchesAt (T : Frame Ord P Z Z) (R : Action P) (b : Ord) (p q : P)
    (k : Ord) (s t : P) : Prop :=
  ∀ i < k, T.Carries R b p q i s t

variable {R : Action P}

omit [Preorder P] in
theorem MatchesAt.lower (r : T.MatchesAt R b p q k s t) (h : i ≤ k) :
    T.MatchesAt R b p q i s t :=
  fun j hj => r j (hj.trans_le h)

theorem proj_read (A : T.Presentation) (hk : k ≤ T.endPt) (s : P) (hi : i < k) :
    T.read (T.proj k s) i = T.read s i :=
  (A.decode hk (A.readNative hk s)
    (fun n hn => A.readLegal s n (hn.trans_le hk)) i hi).trans
    (A.readNormal s i (hi.trans_le hk))

theorem proj_entries (A : T.Presentation) (hk : k ≤ T.endPt)
    (s : P) (hi : i < k) (g : Set P) :
    T.entries (T.proj k s) i g = T.entries s i g := by
  unfold entries
  rw [proj_read A hk s hi]

theorem prefix_eq (A : T.Presentation) (hk : k ≤ T.endPt) (s t : P) :
    T.proj k s = T.proj k t ↔
      ∀ i < k, ∀ g ∈ T.worlds, T.entries s i g = T.entries t i g := by
  constructor
  · intro eq i hi g _
    rw [← proj_entries A hk s hi,← proj_entries A hk t hi,eq]
  · intro same
    apply A.restrict le_rfl hk
    intro i hi
    exact same_name A (hi.trans_le hk) (same i hi)

theorem prefix_le (A : T.Presentation) (hk : k ≤ T.endPt) (s t : P) :
    T.proj k s ≤ T.proj k t ↔
      ∀ i < k, ∀ g ∈ T.worlds, T.proj i s ∈ g → T.entries t i g ⊆ T.entries s i g := by
  have e : T.proj k s ≤ T.proj k t ↔ s ≤ T.proj k t :=
    ⟨fun h => (A.proj_le hk s).trans h,fun h => A.mono le_rfl hk h⟩
  exact e.trans (concrete_order A hk s t)

theorem MatchesAt.equivalent (u : T.MatchesAt R b p q k s t)
    (v : T.MatchesAt R b p q k s' t') (A : T.Presentation) (hk : k ≤ T.endPt)
    (full : ∀ i < k, T.Complete R i) :
    T.proj k s = T.proj k s' ↔ T.proj k t = T.proj k t' := by
  rw [prefix_eq A hk,prefix_eq A hk]
  constructor
  · intro h i hi y hy
    obtain ⟨x,hx,pair⟩ := (full i hi).right y hy
    rw [u i hi x hx y hy pair,v i hi x hx y hy pair,h i hi x hx]
  · intro h i hi x hx
    obtain ⟨y,hy,pair⟩ := (full i hi).left x hx
    apply (rotate_inj (T := T) (p := p) (q := q) (b := b) (i := i) (g := x) (h := y)).mp
    rw [← u i hi x hx y hy pair,← v i hi x hx y hy pair,h i hi y hy]

theorem MatchesAt.order (u : T.MatchesAt R b p q k s t)
    (v : T.MatchesAt R b p q k s' t') (A : T.Presentation) (hk : k ≤ T.endPt)
    (full : ∀ i < k, T.Complete R i) (prev : ∀ i < k, R i s t) :
    T.proj k s ≤ T.proj k s' ↔ T.proj k t ≤ T.proj k t' := by
  rw [prefix_le A hk,prefix_le A hk]
  constructor
  · intro h i hi y hy mem
    obtain ⟨x,hx,pair⟩ := (full i hi).right y hy
    rw [u i hi x hx y hy pair,v i hi x hx y hy pair,rotate_order]
    exact h i hi x hx ((pair _ _ (prev _ hi)).mpr mem)
  · intro h i hi x hx mem
    obtain ⟨y,hy,pair⟩ := (full i hi).left x hx
    have sub := h i hi y hy ((pair _ _ (prev _ hi)).mp mem)
    rwa [u i hi x hx y hy pair,v i hi x hx y hy pair,rotate_order] at sub

theorem MatchesAt.proj (u : T.MatchesAt R b p q k s t) (A : T.Presentation)
    (hk : k ≤ T.endPt) : T.MatchesAt R b p q k (T.proj k s) (T.proj k t) := by
  intro i hi g hg h hh he
  rw [proj_entries A hk _ hi,proj_entries A hk _ hi]
  exact u i hi g hg h hh he

theorem MatchesAt.agrees (u : T.MatchesAt R b p q k p t) (A : T.Presentation)
    (hk : k ≤ T.endPt)
    (tower : ∀ j, j < T.endPt → ∀ w, w ∈ T.worlds → Row (T.small j w))
    (full : ∀ i < k, T.Complete R i) (hbi : b ≤ i) (hi : i < k)
    (hh : h ∈ T.worlds) : Agree (T.entries t i h) (T.entries q i h) := by
  obtain ⟨x,hx,pair⟩ := (full i hi).right h hh
  rw [u i hi x hx h hh pair,rotate,ite_eq_right (not_lt_of_ge hbi)]
  exact switch_agree (global_valid A tower p (hi.trans_le hk) hx).1
    (global_valid A tower q (hi.trans_le hk) hh).1

/-- If every prior cut computes the action by the transport rule,
the entire b-prefix is fixed pointwise. -/
theorem trivial_before (A : T.Presentation) (hk : k ≤ T.endPt)
    (rule : ∀ i ≤ k, ∀ s t, R i s t ↔ T.MatchesAt R b p q i s t) :
    ∀ i ≤ k, i ≤ b → ∀ s t, R i s t → T.proj i s = T.proj i t := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi hib s t he
    apply (prefix_eq A (hi.trans hk) s t).mpr
    intro j hj g hg
    have pair : T.Paired R j g g := by
      intro x y hxy
      rw [ih j hj (hj.le.trans hi) (hj.le.trans hib) _ _ hxy]
    have eq := (rule i hi s t).mp he j hj g hg g hg pair
    rw [rotate,ite_eq_left (hj.trans_le hib)] at eq
    exact eq.symm

end
end UniversalDet.Iteration.Frame
