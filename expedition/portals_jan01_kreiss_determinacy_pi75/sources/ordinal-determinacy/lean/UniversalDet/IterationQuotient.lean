import UniversalDet.IterationUnion

/-!
Quotients of the bounded iteration. A long list of ground representatives
in the prefix extension need only descend in the separative preorder. The
proof uses a conflict decided at a single coordinate, pastes a strengthened
prefix before the later representative, and obtains a contradiction from
the definition of the separative order in the actual quotient.
-/

namespace UniversalDet.Iteration.Frame

universe i p x y
variable {I : Type i} {P : Type p} {X : Type x} {Y : Type y}
  [LinearOrder I] [Preorder P] (T : Frame I P X Y)

def splice (b : I) (s p : P) : Plan I P X Y :=
  fun j => if j < b then T.read s j else T.read p j

def quotient (b : I) (g : Set P) : Set P := {p | T.proj b p ∈ g}

def sepLE (b : I) (g : Set P) (p q : P) : Prop :=
  ∀ r ∈ T.quotient b g, r ≤ p → ∃ v ∈ T.quotient b g, v ≤ r ∧ v ≤ q

/-- The syntactic splicing obligation. Legality is proved below. -/
def SpliceNative : Prop :=
  ∀ j ≤ T.endPt, ∀ s p : P, ∀ i ≤ T.endPt, T.native i (T.splice j s p)

/-- Only the prefix truth lemma for an inequality of values is needed.
It is applied to names which may have different values in different worlds. -/
def DecidesNe : Prop :=
  ∀ j < T.endPt, ∀ g ∈ T.worlds, ∀ x : X, ∀ v w : Y,
    (x,v) ∈ T.tokens j → (x,w) ∈ T.tokens j → T.value j g v ≠ T.value j g w →
    ∃ d ∈ g, T.proj j d = d ∧ ∀ h ∈ T.worlds, d ∈ h → T.value j h v ≠ T.value j h w

variable {T} (A : T.Presentation)
include A

theorem proj_proj {i j : I} (hij : i ≤ j) (hj : j ≤ T.endPt) (p : P) :
    T.proj i (T.proj j p) = T.proj i p :=
  A.restrictNormal hij hj (A.readNative hj p)
    (fun k hk => A.readLegal p k (hk.trans_le hj))

theorem proj_below {i j : I} (hij : i ≤ j) (hj : j ≤ T.endPt) (p : P) :
    T.proj j p ≤ T.proj i p :=
  A.mono hij hj (A.proj_le (hij.trans hj) p)

theorem proj_monotone {k : I} (hk : k ≤ T.endPt) {p q : P} (h : p ≤ q) :
    T.proj k p ≤ T.proj k q :=
  A.mono le_rfl hk (h.trans (A.proj_le hk q))

theorem splice_refines {j k : I} {s p : P} (hj : j ≤ T.endPt) (hk : k ≤ T.endPt)
    (hs : s ≤ T.proj j p) (hn : T.native k (T.splice j s p)) (hl : T.legal k (T.splice j s p)) :
    T.stem k (T.splice j s p) ≤ T.proj k p := by
  apply (concrete_order A hk _ _).mpr
  intro i hi g hg hr
  have hr' : T.stem i (T.splice j s p) ∈ g := by
    change T.proj i (T.stem k (T.splice j s p)) ∈ g at hr
    rwa [A.restrictNormal hi.le hk hn hl] at hr
  rw [A.decode hk hn hl i hi,splice]
  by_cases h : i < j
  · have eq : T.stem i (T.splice j s p) = T.proj i s :=
      A.restrict h.le hj (fun a ha => ite_eq_left (ha.trans h))
    rw [eq] at hr'
    rw [ite_eq_left h,A.readNormal s i (hi.trans_le hk)]
    exact (concrete_order A hj s p).mp hs i h g hg hr'
  · rw [ite_eq_right h,A.readNormal p i (hi.trans_le hk)]

theorem splice_legal [WellFoundedLT I] (native : T.SpliceNative)
    {j : I} {s p : P} (hj : j ≤ T.endPt) (hs : s ≤ T.proj j p) :
    T.legal T.endPt (T.splice j s p) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi g hg hr
    rw [splice]
    by_cases hij : i < j
    · have eq : T.stem i (T.splice j s p) = T.proj i s :=
        A.restrict hij.le hj (fun a ha => ite_eq_left (ha.trans hij))
      rw [eq] at hr
      rw [ite_eq_left hij]
      exact A.readLegal s i hi g hg hr
    · have prior : T.legal i (T.splice j s p) := fun a ha => ih a ha (ha.trans hi)
      have hle := splice_refines A hj hi.le hs (native j hj s p i hi.le) prior
      rw [ite_eq_right hij]
      exact A.readLegal p i hi g hg ((A.filter _ hg).up hr hle)

/-- Exact concatenation, including agreement at every earlier cut. -/
theorem paste [WellFoundedLT I] (native : T.SpliceNative)
    {j : I} {s p : P} (hj : j ≤ T.endPt) (hs : s ≤ T.proj j p) :
    ∃ t : P, t ≤ p ∧ (∀ i ≤ j, T.proj i t = T.proj i s) ∧
      ∀ i, j ≤ i → i < T.endPt → T.read t i = T.read p i := by
  have hn := native j hj s p _ le_rfl
  have hl := splice_legal A native hj hs
  refine ⟨T.stem T.endPt (T.splice j s p),?_,?_,?_⟩
  · have := splice_refines A hj le_rfl hs hn hl
    rwa [A.last] at this
  · intro i hi
    rw [cut_code A hn hl (hi.trans hj)]
    exact A.restrict hi hj (fun a ha => ite_eq_left (ha.trans_le hi))
  · intro i hi htop
    rw [A.decode le_rfl hn hl i htop,splice,ite_eq_right (not_lt_of_ge hi),A.readNormal p i htop]

theorem entries_mono {j : I} {p q : P} {g : Set P}
    (hj : j < T.endPt) (hg : g ∈ T.worlds) (hp : p ∈ g) (h : p ≤ q) :
    T.entries q j g ⊆ T.entries p j g := by
  have h' : p ≤ T.proj T.endPt q := by rw [A.last]; exact h
  exact (concrete_order A le_rfl p q).mp h' j hj g hg
    ((A.filter _ hg).up hp (A.proj_le hj.le p))

/-- Preserve the *conflict* by a single condition of the prefix. A label
carrying a name need not have the same value in two generics. -/
theorem isolate_conflict {j : I} {p q : P} {g : Set P}
    (truth : T.DecidesNe) (hj : j < T.endPt) (hg : g ∈ T.worlds)
    (hp : T.proj j p ∈ g) (hne : ¬Agree (T.entries p j g) (T.entries q j g)) :
    ∃ s ∈ g, s ≤ T.proj j p ∧
      ∀ t, t ≤ T.proj j s → t ≤ p → t ≤ q → False := by
  unfold Agree at hne
  push Not at hne
  obtain ⟨x,y,z,⟨a,ha,u,hu,hy⟩,⟨b,hb,v,hv,hz⟩,hne⟩ := hne
  have huv : T.value j g u ≠ T.value j g v := by
    change T.value j g u = y at hy
    change T.value j g v = z at hz
    rwa [hy,hz]
  obtain ⟨d,hd,hd0,hd1⟩ := truth j hj g hg x u v
    (A.typed le_rfl (A.readNative le_rfl p) j hj a (x,u) hu).2
    (A.typed le_rfl (A.readNative le_rfl q) j hj b (x,v) hv).2 huv
  obtain ⟨s₁,hs₁,h₁a,h₁b⟩ := (A.filter g hg).meet ha hb
  obtain ⟨s₂,hs₂,h₂₁,h₂d⟩ := (A.filter g hg).meet hs₁ hd
  obtain ⟨s,hs,h₃₂,h₃p⟩ := (A.filter g hg).meet hs₂ hp
  refine ⟨s,hs,h₃p,?_⟩
  intro t ht htp htq
  obtain ⟨w,hw,htw⟩ := A.through t
  have lift : ∀ c, s ≤ c → T.proj j c = c → c ∈ w := by
    intro c hsc hc
    have h := proj_monotone A hj.le hsc
    rw [hc] at h
    exact (A.filter w hw).up htw (ht.trans h)
  have haw := lift a (h₃₂.trans (h₂₁.trans h₁a)) (A.readBound p j hj a (x,u) hu)
  have hbw := lift b (h₃₂.trans (h₂₁.trans h₁b)) (A.readBound q j hj b (x,v) hv)
  have hdw := lift d (h₃₂.trans h₂d) hd0
  have he := (A.readLegal t j hj w hw ((A.filter w hw).up htw (A.proj_le hj.le t))).1
  apply hd1 w hw hdw
  exact he x _ _ (entries_mono A hj hw htw htp ⟨a,haw,u,hu,rfl⟩)
    (entries_mono A hj hw htw htq ⟨b,hbw,v,hv,rfl⟩)

/-- The crucial conflict argument. It does not require p and q themselves
to belong to the j-prefix generic, or a literal descending order. -/
theorem quotient_agree [WellFoundedLT I] (native : T.SpliceNative) (truth : T.DecidesNe)
    {b j : I} {p q : P} {g : Set P} (hb : b ≤ j) (hj : j < T.endPt)
    (hg : g ∈ T.worlds) (hp : T.proj j p ∈ g) (hsep : T.sepLE b g p q) :
    Agree (T.entries p j g) (T.entries q j g) := by
  by_contra hne
  obtain ⟨s,hs,hsp,hbad⟩ := isolate_conflict A truth hj hg hp hne
  obtain ⟨r,hr,he,_⟩ := paste A native hj.le hsp
  have hrq : r ∈ T.quotient b g := by
    change T.proj b r ∈ g
    rw [he b hb]
    exact (A.filter g hg).up hs (A.proj_le (hb.trans hj.le) s)
  obtain ⟨t,_,htr,htq⟩ := hsep r hrq hr
  have hts := htr.trans (A.proj_le hj.le r)
  rw [he j le_rfl] at hts
  exact hbad t hts (htr.trans hr) htq


/-- A merged plan bounds all actual active entries in the quotient.
The same ground condition is usable for every suitable prefix filter,
including a filter not equipped with a chosen extension through the tail. -/
theorem quotient_bound [WellFoundedLT I]
    (native : T.SpliceNative) (truth : T.DecidesNe)
    {b : I} {q : P} {F : Set (P × P)} (hb : b ≤ T.endPt)
    (raw : ∀ j ≤ T.endPt, T.native j (T.merge b q F))
    (base : ∀ s p, (s,p) ∈ F → T.proj b s ≤ T.proj b p)
    (line : ∀ g ∈ T.worlds, T.proj b q ∈ g →
      ∀ p ∈ T.active b F g, ∀ r ∈ T.active b F g, T.sepLE b g p r ∨ T.sepLE b g r p)
    (size : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      T.proj b q ∈ g →
      (∀ p ∈ T.active b F g, domain (T.entries p j g) ∈ T.small j g) →
      (⋃ p ∈ T.active b F g, domain (T.entries p j g)) ∈ T.small j g) :
    ∃ m : P, T.proj b m = T.proj b q ∧
      (∀ j < T.endPt, T.read m j = T.normal j (T.merge b q F j)) ∧
      ∀ g, FilterOn g → T.proj b q ∈ g → m ∈ T.quotient b g ∧
        ∀ p ∈ T.active b F g, T.sepLE b g m p := by
  have prior : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      T.stem j (T.merge b q F) ∈ g → T.legal j (T.merge b q F) → T.proj b q ∈ g := by
    intro j hbj hj g hg hr hl
    apply (A.filter g hg).up hr
    apply (concrete_order A hb _ q).mpr
    intro i hi h hh hmem
    rw [A.decode hj.le (raw j hj.le) hl i (hi.trans_le hbj),merge,ite_eq_left hi,A.readNormal q i (hi.trans_le hb)]
  have hc := merge_legal A hb raw base (by
    intro j hbj hj g hg hr hl hact p hp r hr'
    rcases line g hg (prior j hbj hj g hg hr hl) p hp r hr' with hpr|hrp
    · exact quotient_agree A native truth hbj hj hg (hact p hp) hpr
    · exact (quotient_agree A native truth hbj hj hg (hact r hr') hrp).flip)
    (fun j hbj hj g hg hr hl => size j hbj hj g hg (prior j hbj hj g hg hr hl))
  let m := T.stem T.endPt (T.merge b q F)
  have hm : T.proj b m = T.proj b q :=
    (cut_code A (raw _ le_rfl) hc hb).trans (initial A le_rfl hb)
  refine ⟨m,hm,A.decode le_rfl (raw _ le_rfl) hc,?_⟩
  intro g hg hq
  refine ⟨show T.proj b m ∈ g from hm.symm ▸ hq,?_⟩
  intro p hp v hv hvm
  obtain ⟨s,hs,hsg⟩ := hp
  obtain ⟨w,hw,hwv,hws⟩ := hg.meet (show T.proj b v ∈ g from hv) hsg
  obtain ⟨u,hu,he,_⟩ := paste A native hb hwv
  have hwu : u ≤ T.proj b s := by
    have e := A.proj_le hb u
    rw [he b le_rfl] at e
    exact e.trans (A.mono le_rfl hb hws)
  have hpu := literal A hb le_rfl (raw _ le_rfl) hc hs (base s p hs) (hu.trans hvm) hwu
  rw [A.last] at hpu
  refine ⟨u,?_,hu,hpu⟩
  change T.proj b u ∈ g
  rw [he b le_rfl]
  exact hg.up hw (A.proj_le hb w)


variable {L : Type*}

/-- Individual decisions of a list name. Retain every deciding
condition, so no maximal antichains or simultaneous choices are used. -/
def decisions (T : Frame I P X Y) (b : I) (q : P) (u : Set P → L → P) :
    Set ((L × P) × P) :=
  {e | T.proj b e.1.2 = e.1.2 ∧ e.1.2 ≤ T.proj b q ∧ e.1.2 ≤ T.proj b e.2 ∧
    ∀ g ∈ T.worlds, e.1.2 ∈ g → u g e.1.1 = e.2}

def guards (T : Frame I P X Y) (b : I) (q : P) (u : Set P → L → P) :
    Set (P × P) := {e | ∃ i, ((i,e.1),e.2) ∈ T.decisions b q u}

theorem decisions_unique {b : I} {q s p r : P} {u : Set P → L → P} {i : L}
    (hp : ((i,s),p) ∈ T.decisions b q u) (hr : ((i,s),r) ∈ T.decisions b q u) :
    p = r := by
  obtain ⟨g,hg,hs⟩ := A.through s
  exact (hp.2.2.2 g hg hs).symm.trans (hr.2.2.2 g hg hs)

/-- The prefix truth lemma, specialized to a list of ground
representatives in the quotient below q. -/
structure NamedList (T : Frame I P X Y) (b : I) (q : P) (u : Set P → L → P) : Prop where
  mem : ∀ g ∈ T.worlds, T.proj b q ∈ g → ∀ i, u g i ∈ T.quotient b g
  decides : ∀ g ∈ T.worlds, T.proj b q ∈ g → ∀ i, ∃ s : P, T.proj b s ∈ g ∧
    ∀ w ∈ T.worlds, T.proj b s ∈ w → u w i = u g i

theorem active_iff {b : I} {q p : P} {u : Set P → L → P} (hb : b ≤ T.endPt)
    (names : T.NamedList b q u) {g : Set P} (hg : g ∈ T.worlds) (hq : T.proj b q ∈ g) :
    p ∈ T.active b (T.guards b q u) g ↔ ∃ i, u g i = p := by
  constructor
  · rintro ⟨s,⟨i,hdec⟩,hs⟩
    have he : T.proj b s = s := hdec.1
    rw [he] at hs
    exact ⟨i,hdec.2.2.2 g hg hs⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨r,hr,hdec⟩ := names.decides g hg hq i
    obtain ⟨t,ht,htr,htq⟩ := (A.filter g hg).meet hr hq
    obtain ⟨s,hs,hst,hsp⟩ := (A.filter g hg).meet ht
      (show T.proj b (u g i) ∈ g from names.mem g hg hq i)
    have he := proj_proj A le_rfl hb s
    refine ⟨T.proj b s,⟨i,he,A.mono le_rfl hb (hst.trans htq),
      A.mono le_rfl hb hsp,?_⟩,?_⟩
    · intro w hw hsw
      exact hdec w hw ((A.filter w hw).up hsw (A.mono le_rfl hb (hst.trans htr)))
    · rw [he]
      exact (A.filter g hg).up hs (A.proj_le hb s)

/-- One ground condition simultaneously gives a separative lower
bound in every relevant quotient. The list itself can be new. -/
theorem quotient_sequence [WellFoundedLT I] [LinearOrder L]
    (native : T.SpliceNative) (truth : T.DecidesNe)
    {b : I} {q : P} {u : Set P → L → P} (hb : b ≤ T.endPt)
    (names : T.NamedList b q u)
    (desc : ∀ g ∈ T.worlds, T.proj b q ∈ g → ∀ i l, i ≤ l → T.sepLE b g (u g l) (u g i))
    (raw : ∀ j ≤ T.endPt, T.native j (T.merge b q (T.guards b q u)))
    (size : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds, T.proj b q ∈ g →
      (∀ i, domain (T.entries (u g i) j g) ∈ T.small j g) →
      (⋃ i, domain (T.entries (u g i) j g)) ∈ T.small j g) :
    ∃ m : P, T.proj b m = T.proj b q ∧
      ∀ g ∈ T.worlds, T.proj b q ∈ g → m ∈ T.quotient b g ∧
        ∀ i, T.sepLE b g m (u g i) := by
  have base : ∀ s p : P, (s,p) ∈ T.guards b q u → T.proj b s ≤ T.proj b p := by
    rintro s p ⟨i,hs⟩
    exact A.mono le_rfl hb hs.2.2.1
  have line : ∀ g ∈ T.worlds, T.proj b q ∈ g →
      ∀ p ∈ T.active b (T.guards b q u) g, ∀ r ∈ T.active b (T.guards b q u) g,
      T.sepLE b g p r ∨ T.sepLE b g r p := by
    intro g hg hq p hp r hr
    obtain ⟨i,rfl⟩ := (active_iff A hb names hg hq).mp hp
    obtain ⟨l,rfl⟩ := (active_iff A hb names hg hq).mp hr
    exact (le_total l i).imp (desc g hg hq l i) (desc g hg hq i l)
  have step := quotient_bound A native truth hb raw base line
  have result := step (by
    intro j hbj hj g hg hq hsmall
    have he : (⋃ p ∈ T.active b (T.guards b q u) g, domain (T.entries p j g)) =
        ⋃ i, domain (T.entries (u g i) j g) := by
      ext z
      simp only [Set.mem_iUnion,exists_prop,active_iff A hb names hg hq]
      constructor
      · rintro ⟨p,⟨i,rfl⟩,hz⟩
        exact ⟨i,hz⟩
      · rintro ⟨i,hz⟩
        exact ⟨_,⟨i,rfl⟩,hz⟩
    rw [he]
    exact size j hbj hj g hg hq (fun i =>
      hsmall _ ((active_iff A hb names hg hq).mpr ⟨i,rfl⟩)))
  obtain ⟨m,hm,_,hbound⟩ := result
  refine ⟨m,hm,?_⟩
  intro g hg hq
  obtain ⟨hm',hb'⟩ := hbound g (A.filter g hg) hq
  exact ⟨hm',fun i => hb' _ ((active_iff A hb names hg hq).mpr ⟨i,rfl⟩)⟩

end UniversalDet.Iteration.Frame
