import UniversalDet.IterationBinary

/-!
How the local name calculations assemble into one automorphism
at any set cut. The recursion goes through all earlier cuts, including
those with inverse support. The common extension uses only a binary
union and the stronger prefix supplied by PrefixCompatible.
-/
namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E O : Z}
  {C : Coding D T} {p q : P} {k b : Ord} {a : Alphabet C} {worlds : Tower C}

/-- Obligations for a table of local first-order name decisions. The
cut i is queried with its already computed relation. Neither global
bijectivity nor preservation of the forcing order is an input. -/
structure LocalRules (C : Coding D T) (b : Ord) (p q : P) (O : Z) : Prop where
  inGround : O ∈ D
  test : ∀ i < T.endPt, T.Change (C.action O) i →
    (∀ s t, C.action O i s t ↔ T.MatchesAt (C.action O) b p q i s t) →
    T.Complete (C.action O) i → T.Preserved (C.action O) i →
    ∀ s t, pair (pair i.toZFSet (C.row O i)) (pair (C.code s) (C.code t)) ∈ O ↔
      T.Carries (C.action O) b p q i s t
  raw : ∀ k ≤ T.endPt,
    (∀ i < k, T.Change (C.action O) i) →
    (∀ i < k, ∀ s t, C.action O i s t ↔ T.MatchesAt (C.action O) b p q i s t) →
    (∀ i < k, T.Complete (C.action O) i) → (∀ i < k, T.Preserved (C.action O) i) →
    ∀ back s, ∃ v, RawAction C (C.action O) b p q k back s v

theorem compute_change (pres : T.Presentation) (d : ModelsZF D)
    (real : Realized E a worlds) (r : LocalRules C b p q O) :
    ∀ k ≤ T.endPt, T.Change (C.action O) k ∧
      (∀ s t, C.action O k s t ↔ T.MatchesAt (C.action O) b p q k s t) ∧
      (k < T.endPt → T.Complete (C.action O) k ∧ T.Preserved (C.action O) k) := by
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro hk
    have prev (i) (hi : i < k) := ih i hi (hi.le.trans hk)
    have ch := fun i hi => (prev i hi).1
    have eq := fun i hi => (prev i hi).2.1
    have full := fun i hi => ((prev i hi).2.2 (hi.trans_le hk)).1
    have kind := fun i hi => ((prev i hi).2.2 (hi.trans_le hk)).2
    have eqk : ∀ s t, C.action O k s t ↔ T.MatchesAt (C.action O) b p q k s t := by
      intro s t
      rw [Coding.action_iff d a r.inGround hk]
      exact forall_congr' fun i => forall_congr' fun hi =>
        r.test i (hi.trans_le hk) (ch i hi) (eq i hi) (full i hi) (kind i hi) s t
    have eqs : ∀ i ≤ k, ∀ s t, C.action O i s t ↔ T.MatchesAt (C.action O) b p q i s t := by
      intro i hi
      rcases hi.eq_or_lt with rfl|lt
      · exact eqk
      · exact eq i lt
    have ck := change_of_raw pres worlds hk eqs full kind (r.raw k hk ch eq full kind)
    exact ⟨ck,eqk,fun h => match_worlds pres d real h ck eqk
      (Coding.row_mem (C := C) d a.height r.inGround hk) (fun _ _ => Iff.rfl)⟩

theorem global_permutation (pres : T.Presentation) (d : ModelsZF D)
    (real : Realized E a worlds) (r : LocalRules C b p q O) (hb : b < T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    Permutes C.poset a.relation (a.earlier b) (C.row O T.endPt) := by
  have all := compute_change pres d real r
  have l := (all T.endPt le_rfl).1
  have eq (s t u v : P) (h : C.action O T.endPt s t) (h' : C.action O T.endPt u v) :
      (s = u ↔ t = v) := by
    have e := l.equivalent _ _ _ _ h h'
    rwa [pres.last,pres.last,pres.last,pres.last] at e
  constructor
  · refine ⟨C.row_sub _ _,?_⟩
    intro x hx
    obtain ⟨s,rfl⟩ := C.range x hx
    obtain ⟨t,h⟩ := l.forward s
    refine ⟨_,h,?_⟩
    intro y hy
    obtain ⟨v,rfl⟩ := C.range _ (pair_mem_prod.mp (C.row_sub _ _ hy)).2
    exact congrArg C.code ((eq _ _ _ _ hy h).mp rfl)
  · intro y hy
    obtain ⟨t,rfl⟩ := C.range _ hy
    obtain ⟨s,h⟩ := l.backward t
    exact ⟨_,a.contains _,h⟩
  · intro x hx y hy z hz h h'
    obtain ⟨s,rfl⟩ := C.range _ hx
    obtain ⟨t,rfl⟩ := C.range _ hy
    obtain ⟨u,rfl⟩ := C.range _ hz
    exact congrArg C.code ((eq s u t u h h').mpr rfl)
  · intro x hx y hy z hz w hw h h'
    obtain ⟨s,rfl⟩ := C.range _ hx
    obtain ⟨t,rfl⟩ := C.range _ hy
    obtain ⟨u,rfl⟩ := C.range _ hz
    obtain ⟨v,rfl⟩ := C.range _ hw
    have e := l.order s u t v h h'
    rw [pres.last,pres.last,pres.last,pres.last] at e
    exact (a.relates_code _ _).trans (e.trans (a.relates_code _ _).symm)
  · intro x hx
    obtain ⟨s,rfl⟩ := C.range _ (mem_sep.mp hx).1
    have hfix := (a.earlier_iff hb _).mp hx
    have law := fun i hi => (all i hi).2.1
    apply (law T.endPt le_rfl s s).mpr
    intro i hi g hg h hh pair
    by_cases hib : i < b
    · obtain ⟨t,hst⟩ := l.forward s
      have rule := (law _ le_rfl _ _).mp hst
      have same := rule i hi g hg h hh pair
      have same' := rule i hi h hh h hh (by
        intro u v huv
        rw [trivial_before pres le_rfl law i hi.le hib.le u v huv])
      rw [rotate,ite_eq_left hib] at same same' ⊢
      exact same'.symm.trans same
    · have hself : T.entries s i h = T.entries s i g := by
        have hi' := le_of_not_gt hib
        exact by
          change eval (T.read s i) h (T.value i h) = eval (T.read s i) g (T.value i g)
          rw [show T.read s i = ∅ from by
            have e := (show ∀ p j k, j ≤ k → k < T.endPt →
              T.read (T.proj j p) k = ∅ from tail) s b i hi' hi
            rwa [hfix] at e]
          ext z
          simp [eval]
      rw [hself,rotate,ite_eq_right hib]
      have e := tail s b i (le_of_not_gt hib) hi
      rw [hfix] at e
      unfold entries
      rw [e]
      ext z
      simp [eval,switches]

theorem homogeneous (pres : T.Presentation) (d : ModelsZF D)
    (real : Realized E a worlds) (size : AtLeastThree worlds) (hb : b < T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (rules : ∀ p q, ∃ O, LocalRules C b p q O) :
    RelativeHomogeneous D C.poset a.relation (a.earlier b) := by
  intro x hx y hy compat
  obtain ⟨p,rfl⟩ := C.range _ hx
  obtain ⟨q,rfl⟩ := C.range _ hy
  obtain ⟨O,r⟩ := rules p q
  have all := compute_change pres d real r
  have ch := (all _ le_rfl).1
  have law := fun i hi => (all i hi).2.1
  obtain ⟨t,ht⟩ := ch.forward p
  have rule := (law _ le_rfl _ _).mp ht
  have eq := trivial_before pres le_rfl law b hb.le le_rfl p t
    ((law _ hb.le p t).mpr (rule.lower hb.le))
  have full := fun i hi => ((all i hi.le).2.2 hi).1
  obtain ⟨z,hz,hs⟩ := compat
  obtain ⟨s,rfl⟩ := C.range _ (mem_sep.mp hz).1
  have bound (u : P) (h : u = p ∨ u = q) : T.proj b s ≤ T.proj b u := by
    apply pres.mono le_rfl hb.le
    apply (a.relates_code _ _).mp
    apply hs _ ((a.earlier_iff hb _).mpr (proj_proj pres le_rfl hb.le u))
    have e := (a.relates_code _ _).mpr (pres.proj_le hb.le u)
    rcases h with rfl|rfl
    · exact .inl e
    · exact .inr e
  obtain ⟨u,hu,hq⟩ := compatible_pair pres d a worlds size hb.le
    ((bound p (.inl rfl)).trans_eq eq) (bound q (.inr rfl))
    (fun _ h hi _ hg => rule.agrees pres le_rfl
      (fun j hj g hg => (worlds.atCut j hj g hg).row) full h hi hg)
  exact ⟨_,Coding.row_mem d a.height r.inGround le_rfl,
    global_permutation pres d real r hb tail,_,a.contains t,ht,_,a.contains u,
    (a.relates_code _ _).mpr hq,(a.relates_code _ _).mpr hu⟩

end
end UniversalDet.Iteration.Frame
