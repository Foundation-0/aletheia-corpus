import Continuum.ShiftActions
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationBinary and IterationHomogeneous. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z} {C : Coding D T}
  {p q r : P} {b : Ord}

def AtLeastThree (worlds : Bundle C) : Prop :=
  ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds, (2 : Ord) < (worlds.atCut i hi g hg).row.κ

theorem compatible_pair (A : T.Presentation) (d : ModelsZF D) (a : Alphabet C)
    (worlds : Bundle C) (size : AtLeastThree worlds) (hb : b ≤ T.endPt)
    (rp : T.proj b r ≤ T.proj b p) (rq : T.proj b r ≤ T.proj b q)
    (agree : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      Agree (T.entries p j g) (T.entries q j g)) : ∃ t : P, t ≤ p ∧ t ≤ q := by
  let F := both r p q
  let v := T.merge b r F
  have raw : ∀ i ≤ T.endPt, T.native i v := both_native A d a hb
  have base : ∀ s t : P, (s,t) ∈ F → T.proj b s ≤ T.proj b t := by
    intro s t h
    rcases (show s = r ∧ (t = p ∨ t = q) from h) with ⟨rfl,rfl|rfl⟩
    · exact rp
    · exact rq
  have legal : T.legal T.endPt v := by
    apply merge_legal A hb raw base
    · intro j hj hje g hg _ _ hit s hs t ht
      have hs' := (A.readLegal s j hje g hg (hit s hs)).1
      obtain ⟨_,h₁,_⟩ := hs
      obtain ⟨_,h₂,_⟩ := ht
      rcases (show s = p ∨ s = q from h₁.2) with rfl|rfl <;>
        rcases (show t = _ ∨ t = _ from h₂.2) with e|e <;> subst t
      · exact hs'
      · exact agree j hj hje g hg
      · exact (agree j hj hje g hg).flip
      · exact hs'
    · intro j _ hje g hg _ _ _
      let w := worlds.atCut j hje g hg
      let dom := domainsAt a A w.row.model w.extendsGround w.generic hje
      obtain ⟨X,hX,_⟩ := dom.function.2 _ (a.contains p)
      obtain ⟨Y,hY,_⟩ := dom.function.2 _ (a.contains q)
      have hx := w.row.model.trans _ dom.has_values (pair_mem_prod.mp (dom.function.1 hX)).2
      have hy := w.row.model.trans _ dom.has_values (pair_mem_prod.mp (dom.function.1 hY)).2
      have valid (s) := global_valid A (fun k hk u hu => (worlds.atCut k hk u hu).row) s hje hg
      apply w.row.two_domains (size j hje g hg) hx hy
        ((dom.matchesValue _ _ hX).symm ▸ (valid p).2.2)
        ((dom.matchesValue _ _ hY).symm ▸ (valid q).2.2)
      intro z hz
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hz
      obtain ⟨⟨_,h,_⟩,he⟩ := Set.mem_iUnion.mp ht
      change z ∈ (X : Set Z) ∨ z ∈ (Y : Set Z)
      rw [dom.matchesValue _ _ hX,dom.matchesValue _ _ hY]
      rcases (show t = p ∨ t = q from h.2) with e|e
      · exact Or.inl (e ▸ he)
      · exact Or.inr (e ▸ he)
  let t := T.stem T.endPt v
  have te : T.proj b t = T.proj b r :=
    (cut_code A (raw _ le_rfl) legal hb).trans (initial A le_rfl hb)
  have ts : t ≤ T.proj b r := te ▸ A.proj_le hb t
  have lower : ∀ s, (r,s) ∈ F → t ≤ s := by
    intro s hs
    have hit := literal A hb le_rfl (raw _ le_rfl) legal hs (base r s hs) (le_refl t) ts
    rwa [A.last] at hit
  exact ⟨t,lower _ ⟨rfl,.inl rfl⟩,lower _ ⟨rfl,.inr rfl⟩⟩

end
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E O : Z}
  {C : Coding D T} {p q : P} {k b : Ord} {a : Alphabet C} {worlds : Bundle C}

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

end
end CanonicalContinuum.Flat.Shift
