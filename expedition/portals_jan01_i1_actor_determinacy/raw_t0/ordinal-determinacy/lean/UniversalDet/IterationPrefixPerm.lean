import UniversalDet.IterationLiftAtCut
import UniversalDet.IterationColumns

/-! Weak homogeneity of each actual restricted order. The action
at a cut is read from the same recursive table as the full action.
No assumption that an arbitrary full automorphism restricts is used. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G O : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Tower C}
    {p q t : P} {γ : Ord → Ord}

theorem Earlier.size (e : Earlier a worlds γ G) : AtLeastThree worlds := by
  intro i hi g hg
  rw [e.fixed]
  simpa using (Ordinal.natCast_lt_omega0 2).trans (e.level i hi).infinite

theorem prefix_top_mem (A : T.Presentation) (a : Alphabet C) (hb : b < T.endPt)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    C.code t ∈ a.earlier b := by
  have e := proj_earlier A tail (show (0 : Ord) ≤ b from bot_le) hb.le t
  rw [zero_fix A top tail] at e
  exact (a.earlier_iff hb _).mpr e

theorem prefix_top (A : T.Presentation) (a : Alphabet C) (hb : b < T.endPt)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    IsTop (a.earlier b) (prefixOrd a b) (C.code t) := by
  have h := prefix_top_mem A a hb top tail
  exact ⟨h,fun x hx => (prefixOrd_iff hx h).mpr ((groundTop A a top).2 _ (mem_sep.mp hx).1)⟩

theorem prefix_perm (A : T.Presentation) (d : ModelsZF D) (real : Realized E a worlds)
    (rules : LocalRules C 0 p q O) (hb : b < T.endPt)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    Permutes (a.earlier b) (prefixOrd a b) {C.code t}
      (C.row O b ∩ prod (a.earlier b) (a.earlier b)) := by
  have all := compute_change A d real rules
  have low := (all _ hb.le).2.1
  have u := change_perm A a hb (all _ hb.le).1 low (Y := C.row O b) (fun _ _ => Iff.rfl)
  refine ⟨u.func,u.onto,u.one,?_,?_⟩
  · intro x hx y hy l hl r hr k f
    exact (prefixOrd_iff hx hy).trans ((u.respects _ hx _ hy _ hl _ hr k f).trans
      (prefixOrd_iff hl hr).symm)
  · intro x hx
    rw [mem_singleton.mp hx]
    have h0 : (0 : Ord) < T.endPt := bot_le.trans_lt hb
    have ht := prefix_top_mem A a hb top tail
    have e : C.action O T.endPt t t :=
      (global_permutation A d real rules h0 tail).fixes _ (prefix_top_mem A a h0 top tail)
    have k := (low t t).mpr (((all _ le_rfl).2.1 t t).mp e |>.lower hb.le)
    exact mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨ht,ht⟩⟩

theorem prefix_homogeneous (A : T.Presentation) (d : ModelsZF D) (real : Realized E a worlds)
    (tokens : Tokens a worlds) (size : AtLeastThree worlds) (hb : b < T.endPt)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    RelativeHomogeneous D (a.earlier b) (prefixOrd a b) {C.code t} := by
  intro x hx y hy _
  obtain ⟨p,rfl⟩ := C.range _ (mem_sep.mp hx).1
  obtain ⟨q,rfl⟩ := C.range _ (mem_sep.mp hy).1
  have h0 : (0 : Ord) < T.endPt := bot_le.trans_lt hb
  let O := stepTable a (positiveTable tokens 0 p q false)
  have rules : LocalRules C 0 p q O := (sign_rules A d real tokens h0 p q).rules A d worlds
  have all := compute_change A d real rules
  have law := fun i hi => (all i hi).2.1
  obtain ⟨s,hs⟩ := (all _ le_rfl).1.forward p
  have rule := (law _ le_rfl _ _).mp hs
  have full := fun i hi => ((all i hi.le).2.2 hi).1
  have le (u : P) : T.proj 0 t ≤ T.proj 0 u := by rw [zero_fix A top tail,zero_fix A top tail]
  obtain ⟨r,rs,rq⟩ := compatible_pair A d a worlds size h0.le (le s) (le q)
    (fun _ h hi _ hg => rule.agrees A le_rfl
      (fun j hj g hg => (worlds.atCut j hj g hg).row) full h hi hg)
  have hs' := (a.earlier_iff hb _).mpr (proj_proj A le_rfl hb.le s)
  have hr' := (a.earlier_iff hb _).mpr (proj_proj A le_rfl hb.le r)
  have k := cut_invariant A hb.le (law b hb.le) ((law b hb.le p s).mpr (rule.lower hb.le))
  rw [(a.earlier_iff hb _).mp hx] at k
  have hq := proj_monotone A hb.le rq
  rw [(a.earlier_iff hb _).mp hy] at hq
  have hm := a.earlier_mem d hb
  exact ⟨_,d.intersection (Coding.row_mem d a.height rules.inGround hb.le) (d.product hm hm),
    prefix_perm A d real rules hb top tail,_,hs',mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨hx,hs'⟩⟩,
    _,hr',(prefixOrd_iff hr' hy).mpr ((a.relates_code _ _).mpr hq),
    (prefixOrd_iff hr' hs').mpr ((a.relates_code _ _).mpr (proj_monotone A hb.le rs))⟩

end
end UniversalDet.Iteration.Frame
