import Continuum.ShiftFactor
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationPrefixPerm and IterationLevel. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit.Packing
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G O : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Bundle C}
    {p q t : P} {γ : Ord → Ord}

theorem Earlier.size (e : Earlier a worlds γ G) : AtLeastThree worlds := by
  intro i hi g hg
  rw [e.fixed]
  simpa using (Ordinal.natCast_lt_omega0 2).trans (e.level i hi).infinite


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
  have rules : LocalRules C 0 p q O := rules_of_signs (sign_rules A d real tokens h0 p q) A d worlds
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

variable {D G : Z} {δ : Ord}
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {E : Z}
    {C : Coding D T} {b κ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {t : P} {γ : Ord → Ord}

theorem homogeneous_at_end (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    RelativeHomogeneous D C.poset a.relation {C.code t} := by
  rcases (show (0 : Ord) ≤ T.endPt from bot_le).eq_or_lt with eq|lt
  · have base : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
    rw [empty_stage A a eq.symm t] at base ⊢
    exact one_homogeneous base
  · exact weak_homogeneous A d w tokens early.size lt top tail

theorem choose_next (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (supply : Seed.Supply D) (cnt : (D : Set Z).Countable) (gen : GenericOver a D G)
    (level : Rows.Level (extension D G) κ) :
    ∃! B, B ∈ D ∧ Seed.Chosen D C.poset a.relation (C.code t) κ.toZFSet B :=
  Seed.choose supply cnt ⟨d,a.groundOrder d⟩ (groundTop A a top)
    (homogeneous_at_end A d w tokens early top tail) gen (Rows.old_ordinal d level.cardinal.1) level


end

end
end CanonicalContinuum.Flat.Shift
