import Continuum.ShiftBack
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationTwoStep. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Search.Code.Collapse
local notation "Ord" => UniversalDet.Ord

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E B G H K R : Z}
    {C : Coding D T} {b γ δ : Ord} {a : Alphabet C} {worlds : Bundle C}

theorem two_step_eq (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (h : ColumnAt (worlds.atCut b hb _ hg) δ)
    (k : RepresentsRow a (worlds.atCut b hb _ hg) δ K)
    (base : Base D B R) (next : Generic D B R (G ∩ B)) (initial : a.earlier b ⊆ B)
    (fix : ∀ p, C.code p ∈ B ↔ T.proj (b+1) p = p) :
    let v := worlds.atCut b hb _ hg
    let H := projectFilter G (alphabetAt v δ) K
    extension D (G ∩ B) = extension v.row.W H := by
  intro v H
  have cur := column_generic A d w tokens hb gen hg h k
  have m := base.zf next
  have sub := base.ground next
  have gm := base.generic_mem next
  have small := a.earlier_mem d hb
  have low : v.generic.G = (G ∩ B) ∩ a.earlier b := by
    rw [filter_prefix_eq a hb v.generic]
    ext x
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun p => ⟨⟨p.1,initial p.2⟩,p.2⟩,fun p => ⟨p.1.1,p.2⟩⟩
  have hW : v.row.W ⊆ extension D (G ∩ B) := evaluations_subset (w.evaluated _ hb _ hg)
    m sub (by rw [low]; exact m.intersection gm (sub small))
  have hH : H ∈ extension D (G ∩ B) := by
    unfold H
    rw [projectFilter_next A hb gen hg rfl k fix]
    exact projectFilter_mem m gm (hW (Flat.Ground.internal h.ground)) (hW k.internal)
  have upper := evaluations_subset (eval_extension v.row.W H) m hW hH
  have n := (Flat.Ground.base h.ground).zf cur
  have inc := (Flat.Ground.base h.ground).ground cur
  have down : G ∩ B ∈ extension v.row.W H := by
    rw [← readBack_eq A d tokens hb gen hg h k fix]
    exact readBack_mem n (inc (v.extendsGround base.order.conditions))
      (inc (residual_mem d a hb v)) ((Flat.Ground.base h.ground).generic_mem cur) (inc k.internal)
  have lower := evaluations_subset (eval_extension D (G ∩ B)) n
    (fun _ x => inc (v.extendsGround x)) down
  exact ZFSet.ext fun _ => ⟨fun x => lower x,fun x => upper x⟩

def TwoStep (W U : Z) (γ δ : Ord) : Prop :=
  ∃ H, Generic W (Flat.order W γ δ) (reverse (Flat.order W γ δ)) H ∧ U = extension W H

theorem column_step (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (level : (worlds.atCut b hb _ hg).row.κ = γ) (high : δ.toZFSet ∈ D)
    (rule : T.allowed b (Alphabet.fromWorld (C := C) G) =
      Label.allowed (extension D (G ∩ a.earlier b)) γ δ)
    (base : Base D B R) (next : Generic D B R (G ∩ B)) (initial : a.earlier b ⊆ B)
    (fix : ∀ p, C.code p ∈ B ↔ T.proj (b+1) p = p) :
    TwoStep (extension D (G ∩ a.earlier b)) (extension D (G ∩ B)) γ δ := by
  let v := worlds.atCut b hb _ hg
  rw [← prefix_model w hb hg,← level] at rule ⊢
  have h : ColumnAt v δ := ⟨v.extendsGround high,rule⟩
  have k := row_table A d tokens hb hg h
  exact ⟨_,column_generic A d w tokens hb gen hg h k,
    two_step_eq A d w tokens hb gen hg h k base next initial fix⟩

theorem successor_factor (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hk : b+1 < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (level : (worlds.atCut b ((Order.lt_succ b).trans hk) _ hg).row.κ = γ)
    (high : δ.toZFSet ∈ D)
    (rule : T.allowed b (Alphabet.fromWorld (C := C) G) =
      Label.allowed (extension D (G ∩ a.earlier b)) γ δ) :
    TwoStep (extension D (G ∩ a.earlier b)) (extension D (G ∩ a.earlier (b+1))) γ δ :=
  column_step A d w tokens ((Order.lt_succ b).trans hk) gen hg level high rule
    (prefixBase d a hk) (initial_generic w hk hg)
    (a.earlier_sub A tail (Order.lt_succ b).le hk) (a.earlier_iff hk)

theorem terminal_factor (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hk : b+1 = T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (level : (worlds.atCut b ((Order.lt_succ b).trans_eq hk) _ hg).row.κ = γ)
    (high : δ.toZFSet ∈ D)
    (rule : T.allowed b (Alphabet.fromWorld (C := C) G) =
      Label.allowed (extension D (G ∩ a.earlier b)) γ δ) :
    TwoStep (extension D (G ∩ a.earlier b)) (extension D G) γ δ := by
  have eq : G ∩ C.poset = G := by
    ext x
    rw [mem_inter]
    exact and_iff_left_of_imp (gen.cond x)
  have whole : Generic D C.poset a.relation (G ∩ C.poset) := by rw [eq]; exact gen
  have fix : ∀ p, C.code p ∈ C.poset ↔ T.proj (b+1) p = p := by
    intro p
    rw [hk,A.last]
    exact iff_of_true (a.contains p) rfl
  have h := column_step A d w tokens ((Order.lt_succ b).trans_eq hk) gen hg level high rule
    ⟨d,a.groundOrder d⟩ whole (fun _ k => (mem_sep.mp k).1) fix
  rwa [eq] at h

end
end CanonicalContinuum.Flat.Shift
