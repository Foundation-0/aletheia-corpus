import UniversalDet.SequenceImage
import UniversalDet.GraphTools

/-! Combining predicates at a padded source. Rank is included explicitly in
the tag so the fixed points below the critical point can be proved directly. -/
namespace UniversalDet
noncomputable section
open ZFSet Order

theorem pair_below {x y : Z} {η : Ord}
    (lim : IsSuccLimit η) (hx : x.rank < η) (hy : y.rank < η) :
    (pair x y).rank < η := by
  rw [pair, rank_pair, rank_singleton, rank_pair]
  exact max_lt (lim.succ_lt (lim.succ_lt hx))
    (lim.succ_lt (max_lt (lim.succ_lt hx) (lim.succ_lt hy)))

def tagData (D : Ord → Z) (extra : Z → Prop) : ℕ → Z → Z → Prop
  | 0, x, y => x.rank.toZFSet = y
  | 1, x, y => y ∈ D x.rank
  | _, x, _ => extra x

def tagSet (D : Ord → Z) (extra : Z → Prop) (z : Z) : Prop :=
  ∃ (i : ℕ) (x y : Z), z = pair (natZ i) (pair x y) ∧ tagData D extra i x y

theorem tag_decode {D : Ord → Z} {extra : Z → Prop} (i : ℕ) (x y : Z) :
    tagSet D extra (pair (natZ i) (pair x y)) ↔ tagData D extra i x y := by
  simp [tagSet, natZ_inj]


theorem rankIn_iff {K x : Z} {η : Ord} :
    x ∈ rankIn K η ↔ x ∈ K ∧ x.rank < η := by
  rw [rankIn, mem_inter, mem_vonNeumann]

theorem rankIn_trans {K : Z} (t : K.IsTransitive) (η : Ord) : (rankIn K η).IsTransitive :=
  t.inter (isTransitive_vonNeumann η)

theorem rankIn_le (K : Z) (η : Ord) : (rankIn K η).rank ≤ η :=
  subset_vonNeumann.mp (fun _ h => (mem_inter.mp h).2)

structure Tagged (K : Z) (D : Ord → Z) (extra : Z → Prop) (κ η ζ : Ord) (j : Z → Z) : Prop where
  model : ModelsZF K
  ords : ∀ a < η, a.toZFSet ∈ K
  lim : IsSuccLimit η
  big : Ordinal.omega0 < κ
  src : κ < η
  jump : MovesPast j κ η
  elem : Elementary (tagSet D extra) (rankIn K η) (rankIn K ζ) j

namespace Tagged
variable {K : Z} {D : Ord → Z} {extra : Z → Prop} {κ η ζ : Ord} {j : Z → Z}
    (e : Tagged K D extra κ η ζ j)
include e

theorem source : (rankIn K η).IsTransitive := rankIn_trans e.model.trans _
theorem target : (rankIn K ζ).IsTransitive := rankIn_trans e.model.trans _

theorem ordinal {a : Ord} (ha : a < η) : a.toZFSet ∈ rankIn K η :=
  rankIn_iff.mpr ⟨e.ords a ha, (Ordinal.rank_toZFSet a).trans_lt ha⟩

theorem pair_mem {x y : Z} (hx : x ∈ rankIn K η) (hy : y ∈ rankIn K η) :
    pair x y ∈ rankIn K η := by
  obtain ⟨a,b⟩ := rankIn_iff.mp hx
  obtain ⟨c,d⟩ := rankIn_iff.mp hy
  exact rankIn_iff.mpr ⟨e.model.ordered a c, pair_below e.lim b d⟩

theorem ordered {x y : Z} (hx : x ∈ rankIn K η) (hy : y ∈ rankIn K η) :
    j (pair x y) = pair (j x) (j y) :=
  e.elem.ordered e.source e.target hx hy (e.pair_mem hx hy)

theorem preserves (i : ℕ) {x y : Z} (hx : x ∈ rankIn K η) (hy : y ∈ rankIn K η) :
    tagData D extra i x y ↔ tagData D extra i (j x) (j y) := by
  have hi := (Ordinal.natCast_lt_omega0 i).trans e.big
  have hr : natZ i ∈ rankIn K η := e.ordinal (hi.trans e.src)
  have hxy := e.pair_mem hx hy
  have h := e.elem.tag (e.pair_mem hr hxy)
  rw [e.ordered hr hxy, e.ordered hx hy, show j (natZ i) = natZ i from e.jump.1 _ hi,
    tag_decode, tag_decode] at h
  exact h

theorem rank {x : Z} (hx : x ∈ rankIn K η) :
    (j x).rank.toZFSet = j x.rank.toZFSet :=
  (e.preserves 0 hx (e.ordinal (rankIn_iff.mp hx).2)).mp rfl

theorem predicate {x : Z} (hx : x ∈ rankIn K η) : extra x ↔ extra (j x) :=
  e.preserves 2 hx hx

theorem stage {t : Ord} {x : Z} (ht : t < η) (hx : x ∈ rankIn K η) :
    x ∈ D t ↔ j x ∈ D (j t.toZFSet).rank := by
  have h := e.preserves 1 (e.ordinal ht) hx
  simp only [tagData, Ordinal.rank_toZFSet] at h
  exact h

theorem fixed_stage {t : Ord} {x : Z} (ht : t < κ) (hx : x ∈ rankIn K η) :
    x ∈ D t ↔ j x ∈ D t := by
  have h := e.stage (ht.trans e.src) hx
  rwa [e.jump.1 t ht, Ordinal.rank_toZFSet] at h

theorem moves : η < (j κ.toZFSet).rank :=
  (Ordinal.rank_toZFSet η).symm.trans_lt (rank_lt_of_mem e.jump.2)

theorem fixed {x : Z} (hK : x ∈ K) (hx : x.rank < κ) : j x = x := by
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    have he := rankIn_iff.mpr ⟨hK, hx.trans e.src⟩
    have eq : (j x).rank = x.rank :=
      Ordinal.toZFSet_injective ((e.rank he).trans (e.jump.1 _ hx))
    ext z
    constructor
    · intro hz
      have l := (rank_lt_of_mem hz).trans_eq eq
      have zk := (rankIn_iff.mp (e.target _ (e.elem.maps he) hz)).1
      exact (e.elem.mem (rankIn_iff.mpr ⟨zk,l.trans (hx.trans e.src)⟩) he).mpr
        (by rw [ih z l zk (l.trans hx)]; exact hz)
    · intro hz
      have l := rank_lt_of_mem hz
      have h := (e.elem.mem (e.source _ he hz) he).mp hz
      rwa [ih z l (e.model.trans _ hK hz) (l.trans hx)] at h
end Tagged
end
end UniversalDet
