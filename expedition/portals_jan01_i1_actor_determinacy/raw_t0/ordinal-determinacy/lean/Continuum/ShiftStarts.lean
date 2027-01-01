import Continuum.ShiftCandidate

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit.Packing
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F N V D : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j k γ δ ε : Ord} {t : P}
variable {φ : Form (Fin 1)} {κ : Ord} {Y : Z}
variable (d : Staged a S H) (e : Levels C S)
    (top : ∀ i < T.endPt, T.read t i = ∅)

namespace Staged
include d e top

theorem initial (φ : Form (Fin 1)) (s : Seed.Supply M) (dc : Forcing.DC M)
    (h : T.endPt = 0) :
    Candidate φ M S H C.poset a.relation (C.code t) T.endPt := by
  obtain ⟨γ,k,r⟩ := Long.level_exists φ d.ctx.model dc
  refine d.choose_row e top s (Long.startAt φ M) k.cardinal.1 ?_ ?_ r ?_
  · intro G g
    have b := d.base
    change Generic M C.poset a.relation G at g
    rw [empty_stage d.pres a h t] at g b
    rwa [one_extension b g]
  · exact fun _ l => (not_lt_of_ge zero_le (l.trans_eq h)).elim
  · intro K D
    rw [h,select_zero d.ctx.model]

theorem at_limit (φ : Form (Fin 1)) (s : Seed.Supply M) (lim : IsSuccLimit T.endPt) :
    Candidate φ M S H C.poset a.relation (C.code t) T.endPt := by
  obtain ⟨σ,ub,hs⟩ := d.sup lim.pos
  obtain ⟨K,⟨hk,k⟩,uniq⟩ := d.decision e top lim lim.pos ub hs
  obtain ⟨G,gen⟩ := d.exists_filter t
  have eq := (Rows.decision_ordinal d.base (groundTop d.pres a top)
    (d.homogeneous e top) gen hs hk k).toZFSet_rank_eq
  have hi := d.ctx.model.rankOrdinal hk
  have dec : Rows.Decision M C.poset a.relation (C.code t) σ.toZFSet K.rank.toZFSet :=
    by rwa [eq]
  have w := fun {G} (g : GenericOver a M G) => d.limit e top lim lim.pos ub hs hi dec g
  refine d.choose_row e top s
    (Stages.StepOrdinal M H T.endPt.toZFSet C.poset a.relation (C.code t)) hi
    (fun _ g => (w g).2) (fun j l _ => (ub.1 ⟨j,l,rfl⟩).trans (w gen).1) ?_
    (fun _ _ => select_limit d.ctx.model d.ctx.height lim)
  intro Y hy
  rw [Stages.step_limit d.ctx d.table lim ub hs,eq]
  exact ⟨fun l => uniq _ ⟨hy,l⟩, by rintro rfl; exact k⟩

theorem first_row (s : Seed.Supply M) (u : Before φ M S T.endPt (C.code t))
    (b : 3*j+1 = T.endPt) :
    Candidate φ M S H C.poset a.relation (C.code t) T.endPt := by
  have hi := (lt_succ _).trans_eq b
  have v := (u _ hi).start ⟨j,rfl⟩
  have pass (G) (g : GenericOver a M G) := (d.passage e top g hi v).induction_step
  refine d.choose_row e top s (fun K => K = (S (3*j)).δ.toZFSet) (u _ hi).ctx.high
    ?_ ?_ (fun _ _ => Iff.rfl) (fun _ _ => select_first d.ctx d.table b)
  · intro G g
    have k := (pass G g).level
    rwa [front,b,ite_eq_right (lt_irrefl _)] at k
  · intro i l _
    obtain ⟨G,g⟩ := d.exists_filter t
    have le : i ≤ 3*j := lt_succ_iff.mp (l.trans_eq b.symm)
    exact (u.le le hi (.inr ⟨j,rfl⟩)).trans (pass G g).ready.below.le

end Staged

end
end CanonicalContinuum.Flat.Shift
