import Continuum.ShiftStarts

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

theorem flag_mem (m : ModelsZF M) (h : ε.toZFSet ∈ M) (bit : Prop) :
    (flag bit ε).toZFSet ∈ M := by
  by_cases t : bit
  · rw [flag,ite_eq_left t]
    exact succ_mem m h
  rw [flag,ite_eq_right t,Ordinal.toZFSet_zero]
  exact m.empty

namespace Staged
include d e top

theorem second_row (u : Before φ M S T.endPt (C.code t))
    (b : 3*j+1+1 = T.endPt) :
    Candidate φ M S H C.poset a.relation (C.code t) T.endPt := by
  have hi := (lt_succ _).trans_eq b
  have l := (lt_succ _).trans hi
  have h := u.pair hi
  refine ⟨_,_,(u _ l).ctx.row,flag_mem d.ctx.model (u _ hi).ctx.high (Diagram.Bit M j.toZFSet),
    ?_,?_,fun _ _ _ _ => select_second d.ctx d.table b⟩
  · intro G g
    obtain ⟨p,q⟩ := d.pair_factors e top g hi h
    have v := (p.double q).arithmetic.1
    rwa [front,b,ite_eq_right (lt_irrefl _)] at v
  · intro i f z
    have a : Boundary (3*j) := ⟨_,rfl⟩
    have x := gap a
    have k : i ≤ 3*j+1 := lt_succ_iff.mp (f.trans_eq b.symm)
    rcases k.eq_or_lt with rfl|v
    · exact (z.elim x.1 (fun y => x.2 (b.symm ▸ y))).elim
    exact u.le (lt_succ_iff.mp v) l (.inr a)

theorem third_row (s : Seed.Supply M) (u : Before φ M S T.endPt (C.code t))
    (b : 3*j+1+1+1 = T.endPt) :
    Candidate φ M S H C.poset a.relation (C.code t) T.endPt := by
  have hi := (lt_succ _).trans_eq b
  have ha := (lt_succ _).trans hi
  have l := (lt_succ _).trans ha
  have z := u.triple hi
  have w (G) (g : GenericOver a M G) := d.block e top g hi z
  refine d.choose_row e top s (fun K => K = (S (3*j+1)).δ.toZFSet) (u _ ha).ctx.high
    ?_ ?_ (fun _ _ => Iff.rfl) (fun _ _ => select_third d.ctx d.table b)
  · intro G g
    have k := (w G g).finish
    rwa [front,b,ite_eq_right (lt_irrefl _)] at k
  · intro i f _
    obtain ⟨G,g⟩ := d.exists_filter t
    have v := w G g
    have x := v.below.le
    have k : i ≤ 3*j+1+1 := lt_succ_iff.mp (f.trans_eq b.symm)
    rcases k.eq_or_lt with rfl|y
    · exact z.low.le.trans x
    rcases (show i ≤ 3*j+1 from lt_succ_iff.mp y).eq_or_lt with rfl|r
    · exact z.glue.le.trans (v.high.above v.tgt v.low.mem).le
    exact (u.le (lt_succ_iff.mp r) l (.inr ⟨_,rfl⟩)).trans x

theorem complete (s : Seed.Supply M) (dc : Forcing.DC M)
    (u : Before φ M S T.endPt (C.code t)) :
    Candidate φ M S H C.poset a.relation (C.code t) T.endPt := by
  rcases Stages.branch T.endPt with h|⟨i,f⟩|lim
  · exact d.initial e top φ s dc h
  · obtain ⟨x,⟨j,rfl⟩,rfl|rfl|rfl⟩ := splits i
    · exact d.first_row e top s u f
    · exact d.second_row e top u f
    · exact d.third_row e top s u f
  exact d.at_limit e top φ s lim

end Staged

end
end CanonicalContinuum.Flat.Shift
