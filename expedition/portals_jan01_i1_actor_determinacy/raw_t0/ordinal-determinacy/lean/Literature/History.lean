import Literature.Plays
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}
open Game CodesAD
variable {n' m' : ℕ}


theorem keeps_eq {f g : Z → Z} (_j : i ∈ omegaZ)
    (e : ∀ k ∈ insert i i, f k = g k) :
    Keeps P G a f i ↔ Keeps P G a g i := by
  have h : graphOn (insert i i) f = graphOn (insert i i) g := by
    ext z
    rw [mem_graphOn,mem_graphOn]
    exact exists_congr fun k => and_congr_right fun b => by rw [e _ b]
  unfold Keeps answers
  rw [h,e _ (mem_insert _ _)]

theorem Step.preserves (h : Step D s t) :
    present D P G t a ↔ present D P G s a ∧ Keeps P G a (row D t) (roundsPlayed D s) := by
  have k := count D s
  have o := (show omegaZ.IsOrdinal from isOrdinal_toZFSet _)
  have same (i) (b : i ∈ roundsPlayed D s) :
      Keeps P G a (row D t) i ↔ Keeps P G a (row D s) i := by
    apply keeps_eq (o.mem_trans b k)
    intro j d
    apply h.2
    rcases mem_insert_iff.mp d with rfl|e
    · exact b
    exact (o.mem k).mem_trans e b
  unfold present
  rw [h.1]
  constructor
  · exact fun p => ⟨fun i b => (same _ b).mp (p _ (mem_insert_iff.mpr (.inr b))),p _ (mem_insert _ _)⟩
  rintro ⟨q,z⟩ i e
  rcases mem_insert_iff.mp e with rfl|e
  · exact z
  exact (same _ e).mpr (q _ e)

def trans (D : Z) := (prod (Cantor D) (Cantor D)).sep fun p => Step D (left p) (right p)
def valid (D I P G : Z) := (prod (Cantor D) I).sep fun p =>
    present D P G (left p) (right p)

theorem step_iff (a : s ∈ Cantor D) (b : t ∈ Cantor D) :
    pair s t ∈ trans D ↔ Step D s t := by
  simp only [trans,mem_sep,pair_mem_prod,a,b,left_pair,right_pair,true_and]

theorem valid_iff (b : s ∈ Cantor D) (z : a ∈ I) :
    pair s a ∈ valid D I P G ↔ present D P G s a := by
  simp only [valid,mem_sep,pair_mem_prod,b,z,left_pair,right_pair,true_and]

theorem updates (m : ModelsZF D) (e : powers D I ⊆ im (Cantor D) (ev P)) :
    moves I (Cantor D) (powers D I) (trans D) (valid D I P G) := by
  intro s b A k
  obtain ⟨x,q,rfl⟩ := im_iff.mp (e k)
  obtain ⟨t,r,h,c⟩ := add m b q
  refine ⟨_,r,(step_iff b r).mpr h,?_⟩
  by_cases y : answers G (row D t) (roundsPlayed D s)
  · refine .inl fun a z => ?_
    rw [valid_iff r z,h.preserves,valid_iff b z,Keeps,c,iff_true_intro y]
    simp
  refine .inr fun a z => ?_
  rw [valid_iff r z,h.preserves,valid_iff b z,Keeps,c,iff_false_intro y]
  simp

end Cuts
end
end UniversalDet.Literature
