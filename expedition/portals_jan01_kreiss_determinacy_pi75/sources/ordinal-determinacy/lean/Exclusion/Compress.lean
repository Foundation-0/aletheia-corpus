import Exclusion.Graphs

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

/-- The decoder is independent of the proof that H has bounded support. -/
def book (D K r : Z) (p : Z → Z) (H : Z) :=
  graphOn (names D K) fun f => ev (ev r (roof K H p)) (law D K p H f)

theorem book_fn (m : ModelsZF D) (h : K ∈ D) (u : r ∈ D) {p : Z → Z} (w : Fn D p) :
    Fn D (book D K r p) := by
  have a := names_old m h
  have t : Fn D (fun H => roof K H p) := by unfold roof tip firstIn; model
  unfold book law push nodeCode
  generalize (fun H => roof K H p) = g at t
  zf

theorem from_tables (m : ModelsZF D) (h : K ∈ D) (o : K.IsOrdinal) (c : Initial D K)
    (u : r ∈ D) (read : ∀ i ∈ K, Injects (measures D i) K (ev r i)) :
    ∃ C, Compression D K C := by
  obtain ⟨p,w,b⟩ := box_map m h o (boxes_initial m h o c)
  refine ⟨graphOn (measures D K) (book D K r p),
    graph_mem m (measures_internal m h) (book_fn m h u w),?_⟩
  intro H y a
  rw [ev_graph (measures_iff.mpr y)]
  have j := read _ (roof_mem o b a)
  constructor
  · intro f s t
    unfold book
    rw [ev_graph s]
    exact j.1 _ (law_mem m o w b y a s t)
  intro f s t g d q
  unfold book
  rw [ev_graph s,ev_graph d,← law_eq m o w b y a s t d q]
  exact ⟨j.2 _ (law_mem m o w b y a s t) _ (law_mem m o w b y a d q),
    congrArg (ev (ev r (roof K H p)))⟩

theorem compress (m : ModelsZF D) (h : K ∈ D) (o : K.IsOrdinal) (c : Initial D K)
    (s : SmallOrders D K) : ∃ C, Compression D K C := by
  obtain ⟨r,a,t⟩ := tables m h o s
  exact from_tables m h o c a t

end
end VerificationMaster.Exclusion
