import Goldberg.Signals

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def front (D x : Z) := readBits (SuslinSelect.fst D x)
def labelRow (D x : Z) := SuslinSelect.fst D (SuslinSelect.snd D x)
def markBits (D x : Z) := readBits (SuslinSelect.fst D (SuslinSelect.snd D (SuslinSelect.snd D x)))
def stamp (D x : Z) := SuslinSelect.snd D (SuslinSelect.snd D (SuslinSelect.snd D x))
def erase (D x : Z) := pair (front D x) (labelRow D x)
def checkedEdge (D T a z b : Z) :=
  flags D (markBits D b) (labelRow D a) (labelRow D b) ∧
  SuslinSelect.At T (tape D (front D a) z (front D b) (markBits D b)) ∅ (stamp D b)

theorem pack_edge (d : Bound D L) (x' : x ∈ Cantor D) (s' : s ∈ sequences D L)
    (q' : q ∈ Cantor D) (t' : t ∈ sequences D L) :
    ∃ b ∈ sequences D L, front D b = x ∧ labelRow D b = s ∧ markBits D b = q ∧ stamp D b = t := by
  obtain ⟨v,h,k⟩ := readBits_onto d q'
  obtain ⟨u,j,a,y⟩ := bundled d.zf d.label h t'
  obtain ⟨b,l,c,i,w⟩ := packed d x' s' j
  exact ⟨_,l,c,i,by rw [markBits,w,a,k],by rw [stamp,w,y]⟩

theorem front_scan (d : Bound D L) : Scan D L (front D) :=
  ⟨(readBits_fn d.zf).use ((extract_fn d.zf 0).use (Tm.var ())),
   fun _ h => readBits_mem d.zf (d.one h),fun h => (h.one d.zf).bits⟩

theorem row_fn (m : ModelsZF D) : Fn D (labelRow D) :=
  (extract_fn m 0).use ((extract_fn m 1).use (Tm.var ()))

theorem markBits_fn (m : ModelsZF D) : Fn D (markBits D) :=
  (readBits_fn m).use ((row_fn m).use ((extract_fn m 1).use (Tm.var ())))

theorem stamp_fn (m : ModelsZF D) : Fn D (stamp D) :=
  (extract_fn m 1).use ((extract_fn m 1).use ((extract_fn m 1).use (Tm.var ())))

theorem erase_fn (m : ModelsZF D) : Fn D (erase D) := by
  have a := (front_scan (natural_bound m)).1
  have b := row_fn m
  unfold erase
  generalize front D = i at a ⊢
  generalize labelRow D = j at b ⊢
  repeat' first | apply a.use | apply b.use | modelStep

end
end VerificationMaster.Goldberg
