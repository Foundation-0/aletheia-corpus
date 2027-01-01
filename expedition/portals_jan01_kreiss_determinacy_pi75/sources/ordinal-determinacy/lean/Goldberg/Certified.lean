import Goldberg.SealLimits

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

theorem stamped_mem (p : pair (pair x z) y ∈ stamped D L T) :
    x ∈ sequences D L ∧ z ∈ Cantor D ∧ y ∈ sequences D L ∧ checkedEdge D T x z y := by
  obtain ⟨a,b⟩ := pair_mem_prod.mp (mem_sep.mp p).1
  obtain ⟨u,v⟩ := pair_mem_prod.mp a
  exact ⟨u,v,b,(stamped_iff u v b).mp p⟩

theorem stamped_closed (d : Bound D L) (dc : DC D) (c : SuslinSelect.Closed D L T) :
    ClosedEdges D L (stamped D L T) := by
  have m := d.zf
  apply edge_closed m dc (stamped_old m d.label c.old)
  intro x z y f g h a b e u v w t
  have m' := front_scan d
  have s (i) := stamped_mem (t i)
  have j (i) := (s i).2.2.2
  have zx := m'.2.1 _ a
  have zy := m'.2.1 _ e
  have q : markBits D y ∈ Cantor D := readBits_mem m (d.one (d.two (d.two e)))
  have k : RealLim (fun i => markBits D (h i)) (markBits D y) :=
    (((w.two m).two m).one m).bits
  refine (stamped_iff a b e).mpr ⟨flags_lim m k ((u.two m).one m) ((w.two m).one m)
    (Soon.all fun i => (j i).1),?_⟩
  have z' (i) : markBits D (h i) ∈ Cantor D :=
    readBits_mem m (d.one (d.two (d.two (s i).2.2.1)))
  have p := tape_lim m zx b zy q (m'.2.2 u) v (m'.2.2 w) k (Soon.all fun i =>
    ⟨m'.2.1 _ (s i).1,(s i).2.1,m'.2.1 _ (s i).2.2.1,z' i⟩)
  apply c.stable (tape_real m zx b zy q) (empty_real m) (d.two (d.two (d.two e)))
    p (RealLim.fixed ∅) (((w.two m).two m).two m)
  exact Soon.all fun i => ⟨(c.types (j i).2).1,empty_real m,(c.types (j i).2).2.2,(j i).2⟩

end
end VerificationMaster.Goldberg
