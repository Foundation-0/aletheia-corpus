import Goldberg.Documents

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

def stamped (D L T : Z) := (prod (prod (sequences D L) (Cantor D)) (sequences D L)).sep
  fun p => checkedEdge D T (left (left p)) (right (left p)) (right p)

theorem stamped_iff (a : x ∈ sequences D L) (b : z ∈ Cantor D) (c : y ∈ sequences D L) :
    pair (pair x z) y ∈ stamped D L T ↔ checkedEdge D T x z y := by
  simp only [stamped,mem_sep,pair_mem_prod,a,b,c,left_pair,right_pair,true_and]

theorem stamped_old (m : ModelsZF D) (l : L ∈ D) (t : T ∈ D) : stamped D L T ∈ D := by
  have a := sequences_in m l
  apply Rel.sep m (m.product (m.product a (cantor_mem m)) a)
  have o := m.omega_mem
  have w := m.empty
  have j := table_mem m
  have f := (front_scan (natural_bound m)).1
  have g := row_fn m
  have s := markBits_fn m
  have b := stamp_fn m
  have c := col_fn m (natZ_mem m 0)
  have d := col_fn m (natZ_mem m 1)
  have e := col_fn m (natZ_mem m 2)
  have u := CodesAD.triple_fn m (natZ_mem m 0)
  have p : Fn D left := by unfold left; model
  have q : Fn D right := by unfold right; model
  unfold checkedEdge flags SuslinSelect.At tape CodesAD.link num
  generalize front D = f' at f ⊢
  generalize labelRow D = g' at g ⊢
  generalize markBits D = s' at s ⊢
  generalize stamp D = b' at b ⊢
  generalize col D (natZ 0) = c' at c ⊢
  generalize col D (natZ 1) = d' at d ⊢
  generalize col D (natZ 2) = e' at e ⊢
  generalize left = p' at p u ⊢
  generalize right = q' at q u ⊢
  generalize CodesAD.triple D (natZ 0) = a' at u ⊢
  repeat' first | apply f.use | apply g.use | apply s.use | apply b.use | apply c.use |
    apply d.use | apply e.use | apply u.use | apply p.use | apply q.use | modelStep

end
end VerificationMaster.Goldberg
