import Goldberg.Stability

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

theorem lex_order (m : ModelsZF D) (dc : DC D) (d : K ∈ D) (k : K.IsOrdinal)
    (p : n ∈ omegaZ) : Order D (sequences D K) (line D K n) := by
  have a := sequences_in m d
  have b := (line_fn m d).val (m.trans _ m.omega_mem p)
  have o : n.IsOrdinal := (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).mem p
  refine ⟨m,a,b,TA.good m dc a b (no_lex_path k p),?_,?_⟩
  · intro x h y e z t c r
    exact (line_edge h t).mpr (earlier_trans k p e h ((line_edge e t).mp r) ((line_edge h e).mp c))
  intro x h y e z t
  rw [line_edge h e,line_edge e t,line_edge h t]
  intro u v f
  rcases (earlier_split k p h e).resolve_right
    (fun s => by
      rcases s with s|s
      · exact u s
      · exact v (earlier_right o s f)) with ⟨i,l,g,q⟩
  exact v (earlier_trans k p h e f ⟨_,l,g,q⟩)

def number (D K n : Z) := score D (sequences D K) (line D K n)
def length (D K n : Z) := im (sequences D K) (number D K n)

theorem lex_lt (m : ModelsZF D) (dc : DC D) (d : K ∈ D) (k : K.IsOrdinal)
    (p : n ∈ omegaZ) (x' : x ∈ sequences D K) (y' : y ∈ sequences D K) :
    number D K n x ∈ number D K n y ↔ Earlier n x y :=
  ((lex_order m dc d k p).exact_lt y' x').trans (line_edge y' x')

theorem score_term {α : Type} [Fintype α] (m : ModelsZF D) (a : A ∈ D)
    {g f : (α → Z) → Z} (g' : Tm D g) (f' : Tm D f) :
    Tm D fun v => score D A (g v) (f v) := by
  apply Tm.pickValueOf (p := fun v i => f v ∈ A ∧ Foundation.Label D A (g v) (f v) i) m
  · unfold Foundation.Label Foundation.Labels
    repeat' first | exact g'.lift _ | exact f'.lift _ | modelStep
  exact fun _ _ _ b _ c u v => Foundation.Label.unique m u.1 b c u.2 v.2

theorem number_fun (m : ModelsZF D) (k : K ∈ D) :
    Fn D (fun n => graphOn (sequences D K) (number D K n)) := by
  have s := sequences_in m k
  have f := line_fn m k
  apply Tm.graphOn' (q := fun v => number D K (v ())) m (Tm.const s)
  apply score_term m s (g := fun v => line D K (v (some ()))) (f := fun v => v none)
  · exact f.use (Tm.var _)
  exact Tm.var _

end
end VerificationMaster.Goldberg
