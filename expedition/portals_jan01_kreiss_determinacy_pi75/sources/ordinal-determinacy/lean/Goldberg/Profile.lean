import Goldberg.Sampling

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def Assign (D A K H : Z) := H ∈ D ∧ ∀ x ∈ A, ∀ y ∈ Cantor D,
  ev H (pair x y) ∈ sequences D K

def desk (D A K H n z : Z) := graphOn A fun x => graphOn (Cantor D) fun u =>
  number D K n (ev H (pair x (plug n z u)))

def valueAt (D A K H n z : Z) := gameRank D A (desk D A K H n z)

theorem desk_tm {α : Type} [Fintype α] (m : ModelsZF D) (d : K ∈ D) (a : A ∈ D)
    (h : H ∈ D) {g f : (α → Z) → Z} (g' : Tm D g) (f' : Tm D f) :
    Tm D fun v => desk D A K H (g v) (f v) := by
  have c := cantor_mem m
  have s := sequences_in m d
  have l := line_fn m d
  unfold desk
  apply Tm.graphOn' m (Tm.const a)
  apply Tm.graphOn' m (Tm.const c)
  unfold number
  apply score_term m s
  · apply l.use
    exact g'.lift (some ∘ some)
  unfold plug
  repeat' first | exact f'.lift _ | exact g'.lift _ | modelStep

theorem desk_old (m : ModelsZF D) (d : K ∈ D) (a : A ∈ D) (h : H ∈ D)
    (p : n ∈ omegaZ) (t : z ∈ Cantor D) : desk D A K H n z ∈ D :=
  (show Fn D (desk D A K H n) from desk_tm m d a h
    (Tm.const (m.trans _ m.omega_mem p)) (Tm.var ())).val (mem_powers.mp t).1

theorem pay_at (b : x ∈ A) (c : u ∈ Cantor D) :
    pay (desk D A K H n z) x u = number D K n (ev H (pair x (plug n z u))) := by
  rw [pay,desk,ev_graph b,ev_graph c]

theorem rating (m : ModelsZF D) (dc : DC D) (d : K ∈ D) (k : K.IsOrdinal)
    (h : Assign D A K H) (p : n ∈ omegaZ) (t : z ∈ Cantor D) :
    Rated D A (length D K n) (desk D A K H n z) := by
  refine ⟨(lex_order m dc d k p).ordinal,?_⟩
  intro x b u c
  rw [pay_at b c]
  exact im_iff.mpr ⟨_,h.2 _ b _ (plug_mem m p t c),rfl⟩

end
end VerificationMaster.Goldberg
