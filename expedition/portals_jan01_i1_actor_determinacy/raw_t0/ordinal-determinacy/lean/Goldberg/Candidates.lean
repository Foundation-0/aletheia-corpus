import Goldberg.MakeMarks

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
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}

def agreesOn (N R S : Z) :=
  ∀ x ∈ roster N, ∀ y ∈ roster N, pair x y ∈ R ↔ pair x y ∈ S

def conforms (N H s : Z) := ∀ i ∈ omegaZ, ev s i = ev H (ev N i)

def candidates (D L A R H u : Z) (f g : Z → Z) := (board D L).sep fun a =>
  left a ∈ A ∧ arg D (left a) = u ∧
  agreesOn (f (left a)) (g (left a)) R ∧ conforms (f (left a)) H (right a)

theorem roster_fn (m : ModelsZF D) : Fn D roster := by
  unfold Fn roster
  apply Tm.image m (Tm.const m.omega_mem)
  model

theorem candidates_old (d : Bound D L) (v : Fn D f) (w : Fn D g)
    (a : A ∈ D) (r : R ∈ D) (l : H ∈ D) (i : u ∈ Cantor D) :
    candidates D L A R H u f g ∈ powers D (board D L) := by
  have m := d.zf
  have x := (mem_powers.mp i).1
  have o := m.omega_mem
  have y := roster_fn m
  have t := (arg_cont (A₀ := fun _ => True) m).1
  refine mem_powers.mpr ⟨?_,sep_subset⟩
  apply Rel.sep m (m.product (m.power _ o) (sequences_in m d.label))
  unfold agreesOn conforms left right
  generalize arg D = l' at t ⊢
  generalize roster = r' at y ⊢
  repeat' first | apply t.use | apply v.use | apply w.use | apply y.use | modelStep

theorem conforms.takes (e : conforms N H s) (v : conforms M H t)
    (r : agreesOn N S R) (u : roster N ⊆ J) (l : Decreases J R L H) :
    Takes N S s M t := by
  refine ⟨?_,?_⟩
  · intro i a j b k
    rw [e _ a,e _ b,k]
  intro i a j b
  have h : ev N i ∈ roster N := im_iff.mpr ⟨_,a,rfl⟩
  have g : ev N j ∈ roster N := im_iff.mpr ⟨_,b,rfl⟩
  rw [e _ a,e _ b,v _ b]
  exact ⟨fun k => l.2 _ (u h) _ (u g) ((r _ h _ g).mp k),fun k => by rw [k]⟩

theorem agreesOn.preserves (h : agreesOn N R T) (k : agreesOn M S T)
    (t : roster N ⊆ roster M) : Preserves N R M S :=
  ⟨t,fun _ i _ j => (h _ i _ j).trans (k _ (t i) _ (t j)).symm⟩

end
end VerificationMaster.Goldberg
