import Goldberg.SmallClosure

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
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}
variable {key : TruthKey}

def admissible (D : Z) (E : Z → Z → Z → Prop) (f g : Z → Z) :=
  (Cantor D).sep fun x => ∃ q ∈ Cantor D, trial D E f g (tape D x x x q)

theorem positive_set (m : ModelsZF D) (p : Positive D p₀) :
    (Cantor D).sep p₀ ∈ D := by
  obtain ⟨K,T,c,r⟩ := p
  let U := (Cantor D).sep fun x => ∃ t ∈ sequences D K, SuslinSelect.At T x ∅ t
  have l := c.old
  have k := sequences_in m c.labels
  have n := m.empty
  have e : (Cantor D).sep p₀ = U := by
    ext x
    rw [mem_sep,mem_sep]
    exact and_congr_right fun h => r _ h _ (empty_real m)
  rw [e]
  apply Rel.sep m (m.power _ m.omega_mem)
  unfold SuslinSelect.At
  model

theorem admissible_old (m : ModelsZF D) (p : Positive D (trial D E f g)) :
    admissible D E f g ∈ D := by
  let A := (Cantor D).sep (trial D E f g)
  have k : A ∈ D := positive_set m p
  have c := m.power _ m.omega_mem
  have e : admissible D E f g = (Cantor D).sep fun x =>
      ∃ q ∈ Cantor D, tape D x x x q ∈ A := by
    ext x
    rw [admissible,mem_sep,mem_sep]
    apply and_congr_right
    intro i
    apply exists_congr
    intro q
    apply and_congr_right
    intro j
    exact (mem_sep.trans (and_iff_right (tape_real m i i i j))).symm
  rw [e]
  have l := CodesAD.triple_fn m (natZ_mem m 0)
  apply Rel.sep m c
  let h := fun z => CodesAD.triple D (natZ 0) (left z) (right z)
  change Fn D h at l
  change Boundary.Rel D fun v : Unit → Z => ∃ q ∈ Cantor D,
    h (pair (h (pair (v ()) (v ()))) (h (pair (v ()) q))) ∈ A
  generalize h = h' at l ⊢
  repeat' first | apply l.use | modelStep

theorem admissible_qualified (m : ModelsZF D) :
    qualified D E u (admissible D E f g) f g := by
  intro x i l
  obtain ⟨a,_,b,r⟩ := mem_sep.mp i
  have q := (trial_iff m a a a b).mp r
  exact ⟨q.2.1,q.2.2.1,l ▸ q.2.2.2.1⟩

theorem admissible_of (m : ModelsZF D) (i : x ∈ Cantor D)
    (a : roster (f x) ⊆ Cantor D) (v : arg D x ∈ roster (f x))
    (b : g x ⊆ prod (roster (f x)) (roster (f x))) (h : E (arg D x) (f x) (g x)) :
    x ∈ admissible D E f g := by
  have w : omegaZ ∈ Cantor D := mem_powers.mpr ⟨m.omega_mem,fun _ t => t⟩
  have y := CodesAD.triple_old m m.omega_mem m.omega_mem m.omega_mem
  refine mem_sep.mpr ⟨i,_,y,(trial_iff m i i i y).mpr ⟨rfl,a,b,h,v,fun _ _ e => e,
    ⟨fun _ e => e,fun _ _ _ _ => Iff.rfl⟩,?_⟩⟩
  obtain ⟨l,k,r⟩ := CodesAD.find_cols m w w w
  intro i s j t
  rw [l,k,r]
  exact ⟨fun _ => num_mem m s t,fun _ => num_mem m s t,fun _ => num_mem m s t⟩

end
end VerificationMaster.Goldberg
