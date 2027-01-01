import Goldberg.NameClosure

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

structure FullBook (D : Z) (φ : Form (Fin 2)) (dd : Dictionary) (key : TruthKey)
    (z R M G : Z) : Prop where
  target : M ∈ D
  graph : G ∈ D
  relations : R ∈ D
  parameters : Fn D dd.parameter
  simple : SimpleKeys D key
  seed : ev G dd.base = Cantor D
  allValues : ∀ y ∈ M, ∃ x ∈ Cantor D, ev G x = y
  data : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, pair x y ∈ R ↔ ev G y ∈ ev G x
  read : Reading φ z dd M (Cantor D) (ev G)
  table : CheckTable key (Cantor D) R M (ev G)

structure Sampled (D : Z) (dd : Dictionary) (key : TruthKey) (z M G I H : Z) : Prop where
  count : I ∈ CountableIn D (Cantor D)
  hull : Hull H M
  incl : Includes dd z I H (ev G dd.base)
  keys : HasKeys key I
  values : ∀ y, y ∈ H ↔ ∃ x ∈ I, ev G x = y

namespace FullBook
variable (o : FullBook D φ dd key z R M G)
include o

theorem input : z ∈ Cantor D := o.seed ▸ o.read.first.input

theorem onto : ∀ r ∈ Cantor D, ∃ x ∈ Cantor D, dd.parameter x = r := by
  intro r h
  exact o.read.onto r (o.seed.symm ▸ h)

theorem param (h : x ∈ Cantor D) : dd.parameter x ∈ Cantor D :=
  o.seed ▸ o.read.inside _ h

theorem val (h : x ∈ Cantor D) : ev G x ∈ M := (o.read.define _ h).2.1

theorem sample_prepare (m : ModelsZF D) (dc : DC D) (a : A ∈ CountableIn D (Cantor D)) :
    Prepare D (fun _ H =>
      Hull (H ∩ M) M ∧ A ⊆ H ∧
      dd.list ∈ H ∧ dd.extent ∈ H ∧ dd.top ∈ H ∧ dd.base ∈ H ∧ z ∈ H ∧
      omegaZ ∈ H ∧ codec D ∈ H ∧ graphOn (Cantor D) (ev G) ∈ H ∧
      graphOn (Cantor D) dd.parameter ∈ H) := by
  have c := m.power _ m.omega_mem
  have g := o.graph
  refine Prepare.both m dc (Language.prepare_hull m dc o.target o.read.first.trans)
    (Prepare.both m dc (Prepare.seed c a) ?_)
  exact Prepare.both m dc (Prepare.named m (mem_powers.mp o.read.history).1)
    (Prepare.both m dc (Prepare.named m (mem_powers.mp o.read.domain).1)
    (Prepare.both m dc (Prepare.named m (mem_powers.mp o.read.high).1)
    (Prepare.both m dc (Prepare.named m (mem_powers.mp o.read.seed).1)
    (Prepare.both m dc (Prepare.named m (mem_powers.mp o.input).1)
    (Prepare.both m dc (Prepare.named m m.omega_mem)
    (Prepare.both m dc (Prepare.named m (codec_old m))
    (Prepare.both m dc (Prepare.named m (graph_mem m c (q := ev G) (by model)))
      (Prepare.named m (graph_mem m c o.parameters)))))))))
end FullBook

end
end VerificationMaster.Goldberg
