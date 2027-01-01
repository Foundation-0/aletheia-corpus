import Goldberg.DeskTuple

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

def writes (D U M X z T I H x y : Z) :=
  document D U M (indexAt D x) (Language.tuple (frame X z T I H x)) X y

theorem Desk.writes_rel [Fintype α] (d : Desk D U) (l : Fn U (indexAt D))
    (j u z t i h x y : α) :
    Boundary.Rel U (fun v => writes D U (v j) (v u) (v z) (v t) (v i) (v h) (v x) (v y)) := by
  apply (d.frame u z t i h x).subst
    (P := fun v w => document D U (v j) (indexAt D (v x)) w (v u) (v y))
  apply (l.use (Tm.var (some x))).subst
    (P := fun v p => document D U (v (some j)) p (v none) (v (some u)) (v (some y)))
  exact d.document_rel _ _ _ _ _

theorem index_zf (m : ModelsZF D) : Fn D (indexAt D) :=
  col_fn m (natZ_mem m 1)

theorem index_hc (m : ModelsZF D) (dc : DC D) : Fn (hereditary D) (indexAt D) :=
  ht_col m dc (Tm.const (ht_index m 1)) (Tm.var ())

theorem Origin.frame_in (o : Origin φ M X z T I H) (b : x ∈ X) :
    InModel M (frame X z T I H x) := by
  intro i
  fin_cases i
  · exact o.seed
  · exact o.trans _ o.seed o.input
  · exact o.display o.top
  · exact o.time
  · exact o.book
  exact o.trans _ o.seed b

theorem Origin.writes_iff (o : Origin φ M X z T I H) (m : ModelsZF D) (d : Desk D U)
    (a : M ∈ U) (b : x ∈ X) :
    writes D U M X z T I H x y ↔ NamesOne M ((alphabet D).naming x) (frame X z T I H x) y :=
  d.document_iff m a (o.frame_in b)
end
end VerificationMaster.Goldberg
