import Goldberg.FiniteRange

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

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

theorem Origin.finite_graphs (o : Origin φ M X z T I H) (r : X.IsTransitive)
    (c : HasDoublets X) : FiniteGraphs M := by
  have h := o.first.1.1
  rcases (mem_strata (o.ord.mem o.top)).mp h with k|⟨j,u,_⟩
  · exact (mem_irrefl _ k).elim
  intro f g b
  let q := fun i : Fin (b+1) => ({natZ i.val,natZ (f i.val)} : Z)
  have e : InModel (strata X j) q := fun _ =>
    mem_stage.mpr (.inl (c _ (natZ_in_omega _) _ (natZ_in_omega _)))
  have v : ZFSet.range q ∈ ev H T := by
    rw [o.stages _ o.top,mem_strata (o.ord.mem o.top)]
    exact .inr ⟨_,u,range_def (Construct.trans r _) e⟩
  refine ⟨_,o.trans _ (o.old o.top) v,?_,fun i l => (cell_iff f g b i _).mpr ⟨l,rfl⟩⟩
  intro x i y l z k a d
  obtain ⟨m,rfl⟩ := omegaZ_cases i
  obtain ⟨n,rfl⟩ := omegaZ_cases l
  obtain ⟨p,rfl⟩ := omegaZ_cases k
  rw [((cell_iff f g b m n).mp a).2,((cell_iff f g b m p).mp d).2]

theorem Origin.unpack (o : Origin φ M (Cantor D) z T I H) (m : ModelsZF D) :
    Unpacks D M (Cantor D) :=
  unpacks m (o.finite_graphs (cantor_transitive m) (real_doublets m))
    (o.trans _ o.seed (mem_powers.mpr ⟨m.omega_mem,fun _ i => i⟩)) (fun _ i => i)
end
end VerificationMaster.Goldberg
