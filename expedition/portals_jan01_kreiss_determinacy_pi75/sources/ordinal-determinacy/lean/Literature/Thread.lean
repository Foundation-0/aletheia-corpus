import Literature.Chain
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

namespace Chain
variable (q : Chain D C H T Q)
include q

theorem at_time (n : ℕ) : ev Q (natZ n) ∈ C :=
  (mem_inter.mp (value q.2.1 (natZ_in_omega n))).1

theorem down {n k : ℕ} (a : n ≤ k) : ev Q (natZ k) ⊆ ev Q (natZ n) := by
  induction a with
  | refl => exact fun _ a => a
  | step h ih => exact fun _ b => ih (q.2.2.1 _ b)

end Chain

theorem thread (m : ModelsZF D) (ad : AD D) (u : IsMeasure D I U) (p : P ∈ D)
    (q : Chain D (pos D U P) H T Q) :
    ∃ b ∈ I, ∃ z ∈ D, IsFunc omegaZ (Cantor D) z ∧
      ∀ n : ℕ, ev z (natZ n) ∈ ev Q (natZ n) ∧ ev P (ev z (natZ n)) = b := by
  have old := q.1
  have l (i) (a : i ∈ omegaZ) := (mem_sep.mp (mem_inter.mp (value q.2.1 a)).1)
  have r := AE.count m u (omega_small m (X := omegaZ) (fun _ a => a))
    (P := fun n i => i ∈ im (ev Q n) (ev P)) (by uniform)
    (fun _ a => ⟨_,(l _ a).2,fun _ b => b⟩)
  obtain ⟨b,k,w⟩ := r.get u
  have y := m.trans _ (dom u) k
  let g := fun i => (ev Q i).sep fun x => ev P x = b
  have f : Fn D g := by unfold g; uniform
  have o := m.omega_mem
  have a : ChoiceGame.RealFamily D (graphOn omegaZ g) := by
    refine ⟨graph_mem m o f,graph_fn ?_,?_⟩
    · intro i hi
      exact mem_powers.mpr ⟨f.val (m.trans _ o hi),fun _ e =>
        (mem_powers.mp (l _ hi).1).2 (mem_sep.mp e).1⟩
    intro i hi
    rw [ev_graph hi]
    obtain ⟨x,v,z⟩ := im_iff.mp (w i hi)
    exact ⟨_,mem_sep.mpr ⟨v,z⟩⟩
  obtain ⟨z,h,j,t⟩ := ad_real_choice m ad a
  refine ⟨b,k,z,h,j,fun n => ?_⟩
  have e := t _ (natZ_in_omega n)
  rw [ev_graph (natZ_in_omega n)] at e
  exact mem_sep.mp e

end Fusion

end
end UniversalDet.Literature
