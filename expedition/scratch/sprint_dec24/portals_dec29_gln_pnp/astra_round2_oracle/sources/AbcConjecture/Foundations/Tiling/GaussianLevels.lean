module

public import AbcConjecture.Foundations.Tiling.Splitting
public import AbcConjecture.Foundations.Models.PartiesVariablesAndSystems
import AbcConjecture.Foundations.Tiling.Realization
import AbcConjecture.Foundations.Tiling.GaussianLevels.JointLaw

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def twoVal (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussianTail (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace Framed
variable {r : HeightedRankFunction E E} (h : Framed r) (ρ : LengthRealization r)
include h

theorem rel_part (e : E) (b : ℝ) :
    ρ.M.rel (ρ.part e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianTail ‖e‖ b) := by
  obtain ⟨W⟩ := GaussianLevels.nonempty_window₂ h ρ
  rw [← GaussianLevels.ofReal_tail h, ← GaussianLevels.law_level_Ici h W, GaussianLevels.law_level,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem rel_part_inf (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.part ξ a ⟨0, 0⟩ ⊓ ρ.part η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (normalCorner p q s a b) := by
  obtain ⟨W⟩ := GaussianLevels.nonempty_window₂ h ρ
  have corner := Fil.jointLaw_Ici_prod_Ici (GaussianLevels.level h W ξ) (GaussianLevels.level h W η) a b
  rw [GaussianLevels.law2_level_eq_normalPair h W ξ η hp hq hs, GaussianLevels.level_step_inf, GaussianLevels.val_read W
      (le_inf (GaussianLevels.K_le_part ρ _ _ _) (GaussianLevels.K_le_part ρ _ _ _)) (inf_le_left.trans (GaussianLevels.part_le_plain ρ _ _ _)),
    normalPair, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (GaussianLevels.rel_part_ne_top h ρ ξ a 0)
    (ρ.M.rel_mono_left inf_le_left _)), ← corner]
  rfl

theorem twoCol (ξ : E) (β β' : ℝ) :
    r.ones (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = twoVal ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.exists_windowRealization
  obtain ⟨W⟩ := GaussianLevels.nonempty_window₂ h ρ
  have len := ρ.rel_high_low (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [LengthRealization.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [LengthRealization.low]
  rw [high, low, GaussianLevels.rel_two h W, GaussianLevels.law_level, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [twoVal, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem twoRow (ζ : E) (β β' : ℝ) :
    r.ones (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = twoVal ‖ζ‖ β β' := by
  rw [← h.flip.twoCol]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.flip_N _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.neg]

end Framed
end AbcFoundations.Tiling
