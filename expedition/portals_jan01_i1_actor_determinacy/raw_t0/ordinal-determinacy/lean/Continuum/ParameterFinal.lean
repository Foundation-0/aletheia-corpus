import Continuum.ParameterAD
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

def LΓ (M : Z) := built M (realSets M)

theorem lc (m : ModelsZF M) : ModelsZF (LΓ M) :=
  Construct.model m (real_sets_od m).1 m.empty (real_sets_trans m)

theorem lc_ad (m : ModelsZF M) (a : Star.AD M) : Star.AD (LΓ M) := by
  have n₀ := lc m
  exact ad_down m n₀ (Construct.subset _ _ _)
    (fun _ i => n₀.trans _ (seed m (real_sets_od m).1) (reals_sub m i)) a

theorem constructible317 (m : ModelsZF M) (a : Star.AD M) (b : Base (LΓ M) P R)
    (g : Generic (LΓ M) P R G) (v₀ : ModelsZFC (extension (LΓ M) G)) :
    Geology.Ground (HOD (LΓ M)) (extension (LΓ M) G) ∧
    (∃ r ∈ extension (LΓ M) G, r ⊆ omegaZ ∧ r ∉ HOD (LΓ M)) ∧
    ¬ Obstruction.Often (extension (LΓ M) G) ∧ ¬ UniversalOD (extension (LΓ M) G) := by
  have f := generated m (real_sets_od m).1 (real_sets_trans m)
  have l := seed m (real_sets_od m).1
  have n₀ := lc m
  have e := generated_ground n₀ (n₀.adjoin l l) f b g v₀
  obtain ⟨r,i,h,z⟩ := TailGame.new_real n₀ (lc_ad m a _ (TailGame.defined n₀).1)
  have w : r ∉ HOD (LΓ M) := fun j => z (HOD.od j)
  have u₀ := Obstruction.fails_of_new_real e (b.ground g i) h w
  exact ⟨e,⟨_,b.ground g i,h,w⟩,u₀,fun z => u₀ (Obstruction.often v₀ z)⟩

theorem final_segment (a : ¬ Obstruction.Often V) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧ ∀ κ > α, Omega.Big V κ →
      ∃ A, IsPayoff V κ.toZFSet A ∧ OD V A ∧ ¬ WinnerIn V κ.toZFSet A := by
  unfold Obstruction.Often at a
  push Not at a
  exact a

end
end CanonicalContinuum.Parameters
