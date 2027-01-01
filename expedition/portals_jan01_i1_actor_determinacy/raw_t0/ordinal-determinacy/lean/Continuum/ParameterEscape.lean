import Continuum.TailMissing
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

theorem itself (m : ModelsZF M) : Core M M :=
  ⟨m,m,fun _ i => i,fun _ h => (HOD.od h).1,fun _ o _ => o.1⟩

theorem generated_ground (m : ModelsZF M) (k : T ∈ M) (d : ∀ x ∈ M, Def M (Params T) x)
    (b : Base M P R) (g : Generic M P R G) (w : ModelsZFC (extension M G)) :
    Geology.Ground (HOD M) (extension M G) :=
  (itself m).reduction (Geology.class_self _ _) k d b g w

theorem generated_self (m : ModelsZFC M) (k : T ∈ M) (d : ∀ x ∈ M, Def M (Params T) x) :
    Geology.Ground (HOD M) M := by
  obtain ⟨_,_,_,_,b,g,e⟩ := Validation.self m
  have h := generated_ground m.1 k d b g (b.zfc g m.2)
  rwa [← e] at h

/-- A fixed arbitrary set of individual parameters does not suffice. -/
theorem escapes (m : ModelsZFC M) (u₀ : UniversalOD M) (k : T ∈ M) :
    ∃ x ∈ M, ¬ Def M (Params T) x := by
  obtain ⟨r,a,h,w⟩ := TailGame.universal m.1 u₀
  by_contra! t
  exact Obstruction.fails_of_new_real (generated_self m k t) a h w (Obstruction.often m u₀)

theorem ranks317 (m : ModelsZFC M) (u₀ : UniversalOD M) (k : Δ ∈ M) :
    ∃ x ∈ M, ¬ Def M (Params (rankIn M η)) x :=
  escapes m u₀ (m.1.rank_mem k)

theorem no_generated_ad (m : ModelsZF M) (k : T ∈ M) (d : ∀ x ∈ M, Def M (Params T) x)
    (a : Star.AD M) (b : Base M P R) (g : Generic M P R G)
    (w : ModelsZFC (extension M G)) : ¬ Obstruction.Often (extension M G) := by
  obtain ⟨r,i,h,z⟩ := TailGame.new_real m (a _ (TailGame.defined m).1)
  exact Obstruction.fails_of_new_real (generated_ground m k d b g w)
    (b.ground g i) h (fun t => z (HOD.od t))

end
end CanonicalContinuum.Parameters
