import Continuum.ParameterEscape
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

def realSets (M : Z) := space M (Collapse.reals M)
local notation "ℝ₀" => Collapse.reals M
local notation "Γ" => realSets M
local notation "I₀" => hereditary M (realSets M)
local notation "V₁" => extension (hereditary M (realSets M)) G

theorem real_sets_od (m : ModelsZF M) : OD M Γ := by
  have d : Def M IsOrdinal omegaZ := parameter m.omega_mem (isOrdinal_toZFSet _)
  exact od_iff.mpr ((d.power m).power m)

theorem reals_sub (m : ModelsZF M) : ℝ₀ ⊆ Γ :=
  fun _ i => in_space.mpr ⟨Star.trans_reals m _ i,(in_space.mp i).2⟩

theorem real_sets_trans (m : ModelsZF M) : (Γ).IsTransitive :=
  fun _ h _ i => reals_sub m ((in_space.mp h).1 i)

theorem real_sets_in (m : ModelsZF M) : Γ ∈ I₀ := by
  have d := real_sets_od m
  have z₀ := real_sets_trans m
  apply introduce m d.1 ((od_iff.mp d).enlarge (fun _ h => .inl h))
  intro x h
  exact (hereditary_iff m).mpr ⟨_,d.1,z₀,h,
    fun _ i => parameter (m.trans _ d.1 i) (.inr i)⟩

theorem real_model (m : ModelsZF M) : ModelsZF I₀ ∧ Collapse.reals I₀ = ℝ₀ := by
  have t := (core m (real_sets_od m)).inner
  refine ⟨t,?_⟩
  ext x
  rw [Collapse.reals,Collapse.reals,in_space,in_space]
  exact ⟨fun ⟨s,h⟩ => ⟨s,sub h⟩,fun v => ⟨v.1,t.trans _ (real_sets_in m) (reals_sub m (in_space.mpr v))⟩⟩

theorem real_sets317 (m : ModelsZF M) (a : Star.AD M) (b : Base I₀ P R)
    (g : Generic I₀ P R G) (v₀ : ModelsZFC V₁) :
    Geology.Ground (HOD M) V₁ ∧ (∃ r ∈ V₁, r ⊆ omegaZ ∧ r ∉ HOD M) ∧
    ¬ Obstruction.Often V₁ ∧ ¬ UniversalOD V₁ := by
  obtain ⟨r,i,h,z⟩ := TailGame.new_real m (a _ (TailGame.defined m).1)
  have k := real_sets_in m
  have o := real_sets_od m
  have e := (real_model m).1.trans _ k (reals_sub m (in_space.mpr ⟨h,i⟩))
  have w : r ∉ HOD M := fun j => z (HOD.od j)
  exact ⟨ground317 m o k b g v₀,⟨_,b.ground g e,h,w⟩,missing317 m o k b g v₀ e h w⟩

end
end CanonicalContinuum.Parameters
