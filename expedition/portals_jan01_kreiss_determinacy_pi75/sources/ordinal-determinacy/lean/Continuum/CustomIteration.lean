import Continuum.CustomSeries
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {φ : Form (Fin 1)} {S₁ : Stages.Series} {i₁ j₁ : UniversalDet.Ord}
open UniversalDet.Stages

namespace Counted
variable (φ : Form (Fin 1)) (b : Basis M) (cnt : (M : Set Z).Countable)
include b cnt

theorem process : Family.Process (iteration φ) M (stages φ M) :=
  ⟨iteration_code φ,b.model,fun _ a => (built_at φ b cnt a).coded⟩

theorem old (a : A₀ ∈ M) : ∀ j < α, BuiltAt φ M j :=
  fun _ h => built_at φ b cnt (b.model.trans _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr h))

theorem layer (a : A₀ ∈ M) :
    Layer M (stages φ M) α (graphOn A₀ (Recurrence.process (iteration φ) M ∅))
      (stages φ M α).P (stages φ M α).R :=
  ⟨earlier_stages b cnt a (old φ b cnt a),stage_table b a (old φ b cnt a),
    (built_at φ b cnt a).law,((process φ b cnt).fields a).1,((process φ b cnt).fields a).2.1⟩

theorem closed (a : A₀ ∈ M) : LiteralClosed M (stages φ M α).P (stages φ M α).R := by
  have d := layer φ b cnt a
  have y := fun j l => (old φ b cnt a j l).valid
  obtain ⟨C,u,w,p,r,s,_⟩ := modelsLayer M d y
  have cut : ∀ j ∈ C.cuts, Stages.Cut M (stages φ M) j := fun _ h => ((s _).mp h).2
  have g := w.closed (Frame.Levels.of_success cut y) d.top_empty
  rwa [p,r] at g

theorem realization (a : A₀ ∈ M) :
    Realization M (stages φ M α).P (stages φ M α).R α (Reflected M) := by
  have d := layer φ b cnt a
  have y := fun j l => (old φ b cnt a j l).valid
  obtain ⟨C,u,w,p,r,s,code⟩ := modelsLayer M d y
  have cut : ∀ j ∈ C.cuts, Stages.Cut M (stages φ M) j := fun _ h => ((s _).mp h).2
  have direct : ∀ j ≤ d.frame.endPt, Reflected M j → j ∈ C.cuts :=
    fun _ h t => (s _).mpr ⟨h,(process φ b cnt).cut t⟩
  have k := w.concrete d.top_empty (d.literal code) cut direct y
  exact ⟨d.Point,inferInstance,d.frame,C,u,_,_,⟨k⟩,rfl,p,r⟩

theorem legal : Family.Legal (iteration φ) M (stages φ M) :=
  ⟨process φ b cnt,fun _ a => earlier_stages b cnt a (old φ b cnt a),
    fun _ a => (built_at φ b cnt a).hom,fun _ a => closed φ b cnt a⟩

end Counted

theorem complete (φ : Form (Fin 1)) : Family.Complete (iteration φ) :=
  fun M b c => ⟨stages φ M,Counted.legal φ b c,fun _ h => Counted.realization φ b c h.mem⟩

theorem system (φ : Form (Fin 1)) (b : Basis K) :
    ∃ S, Family.System (iteration φ) K S := (complete φ).universal.system b
end
end CanonicalContinuum.Long
