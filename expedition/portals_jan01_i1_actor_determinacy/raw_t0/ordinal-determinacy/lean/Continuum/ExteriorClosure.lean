import Continuum.FirstResidual
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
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

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

open UniversalDet.Successor
variable {Q T₁ : Z} {a₀ : Set Z}

local notation "S₀" => stages φ M
local notation "Sκ" => stages φ M κ


theorem closure_out (b : Basis M) (cnt : (M : Set Z).Countable) (l : ListsFrom M V ρ)
    (small : ρ < (S₀ 0).γ) (k : Λ ∈ M) (z : 0 < κ)
    (g : Forcing.Generic V (Sκ).P (Sκ).R G) :
    OrdinalClosed V (Sκ).P (sepOrder (Sκ).P (Sκ).R) ρ := by
  have d := Counted.layer φ b cnt k
  have u := bounded_closure b cnt l.width small k z (generic_restrict l.sub g)
  intro α le f hf h a
  have i : α.toZFSet ∈ M := by
    rcases le.eq_or_lt with e|r
    · rw [e]; exact l.width
    exact b.model.trans _ l.width (Ordinal.toZFSet_mem_toZFSet_iff.mpr r)
  have p := (Lists.idle l.outer.1 (l.sub l.width)).adjust (fun _ j => j) (Limit.Packing.sub le)
  exact u α le f (l.graphs d.carrier i hf h p) h a

theorem exterior_lists (b : Basis M) (cnt : (M : Set Z).Countable) (l : ListsFrom M V ρ)
    (small : ρ < (S₀ 0).γ) (k : Λ ∈ M) (z : 0 < κ)
    (g : Forcing.Generic V (Sκ).P (Sκ).R G) :
    ListsFrom V (extension V G) ρ := by
  have o := base_up (Counted.layer φ b cnt k).base l.outer.1 l.sub
  have i := l.sub l.width
  exact ⟨l.outer.1,o.zfc g l.outer.2,o.ground g,i,l.infinite,fun _ =>
    no_lists (sepOrder_base o) i (Coding.history l.outer i) (closure_out b cnt l small k z g)
      (sepOrder_generic o g)⟩

theorem actual_closure (b : Basis M) (cnt : (M : Set Z).Countable)
    (k : Λ ∈ M) : LiteralClosed M (Sκ).P (Sκ).R := by
  have d := Counted.layer φ b cnt k
  have y := fun j l => (Counted.old φ b cnt k j l).valid
  obtain ⟨C,a,w,p,t,c,_⟩ := Stages.modelsLayer M d y
  have cut : ∀ j ∈ C.cuts, Stages.Cut M S₀ j := fun _ h => ((c _).mp h).2
  have e := Frame.Levels.of_success cut y
  have h := w.closed e (t := d.frame.proj 0 d.top) (fun i hi => w.tail _ _ i bot_le hi)
  rw [p,t] at h
  exact h

end
end CanonicalContinuum.Long
