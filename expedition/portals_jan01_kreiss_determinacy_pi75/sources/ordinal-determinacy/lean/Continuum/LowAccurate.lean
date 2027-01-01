import Continuum.LowLevels
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}
variable {ξ : Form (Fin 2)} (r₀ : Sound D H V) (a₀ : Interprets D H C F ξ)
  (m₀ : X ∈ D) (f₀ : F ∈ D)
include r₀ a₀ m₀ f₀
theorem levels_iff (d : A₀ ∈ D) :
    Levels ξ H omegaZ C X A₀ L ↔ Accurate H X F A₀ L := by
  have b := r₀.inner
  constructor
  · intro t β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro i
      have z := b.trans _ d i
      have k : Accurate H X F β.toZFSet L := by
        intro η j
        exact ih η (Ordinal.toZFSet_mem_toZFSet_iff.mp j) ((isOrdinal_toZFSet α).isTransitive _ i j)
      have y := r₀.up (stage_value b m₀ f₀ z).1
      have e : ∀ Y ∈ H, pair β.toZFSet Y ∈ L → Y = Construct.stage X F β := by
        intro Y h l
        ext x
        have u := earlier_iff (x := x) r₀ a₀ m₀ f₀ z k
        exact ⟨fun j => u.mp ((t.2 _ i Y h l x (r₀.trans _ h j)).mp j),
          fun j => (t.2 _ i Y h l x (r₀.trans _ y j)).mpr (u.mpr j)⟩
      obtain ⟨Y,h,l⟩ := t.1 _ i
      obtain rfl := e Y h l
      exact fun _ p => ⟨e _ p,fun w => w.symm ▸ l⟩
  intro p
  constructor
  · intro i j
    obtain ⟨β,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
    have y := r₀.up (stage_value b m₀ f₀ (b.trans _ d j)).1
    exact ⟨_,y,(p _ j _ y).mpr rfl⟩
  intro i j Y h l x _
  obtain ⟨β,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
  obtain rfl := (p _ j Y h).mp l
  exact (earlier_iff r₀ a₀ m₀ f₀ (b.trans _ d j)
    (fun _ i => p _ ((isOrdinal_toZFSet α).isTransitive _ j i))).symm

theorem levels_exist (d : A₀ ∈ D) : ∃ L ∈ H, Levels ξ H omegaZ C X A₀ L := by
  have b := r₀.inner
  have o := isOrdinal_toZFSet α
  obtain ⟨L,l,t⟩ := Recurrence.exists_history Construct.rule_code b (b.ordered m₀ f₀) o d
  refine ⟨_,r₀.up l,(levels_iff r₀ a₀ m₀ f₀ d).mpr ?_⟩
  intro β i Y _
  obtain ⟨Z₀,z,h⟩ := t.entry b i
  have k := t.value b o d l h
  obtain ⟨y,q⟩ := stage_value b m₀ f₀ (b.trans _ d i)
  obtain rfl := k.unique b (isOrdinal_toZFSet β) z y q
  exact ⟨fun e => t.unique e h,fun e => e.symm ▸ h⟩

end
end CanonicalContinuum.Low
