import Continuum.LowAuxiliary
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
variable {ℓ ℓ₀ ℓ₁ : Language} {ξ θ : Form (Fin 2)}
local notation "RD" => rankIn M ε
local notation "RJ" => rankIn J ε
structure Library (H M V J : Z) (α τ ε : UniversalDet.Ord) (ℓ₀ ℓ : Language) : Prop where
  win : Window H M V α τ ε
  cut : Reuse.Reflects M ε
  old : Describes ℓ₀ M (Long.bare J)
  current : Describes ℓ H (Long.bare (rankIn J ε))
  model : ModelsZF J
  ords : ∀ η : UniversalDet.Ord, η.toZFSet ∈ M → η.toZFSet ∈ J

namespace Library
variable (v₀ : Library H M V J α τ ε ℓ₀ ℓ)
include v₀

theorem setup : Long.Setup M J τ.toZFSet :=
  Long.setup v₀.win.old.outer v₀.old v₀.model.trans
    v₀.win.lists.width (isOrdinal_toZFSet _)

theorem tiny (k : I ∈ RD) (o : I.IsOrdinal) : Long.Setup RD RJ I :=
  Long.setup v₀.win.old.base (restrict_description v₀.old v₀.cut)
    (rankIn_trans v₀.model.trans _) k o

theorem height (l : η < ε) : Δ ∈ J := v₀.ords η (v₀.win.old.sub (v₀.win.ordinal l))

omit v₀ in
theorem same_rank (l : η < ε) : rankIn RJ η = rankIn J η := by
  ext z
  rw [rankIn_iff,rankIn_iff,rankIn_iff]
  exact and_congr_left fun k => and_iff_left (k.trans l)

theorem has_rank (l : η < ε) : rankIn J η ∈ RD := by
  have e := v₀.win.ordinal l
  have a := v₀.tiny e (isOrdinal_toZFSet _)
  rw [← same_rank l]
  exact a.ranks _ e

theorem in_j (l : η < ε) : rankIn J η ∈ RJ :=
  rankIn_iff.mpr ⟨v₀.model.rank_mem (v₀.height l),(rankIn_iff.mp (v₀.has_rank l)).2⟩

theorem evaluate (φ : Form (Fin 2)) (y : Y ∈ RD) (x : X ∈ RD) :
    Holds H (ℓ.restrict φ) ![Y,X] ↔ Holds J φ ![Y,X] := by
  have h : InModel RD ![Y,X] := by intro i; fin_cases i; exact y; exact x
  have u := restrict_description v₀.old v₀.cut
  exact (Language.holds_restrict v₀.current φ _ (fun i => v₀.win.sides.up (h i))).trans
    ((Language.holds_restrict u φ _ h).symm.trans
      ((finite_transfer v₀.cut.2.2 (ℓ₀.restrict φ) h).trans
        (Language.holds_restrict v₀.old φ _ (fun i => v₀.win.old.sub (h i)))))

end Library

end
end CanonicalContinuum.Low
