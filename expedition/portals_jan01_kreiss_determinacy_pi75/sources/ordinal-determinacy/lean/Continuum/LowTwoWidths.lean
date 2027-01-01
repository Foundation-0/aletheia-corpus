import Continuum.LowWidth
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
open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
open UniversalDet.Foundations
open CanonicalContinuum.Positions
variable {ρ : UniversalDet.Ord}
local notation "I₀" => ρ.toZFSet
local notation "Y₀" => η.toZFSet
variable {high : Bool} {φ ψ : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "WW" => Long.targetWidth high α β
local notation "RR" => Long.targetWidth high β δ
local notation "XX" => extension K H
local notation "PC" => Low.conditions (extension K H) (Ordinal.toZFSet RR) E₀
variable (pair₀ : Long.Pair91 high V U α β δ φ ψ K G P R H Q T)
local notation "OV" => extension XX F
local notation "OH" => Star.hereditary OV (Ordinal.toZFSet RR)
local notation "MD" => rankIn XX ε
open CanonicalContinuum.Algebras
local notation "JV" => Expanded.carrier (Berkeley.N V)
local notation "JD" => rankIn JV ε
variable {ξ θ : Form (Fin 2)} {ℓ ℓ₀ : Language}
include pair₀
theorem row_gap : WW < RR :=
  (width_step pair₀).above pair₀.outer.1 (pair₀.before.sub pair₀.before.width)

theorem before_gap (l : RR < ε) : β < ε := by
  cases high
  · exact l
  exact ((pair₀.third.above pair₀.outer.1 pair₀.second.mem).trans l)

theorem second_inside : Next XX α β := by
  have p := pair₀
  have s := p.before
  have k := first_inside p
  have i := width p
  exact (p.longLists.successor k.mem i).mp ((s.successor k.mem i).mpr p.second)

theorem width_named {o : Form (Fin 1)} (v : Window OH XX OV α WW ε)
    (c : Cut V K XX ε) (l : RR < ε)
    (b : ∀ H : Z, H.IsTransitive → omegaZ ∈ H → ∀ α β, Next H Ω₀ α → Next H α β →
      Long.Specifies o H (Long.targetWidth high α β).toZFSet) :
    Long.Specifies o OH (Ordinal.toZFSet WW) :=
  b _ v.sides.trans (v.sides.up v.sides.inner.omega_mem) α β v.first
    (v.second c.restored.1 (second_inside pair₀) (before_gap pair₀ l))

theorem collection (mm : Reflection.MMPlusPlus V α) (t : Weak.Universal JV)
    (c : Cut V K XX ε) (l : RR < ε) (f : Forcing.Generic XX PC (reverse PC) F)
    (j : Describes ℓ OH (Long.bare JD)) :
    (∃ ℓ₀, Library OH XX OV JV α WW ε ℓ₀ ℓ) ∧
    K = Long.world XX JV (Ordinal.toZFSet WW) ∧ Recovered V K XX := by
  have p := pair₀
  have z := terminal p t
  obtain ⟨θ,d⟩ := Reflection.note92
  have q := (d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p mm).2.1
  obtain ⟨ℓ₀,b⟩ := Algebras.uniform θ
  have a := b _ _ z.same q
  have r : Library OH XX OV JV α WW ε ℓ₀ ℓ :=
    ⟨opened p c l f,c.restored.1,a,j,z.same.inner,
      fun η h => z.inner.ordinals _ ((z.ords η).mpr h) (isOrdinal_toZFSet _)⟩
  exact ⟨⟨_,r⟩,p.exactGround.trans
    (same_world p.before p.longLists z.sub z.setup r.setup z.ords),recover93 z p.longLists q⟩

end
end CanonicalContinuum.Low
