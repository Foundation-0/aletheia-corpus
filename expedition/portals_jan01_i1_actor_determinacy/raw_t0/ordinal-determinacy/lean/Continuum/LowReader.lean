import Continuum.LowWindow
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
open CanonicalContinuum.Positions CanonicalContinuum.Algebras
open UniversalDet.Comparison.Hull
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
include pair₀
omit pair₀ in
def Reader (χ : Form (Fin 2)) :=
  ∀ H M V α τ ε, Window H M V α τ ε →
    ∀ η : UniversalDet.Ord, η.toZFSet ∈ H → ∀ C ∈ H,
      Holds H χ ![η.toZFSet,C] ↔ C = result V α.toZFSet η.toZFSet

theorem opened (c : Cut V K XX ε) (l : RR < ε) (f : Forcing.Generic XX PC (reverse PC) F) :
    Window OH XX OV α WW ε := by
  have p := pair₀
  have z := p.longLists
  have n := (z.successor z.ground.omega_mem z.infinite).mp (first_inside p)
  exact window z.outer p.comparison.right.count f c.restored (ready_at p z c.inner.1 l)
    n (width p) ((row p).above z.outer.1 (z.sub z.width))

theorem recognized (mm : Reflection.MMPlusPlus V α) (c : Cut V K XX ε) (l : RR < ε)
    (f : Forcing.Generic XX PC (reverse PC) F) (r : Reader χ) :
    Recognizes V OH χ := by
  have p := pair₀
  have a := opened p c l f
  intro η i C h
  have y := low p.before.ground c.inner.1 ((a.ord η).mp i)
  exact (r _ _ _ _ _ _ a _ i C h).trans (by rw [(no_new p mm c.inner.1 l f y).1])

theorem family_in (c : Cut V K XX ε) (s : η < ε) : Berkeley.sets V Δ ∈ MD := by
  have p := pair₀
  have d := p.longLists
  have k := low d.ground c.inner.1 s
  have y := in_cut d.outer.1 c.restored.1 s
  have u := Width.full_rank d.outer.1 c.restored.1.2.1
  have a := d.sub (letters p (p.before.sub k))
  apply u.closed (u.base.power _ y) a
  intro x j
  have b := (Berkeley.mem_sets.mp j).1.1
  exact in_space.mpr ⟨b,u.closed y (d.outer.1.trans _ a j) b⟩

end
end CanonicalContinuum.Low
