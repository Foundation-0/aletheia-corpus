import Continuum.LowChecks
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
include pair₀
theorem width : α ≤ WW := by
  cases high
  · exact le_rfl
  exact (pair₀.second.above pair₀.outer.1 pair₀.first.mem).le

theorem width_step : Next V WW RR := by
  cases high
  · exact pair₀.second
  exact pair₀.third

theorem low_order (e : E₀ ∈ K) : PC = Low.conditions V (Ordinal.toZFSet RR) E₀ :=
  (identical pair₀.longLists (row pair₀) e).trans
    (identical pair₀.before (width_step pair₀) e).symm

theorem ready_at (a : ListsFrom K M WW) (e : E₀ ∈ K) (l : RR < ε) :
    Columns.Ready M RR ε := by
  have t := pair₀.before
  have u := (t.successor t.width le_rfl).mpr (width_step pair₀)
  have r := (a.successor a.width le_rfl).mp u
  have i := a.sub a.width
  exact (Rows.after a.outer.1 i a.infinite (Coding.history a.outer i) r).ready a.outer.1 (a.sub e) l

theorem check_names (s : Seeds.Stable V α) (e : E₀ ∈ K) (l : RR < ε) (y : Y₀ ∈ V) :
    Checks K V XX PC (reverse PC) WW α η := by
  rw [low_order pair₀ e]
  intro X x
  have p := pair₀
  have k := p.link.right
  obtain ⟨b,A,S,t,c,z⟩ := bounded_name k.present k.cuts x
  obtain ⟨a,i,r,u,g,d,v,_⟩ := Positions.conditions p c
  refine ⟨PrefixWorld V H A,extension_countable p.count _,d z,?_⟩
  intro F f
  have w := ready_at p p.before e l
  have q := width_step p
  have j := q.above p.outer.1 (p.before.sub p.before.width)
  have h := compose_lists p.before v
  have o := (v.successor v.width le_rfl).mp q
  have eq := identical v o (p.before.sub e)
  have m : Reflection.World V α := ⟨p.outer,p.count,p.large,p.first⟩
  refine ⟨?_,stable_product m s a i r u g (base w) (top w)
    (directed_bound w ((width p).trans_lt j)) (literal w) f y⟩
  rw [← eq] at f
  exact compose_lists h (lists (ready_at p h e l) v.outer f p.before.infinite j)

end
end CanonicalContinuum.Low
