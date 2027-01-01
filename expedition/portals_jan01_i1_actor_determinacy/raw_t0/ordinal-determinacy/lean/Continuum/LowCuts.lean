import Continuum.LowSingle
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
local notation "KD" => rankIn K ε
open UniversalDet.Foundations UniversalDet.Comparison.Hull
open CanonicalContinuum.Reuse
open UniversalDet.Limit
variable {ρ μ : UniversalDet.Ord} {high : Bool} {φ ψ : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "WW" => Long.targetWidth high α β
local notation "RR" => Long.targetWidth high β δ
local notation "XX" => extension K H
structure Cut (V K M : Z) (ε : UniversalDet.Ord) : Prop where
  exterior : HighCut V ε
  inner : Reuse.Reflects K ε
  restored : Good M ε

theorem actual (b : Prepared V K ρ τ) (p : Long.Restores (Long.pres φ) U K H Q T)
    (h : η.toZFSet ∈ XX) : ∃ ε > η, Cut V K XX ε := by
  have a : Run V K ρ τ (Long.iteration φ) (Long.stages φ K) :=
    ⟨b,(Long.Counted.legal φ b.basis b.count).system,
      fun _ x => Long.Counted.realization φ b.basis b.count x.mem⟩
  obtain ⟨rfl,rfl⟩ := a.sys.same p.present.union (Limit.laws p.present.order)
  have y := p.present
  obtain ⟨ε,l,u⟩ := b.ranks _ ((points b.model).mpr (y.ordinals h))
  have z := a.cut u.2.1
  have d := a.estimates u.2.1 (y.prefix_generic z)
  exact ⟨ε,l,u.2.1.1,b.toInnerWorld.reflects u.2.1.1,
    reflected y z d,a.extendible y u⟩

theorem high_cuts (p : Long.Pair91 high V U α β δ φ ψ K G P R H Q T)
    (s : Supply V) (h : η.toZFSet ∈ XX) : ∃ ε > η, Cut V K XX ε := by
  obtain ⟨τ,f,g⟩ := two_grounds p.outer p.count s p.first p.second
  have y : Prepared V K WW τ := by
    rw [p.exactGround]
    cases high
    · exact f
    exact g
  exact actual y p.link.right h

theorem row (p : Long.Pair91 high V U α β δ φ ψ K G P R H Q T) :
    Next XX WW RR := by
  have a : Next V WW RR := by
    cases high
    · exact p.second
    exact p.third
  exact (p.longLists.successor p.before.width le_rfl).mp
    ((p.before.successor p.before.width le_rfl).mpr a)

theorem usable (p : Long.Pair91 high V U α β δ φ ψ K G P R H Q T)
    (s : Supply V) (h : η.toZFSet ∈ XX) :
    ∃ ε > η, Cut V K XX ε ∧ Columns.Ready XX RR ε := by
  have i := row p
  have n := p.longLists.outer
  have k : (max η RR).toZFSet ∈ XX := by
    rcases le_total η RR with u|u
    · rw [max_eq_right u]; exact i.mem
    rwa [max_eq_left u]
  obtain ⟨ε,z,e⟩ := high_cuts p s k
  obtain ⟨l,r⟩ := max_lt_iff.mp z
  exact ⟨ε,l,e,after n i (p.longLists.sub p.longLists.width) p.longLists.infinite
    (High.big n.1 e.restored.2) r⟩

end
end CanonicalContinuum.Low
