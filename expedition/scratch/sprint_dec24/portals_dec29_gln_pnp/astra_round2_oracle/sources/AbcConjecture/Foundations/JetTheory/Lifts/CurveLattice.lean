module

public import AbcConjecture.Foundations.HarderNarasimhan.Defs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

def InRange {L : Type*} [RkLat L] (z : Fil L) (R : ℝ) : Prop := z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def OnMesh {L : Type*} [RkLat L] (z : Fil L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ InRange z R

variable {K : Type} [Field K] [Infinite K]

structure CurveLat (M : FiniteLengthSystem.{0} K) (hM : M.mass = 1) where
  S : Type
  [rk : RkLat S]
  mass_S : mass S = 1
  ev : K → S →o M.Sub Unit
  val_ev : ∀ s x, val (ev s x) = val x
  ev_top : ∀ s, ev s ⊤ = ⊤
  cst : BoundedLatticeHom (M.Sub Unit) S
  ev_cst : ∀ s U, ev s (cst U) = U
  dg : S → ℝ≥0∞
  degree_const₃ : ∀ U, dg (cst U) = 0
  degreeLowerSemicontinuous : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞), Tendsto (fun i => ValLat.d1 (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤ dg x + dg y
  push : ∀ φ : M.toPP.Hom M.toPP, (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := M) (φ.app ι A) = FiniteLengthSystem.lg A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧ (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : HarderNarasimhan.Data M k), ∃ h : Fil S,
    (∀ s a, ev s (h.step a) = ((D.h hM).fib (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).dg ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = Fil.ind (U v)) →
      (∀ v, D.g v = HarderNarasimhan.nodeMat (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ ip (Fil.ind x) h
attribute [instance] CurveLat.rk

namespace CurveLat
variable {M : FiniteLengthSystem.{0} K} {hM : M.mass = 1} (L : CurveLat M hM)
def evF (s : K) (ξ : Fil L.S) : M.F := Fil.mapVal (L.ev s) (L.val_ev s) (L.ev_top s) ξ
def dgF (ξ : Fil L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem val_cst (U : M.Sub Unit) : val (L.cst U) = val U := by rw [← L.val_ev 0, L.ev_cst]
def constCurve (x : M.F) : Fil L.S :=
  Fil.mapVal (⟨L.cst, OrderHomClass.mono L.cst⟩ : M.Sub Unit →o L.S) L.val_cst L.cst.map_top' x
variable {ι : Type} [Fintype ι]
def PenalizedMeanSquareDistance (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Fil L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.evF (ν i) ξ) ^ 2) / 2 + ϑ * (L.dgF ξ).toReal
def MeanInnerSubDegree (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Fil L.S) : ℝ :=
  (𝔼 i, ip (z i) (L.evF (ν i) ξ)) - ϑ * (L.dgF ξ).toReal
def IsMin (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Fil L.S) : Prop :=
  L.dgF ξ ≠ ∞ ∧ ∀ ζ, L.dgF ζ ≠ ∞ → L.PenalizedMeanSquareDistance ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.PenalizedMeanSquareDistance ν ϑ z ζ
end CurveLat

open Classical in
def Spread {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end AbcFoundations.JetTheory
