/- Reading edition
Restricts chain gluing data to a selected auxiliary coordinate with an empty auxiliary
family and proves that nondegeneracy and scale admissibility persist.
-/

module
public import P.AuxiliaryBounds.F.FieldCopySumsOverGaloisTwists
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.ZeroEstimates.B.BackwardRecurrenceBoundsAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace ZeroEstimates.Field.ChainGluingData.CoordinateRestriction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem nondegenerate_pair_swap {Γ₁ Γ₂ GammaC GammaD : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype GammaC] [Fintype GammaD]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup GammaC] [AddCommGroup GammaD] {N : ℕ}
    (A : SampleDomain → Γ₁) (B : SampleDomain → Γ₂) (C : SampleDomain → GammaC) (modulus5 : ℕ → SampleDomain → GammaC) (baseCondition3 : ℕ → SampleDomain → GammaD)
    (h : Uniform2 fun ω => (A ω, B ω, C ω, fun i : Fin N => (modulus5 i ω, baseCondition3 i ω))) (j : ℕ) (hj : j < N) :
    Uniform2 fun ω => (A ω, B ω, modulus5 j ω, fun i : Fin 0 => (modulus5 i ω, baseCondition3 i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × GammaC × (Fin N → GammaC × GammaD) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × GammaC × (Fin 0 → GammaC × GammaD)))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (uniform_fibers_surjective_add_hom f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end ZeroEstimates.Field.ChainGluingData.CoordinateRestriction2

namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem nondegenerate_selected_coordinate (j : ℕ) (hj : j < G.N) :
    Uniform2 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.modulus5 j ω, fun i : Fin 0 => (G.modulus5 i ω, G.baseCondition3 i ω)) :=
  CoordinateRestriction2.nondegenerate_pair_swap _ G.Z G.R G.modulus5 G.baseCondition3 G.exists_uniform_multiplier_of_lifts j hj

def restrictToCoordinate (j : ℕ) (hj : j < G.N) : ChainGluingData b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  instFintype6 := G.instFintype6
  instDecidableEq6 := G.instDecidableEq6
  π := G.π
  lowerScale := G.lowerScale
  law := G.law
  hECondition3 := G.hECondition3
  hOneLeLowerScale := G.hOneLeLowerScale
  houseBound3 := G.houseBound3
  le_u := G.le_u
  hScaleProductLeBZero := G.hScaleProductLeBZero
  hQZeroPowDvdBZero := G.hQZeroPowDvdBZero
  X := G.X
  Z := G.Z
  R := G.modulus5 j
  modulus5 := G.modulus5
  baseCondition3 := G.baseCondition3
  exists_uniform_multiplier_of_lifts := G.nondegenerate_selected_coordinate j hj

theorem nondegenerate_x_coord {k : ℕ} (hk : k < G.n) : Uniform2 (G.X k) :=
  RecurrenceIndependence.nondegenerate_coord6 G hk

end ZeroEstimates.Field.ChainGluingData

namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AdmissibleScale.restrictToCoordinate {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet} {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint}
    {p₀ : Place2 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.restrictToCoordinate j hj).AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.compat13, h.hPEqQ, h.hIotaVanish, h.hLogQBound5, h.levelLe, h.card_le, h.hPowerLower5, h.ratio_le_tau, h.local_witness, h.hScaleLeModulusPow, h.size_le, h.hEZeroPos,
    h.share, h.hScaledErrorLe2, h.hOneLeGZero, h.hLogRatioLeT2, h.hGrowthLeG, h.hErrorBudget2, h.hSquareGrowthLeG⟩

end ZeroEstimates.Field.ChainGluingData
