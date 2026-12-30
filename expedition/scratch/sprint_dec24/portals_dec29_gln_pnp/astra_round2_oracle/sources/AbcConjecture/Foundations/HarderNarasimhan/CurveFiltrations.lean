module

public import AbcConjecture.Foundations.HarderNarasimhan.LatticeMaps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

abbrev CurveFiltration (Λ : Lev K) (M : FiniteLengthSystem.{0} K) := Fil (Cv Λ M)

namespace CurveFiltration
def fib (ξ : CurveFiltration Λ M) (s : OnePoint K) : M.F := Fil.mapVal (Cv.ev s) (Cv.val_ev s) (Cv.top_ev s) ξ
theorem val_cst (S : M.Sub Unit) : val (Cv.cst Λ S) = val S := rfl
def cst (Λ : Lev K) (z : M.F) : CurveFiltration Λ M :=
  Fil.mapVal (⟨Cv.cst Λ, OrderHomClass.mono (Cv.cstHom Λ M)⟩ : M.Sub Unit →o Cv Λ M) val_cst Cv.cst_top z
def con (s : OnePoint K) (z : M.F) (ξ : CurveFiltration Λ M) : ℝ := Fil.choquet (Cv.con s z) ξ
def IntegratedDegree (ξ : CurveFiltration Λ M) : ℝ≥0∞ := ∫⁻ a, Cv.dg (ξ.step a)
def HasFiniteCurveDegree (ξ : CurveFiltration Λ M) : Prop := ξ.IntegratedDegree ≠ ∞
def dg (ξ : CurveFiltration Λ M) : ℝ := ξ.IntegratedDegree.toReal
def Deg (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : CurveFiltration Λ M) : ℝ := ∑ v ∈ N, con v (z v) ξ - ξ.dg
def hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (ξ : CurveFiltration Λ M) : CurveFiltration Λ N :=
  Fil.mapVal (Cv.hom φ hφ) (Cv.val_hom φ hφ) (Cv.hom_top φ hφ) ξ
def filtrationMobius [DecidableEq K] (γ : GL (Fin 2) K) (ξ : CurveFiltration Λ M) : CurveFiltration Λ M :=
  Fil.mapVal (Cv.mobiusOrderIso γ).toOrderEmbedding.toOrderHom (Cv.val_mobius γ) (Cv.mobiusOrderIso γ).map_top ξ
def frob (ξ : CurveFiltration Λ M) : CurveFiltration Λ M := Fil.mapVal Cv.frob.toOrderEmbedding.toOrderHom Cv.val_frob Cv.frob.map_top ξ
def degen {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) (ξ : CurveFiltration Λ M) : CurveFiltration Λ N :=
  Fil.mapVal (Cv.degen d) (Cv.val_degen d) (Cv.degen_top d) ξ
end CurveFiltration
theorem Curve.isFil_gen (c : Curve M) (Λ : Lev K) (f : ℕ) : IsFil fun a => Cv.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = Subbundle₂.const S → Cv.gen Λ f (c.step a) (c.deg a) = Cv.cst Λ S := fun a S h =>
    Cv.ext fun s => (congrArg (fun 𝔟 => Subbundle₂.at 𝔟 Λ f s) h).trans (Subbundle₂.const_fib S _)
  refine IsFil.of_bounded (fun a b h s => Subbundle₂.fib_mono (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans Cv.cst_top) (c.high.imp fun a h => (const a _ h).trans Cv.cst_bot)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => Cv.ext fun s => congrArg (fun 𝔟 => Subbundle₂.at 𝔟 Λ f s) (h b hb)⟩
def Curve.toStrongCurve (c : Curve M) (Λ : Lev K) (f : ℕ) : CurveFiltration Λ M := (c.isFil_gen Λ f).fil

end HarderNarasimhan
end AbcFoundations
