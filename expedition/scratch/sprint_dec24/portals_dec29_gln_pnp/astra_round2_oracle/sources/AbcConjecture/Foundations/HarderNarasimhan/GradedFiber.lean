module

public import AbcConjecture.Foundations.HarderNarasimhan.GradedSubbundleFiber
public import AbcConjecture.Foundations.HarderNarasimhan.ContactOfCurves
import AbcConjecture.Foundations.HarderNarasimhan.CurveGradedFiber.ContactInequality
import AbcConjecture.Foundations.HarderNarasimhan.CurveGradedFiber.FiberPreservingGradings

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace Cv
theorem exists_gradedEval (j : ℕ) (s : OnePoint K) (c : Cells M) : ∃ F : Cv Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.subbundleGradedFiber (nodeMat (Λ.root (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (GradedFiberCurve.exists_isGev j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def gradedEval (j : ℕ) (s : OnePoint K) (c : Cells M) : Cv Λ M →o M.Sub Unit := (exists_gradedEval j s c).choose
theorem val_gradedEval (j : ℕ) (s : OnePoint K) (c : Cells M) (x : Cv Λ M) : val (gradedEval j s c x) = val x :=
  (exists_gradedEval j s c).choose_spec.1 x
theorem gradedEval_top (j : ℕ) (s : OnePoint K) (c : Cells M) : gradedEval j s c (⊤ : Cv Λ M) = ⊤ :=
  (exists_gradedEval j s c).choose_spec.2.1
theorem gradedEval_gen (j : ℕ) (s : OnePoint K) (c : Cells M) (i : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) :
    gradedEval j s c (gen Λ (j + i) 𝔟 h) = 𝔟.subbundleGradedFiber (nodeMat (Λ.root (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (exists_gradedEval j s c).choose_spec.2.2 i 𝔟 h
private theorem isGev (j : ℕ) (s : OnePoint K) (c : Cells M) : GradedFiberCurve.IsGradedEval j s c (gradedEval (Λ := Λ) j s c) :=
  ⟨val_gradedEval j s c, gradedEval_gen j s c⟩
end Cv

namespace CurveFiltration
def curveFiltrationGradedFiber (ξ : CurveFiltration Λ M) (j : ℕ) (s : OnePoint K) (c : Cells M) : M.F :=
  Fil.mapVal (Cv.gradedEval j s c) (Cv.val_gradedEval j s c) (Cv.gradedEval_top j s c) ξ
variable (ξ η : CurveFiltration Λ M) (j : ℕ) (s : OnePoint K) (c : Cells M)
theorem gradedFiber_law : (ξ.curveFiltrationGradedFiber j s c).law = ξ.law := Fil.law_mapVal _ _ _ ξ
theorem norm_gradedFiber : nrm (ξ.curveFiltrationGradedFiber j s c) = nrm ξ := (Fil.inner_le_mapVal _ _ _ ξ ξ).2
theorem inner_le_inner_gradedFiber : ip ξ η ≤ ip (ξ.curveFiltrationGradedFiber j s c) (η.curveFiltrationGradedFiber j s c) := (Fil.inner_le_mapVal _ _ _ ξ η).1
theorem dist_gradedFiber_le : dist (ξ.curveFiltrationGradedFiber j s c) (η.curveFiltrationGradedFiber j s c) ≤ dist ξ η := by
  simpa [curveFiltrationGradedFiber] using (Fil.mapVal_lip _ (Cv.val_gradedEval j s c) (Cv.gradedEval_top j s c)).dist_le_mul ξ η
theorem gradedFiber_smul (a : ℝ≥0) : curveFiltrationGradedFiber (a • ξ) j s c = a • ξ.curveFiltrationGradedFiber j s c := Fil.mapVal_smul _ _ _ a ξ
theorem gradedFiber_const (y : M.F) : (cst Λ y).curveFiltrationGradedFiber j s c = c.degen.fil y :=
  Fil.ext (funext fun _ => (Cv.isGev j s c).cst _)
theorem keeps_curveFiltrationGradedFiber : Fil.Keeps c.z c.z' (ξ.curveFiltrationGradedFiber j s c) := fun _ => (Cv.isGev j s c).keeps _
theorem curveFiltrationGradedFiber_zero (hz : c.z = 0) : ξ.curveFiltrationGradedFiber j s c = ξ.fib s := Fil.ext (funext fun _ => (Cv.isGev j s c).zero hz _)
theorem gradedFiber_succ : ξ.curveFiltrationGradedFiber (j + 1) s (c.smul Λ.q) = ξ.curveFiltrationGradedFiber j s c :=
  Fil.ext (funext fun _ => (Cv.isGev _ s _).unique (Cv.isGev j s c).succ _)
theorem curveFiltrationGradedFiber_congr (c' : Cells M) (m : ℤ) (hz : c'.z = c.z.addConst m) (hz' : c'.z' = c.z'.addConst (-m)) :
    ξ.curveFiltrationGradedFiber j s c' = ξ.curveFiltrationGradedFiber j s c :=
  Fil.ext (funext fun _ => (Cv.isGev j s c').unique ((Cv.isGev j s c).congr m hz hz') _)
theorem _root_.AbcFoundations.HarderNarasimhan.Curve.gradedFiber_toStrongCurve (b : Curve M) :
    (b.toStrongCurve Λ j).curveFiltrationGradedFiber j s c = b.curveGradedFiber (nodeMat (Λ.root j s)) (by rw [det_nodeMat]; exact one_ne_zero) c :=
  Fil.ext (funext fun a => (Cv.isGev j s c).gen_self (b.step a) (b.deg a))
theorem curveFiltrationGradedFiber_mobius [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.filtrationMobius γ).curveFiltrationGradedFiber j s c = ξ.curveFiltrationGradedFiber j (γ • s) c :=
  Fil.ext (funext fun _ => (Cv.isGev j _ c).gradedEval_mobius γ (Cv.isGev j s c) rfl _)
theorem curveFiltrationGradedFiber_hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (c' : Cells N)
    (hz : c'.z = FiniteLengthSystem.mapFiltration₂ φ hφ c.z) (hz' : c'.z' = FiniteLengthSystem.mapFiltration₂ φ hφ c.z') :
    (ξ.hom φ hφ).curveFiltrationGradedFiber j s c' = FiniteLengthSystem.mapFiltration₂ φ hφ (ξ.curveFiltrationGradedFiber j s c) :=
  Fil.ext (funext fun _ => (Cv.isGev j s c).hom φ hφ (Cv.isGev j s c') hz hz' _)
theorem contact_sub_le_inner_curveFiltrationGradedFiber (y : M.F) : con s y ξ - con s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    ip (c.degen.fil y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.curveFiltrationGradedFiber j s c) := (Cv.isGev j s c).con_sub_le y ξ
theorem dist_curveFiltrationGradedFiber_step_le (c' : Cells M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, Splits A B (c.z.step a) ∧ Splits A B (c.z'.step a) ∧ Splits A B (c'.z.step a) ∧
      Splits A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    ValLat.d1 ((ξ.curveFiltrationGradedFiber j s c).step a) ((ξ.curveFiltrationGradedFiber j s c').step a) ≤ 4 * FiniteLengthSystem.lg B :=
  (Cv.isGev j s c).d1_near (Cv.isGev j s c') hAB hs he _
theorem keeps_gradedFiber_of_keeps {n n' : M.F} (hn : Fil.Opp n n') (hξ : ∀ t, Fil.Keeps n n' (ξ.fib t))
    (hz : Fil.Keeps n n' c.z) (hz' : Fil.Keeps n n' c.z') : Fil.Keeps n n' (ξ.curveFiltrationGradedFiber j s c) :=
  fun a => (Cv.isGev j s c).keeps_of_keeps hn hz hz' fun t => hξ t a
end CurveFiltration
end HarderNarasimhan
end AbcFoundations
