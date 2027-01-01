import Ising.Shared.HighField.Operator.Algebra
import Ising.Shared.HighField.Virial.Definitions
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Pressure.Uniqueness.Germ

set_option autoImplicit false

/-!
# Paper II challenge: bridges for sections 15–17 of Part I

The layer transformation and the block sums of the challenge (`P2CHDefs`, sections 15–17) are
copies of the library's `AooWeighted`/`AooDefs` and `BlockEqDefs`; the lemmas below identify each
copy with its original, mostly by `rfl`, and convert the parameters (`√y = e^{-2K}`, `q = y⁻¹`,
`a = y³`).
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

/-! ## Definitional bridges -/

section Bridges

open IsingGalois

/-! ### Union algebras -/
-- `UnionIndex` and `Ising3D.AooIndex` are two different classes (structures are nominal), so
-- the generic definitions cannot be identified for an arbitrary index; at the two instances
-- used (`Finset α`, `Finset α × Finset β`) the definitions agree definitionally.
theorem chS6_UnionFun_eq : @UnionFun = @Ising3D.AooFun := rfl
theorem chS6_Type_eq {α : Type} [DecidableEq α] :
    UnionL1 (Finset α) = Ising3D.AooWl1 (Finset α) := rfl
theorem chS6_Type_eq_2 {α β : Type} [DecidableEq α] [DecidableEq β] :
    UnionL1 (Finset α × Finset β) = Ising3D.AooWl1 (Finset α × Finset β) := rfl
theorem chS6_Type_eq_3 {α : Type} [DecidableEq α] :
    (unionSingle : Finset α → UnionL1 (Finset α)) = Ising3D.aooWl1Single := rfl
theorem chS6_unionSlice_eq : @unionSlice = @Ising3D.aooWl1Slice := rfl
theorem chS6_unionInr_eq : @unionInr = @Ising3D.aooWl1Inr := rfl

/-! ### Layer transformation -/
theorem chS6_LayerSite_eq : LayerSite = Ising3D.AooL2 := rfl
theorem chS6_layerDir_eq : layerDir = Ising3D.aooDir := rfl
theorem chS6_layerShift_eq : layerShift = Ising3D.aooShiftSet := rfl
theorem chS6_LayerAlg_eq : LayerAlg = Ising3D.AooAlg := rfl
theorem chS6_LayerMix_eq : LayerMix = Ising3D.AooMix := rfl
theorem chS6_layerMono_eq : layerMono = Ising3D.aooMono := rfl
theorem chS6_layerAtZero_eq : layerAtZero = Ising3D.aooAtZero := rfl
theorem chS6_layerMixOfAlg_eq : layerMixOfAlg = Ising3D.aooMixOfAlg := rfl
theorem chS6_layerSlice_eq : layerSlice = Ising3D.aooSlice := rfl
theorem chS6_LayerRooted_eq : LayerRooted = Ising3D.AooRooted := rfl
theorem chS6_layerXsub_eq : layerXsub = Ising3D.aooXsub := rfl
theorem chS6_LayerX_eq : LayerX = Ising3D.AooX := rfl
theorem chS6_layerCoef_eq : layerCoef = Ising3D.aooCoef := rfl
theorem chS6_layerOrbitSum_eq : layerOrbitSum = Ising3D.aooDop := rfl
theorem chS6_layerActivity_eq : layerActivity = Ising3D.aooAlpha := rfl
theorem chS6_layerHFun_eq : layerHFun = Ising3D.aooHRowFun := rfl
theorem chS6_layerH_eq : layerH = Ising3D.aooHRow := rfl
theorem chS6_layerY_eq : layerY = Ising3D.aooRowY := rfl
theorem chS6_layerP_eq : layerP = Ising3D.aooRow := rfl
-- The moment iteration is defined by structural recursion on `ℕ`; the two copies are equal by
-- induction (each value is definitionally equal), not by `rfl` on the functions.
theorem layerMomentIter_eq : @layerMomentIter = @Ising3D.aooMomentIter := by
  funext ν γ 𝔸 _ S nxt m
  induction m with
  | zero => rfl
  | succ m ih =>
    funext a
    simp only [layerMomentIter, Ising3D.aooMomentIter, ih]

theorem layerMomentLim_eq : @layerMomentLim = @Ising3D.aooMomentLim := by
  funext ν γ 𝔸 _ S nxt a
  simp only [layerMomentLim, Ising3D.aooMomentLim, layerMomentIter_eq]
theorem chS6_LayerNE_eq : LayerNE = Ising3D.AooNE := rfl
theorem chS6_layerPivot_eq : layerPivot = Ising3D.aooPivot := rfl
theorem chS6_layerMomentRow_eq : layerMomentRow = Ising3D.aooMomentRow := rfl
theorem chS6_layerMomentNext_eq : layerMomentNext = Ising3D.aooMomentNext := rfl
theorem layerMoments_eq : layerMoments = Ising3D.aooMoments := by
  funext w z u
  unfold layerMoments Ising3D.aooMoments
  rw [layerMomentLim_eq]
  rfl

theorem chS6_layerRootedNE_eq : layerRootedNE = Ising3D.aooRootedNE := rfl

theorem layerOmega_eq : layerOmega = Ising3D.aooOmega := by
  funext w z u v
  unfold layerOmega Ising3D.aooOmega
  rw [layerMoments_eq]
  rfl

theorem layerNu_eq : layerNu = Ising3D.aooNu := by
  funext w z u v
  unfold layerNu Ising3D.aooNu
  rw [layerMoments_eq]
  rfl

theorem chS6_layerSource_eq : layerSource = Ising3D.aooSource := rfl

theorem layerR_eq : layerR = Ising3D.aooR := by
  funext w z u
  unfold layerR Ising3D.aooR
  rw [layerOmega_eq]
  rfl

theorem layerC_eq : layerC = Ising3D.aooC := by
  funext w z u
  unfold layerC Ising3D.aooC
  rw [layerNu_eq]
  rfl

/-! ### Block sums and the density equation -/
theorem chS6_CubicSite_eq : CubicSite = Ising3D.Site := rfl
theorem chS6_cubicUnit_eq : cubicUnit = Ising3D.unitVec := rfl
theorem chS6_cubicLattice_eq : cubicLattice = Ising3D.blockRed_cubicGraph := rfl
theorem chS6_regularTree6_eq : regularTree6 = Ising3D.blockRed_treeGraph := rfl
theorem chS6_Type_eq_4 {V : Type} : @mayerFactor V = @Ising3D.blockRed_mayerF V := rfl
theorem chS6_blockGraphs_eq : blockGraphs = Ising3D.blockRed_blocks := rfl
theorem chS6_Type_eq_5 {V : Type} {n : ℕ} : @mayerWeight V n = @Ising3D.blockRed_weight V n := rfl
theorem chS6_Type_eq_6 {V : Type} : @blockSum V = @Ising3D.blockRed_blockSum V := rfl
theorem chS6_pairWeight_eq : pairWeight = Ising3D.blockRed_beta := rfl
theorem chS6_gasActivity_eq : gasActivity = Ising3D.blockRed_act := rfl
theorem chS6_blockSumCubic_eq : blockSumCubic = Ising3D.blockRed_SZ := rfl
theorem chS6_blockSumTree_eq : blockSumTree = Ising3D.blockRed_ST := rfl
theorem chS6_blockPhiCoeff_eq : blockPhiCoeff = Ising3D.blockRed_bderCoeff := rfl
theorem chS6_latticeCorrCoeff_eq : latticeCorrCoeff = Ising3D.blockRed_kernelCoeff := rfl
theorem chS6_blockPhi_eq : blockPhi = Ising3D.blockRed_bder := rfl
theorem chS6_latticeCorr_eq : latticeCorr = Ising3D.blockRed_kernel := rfl
theorem chS6_treeRoot_eq : treeRoot = Ising3D.blockRed_D := rfl
theorem chS6_treeA_eq : treeA = Ising3D.blockRed_A := rfl
theorem chS6_Type_eq_7 {V : Type} : @blockSeries V = @Ising3D.blockRed_bderSer V := rfl

end Bridges

/-! ### The parameters (not definitional; short proofs) -/

section Params

open IsingGalois

theorem sqrt_eq_exp_couplingOf {y : ℝ} (hy : 0 < y) :
    Real.sqrt y = Real.exp (-2 * couplingOf y) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, couplingOf]
  congr 1
  ring

theorem couplingOf_eq_p2D_K (y : ℝ) : couplingOf y = Ising3D.p2D_K y := by
  unfold couplingOf Ising3D.p2D_K
  ring

theorem pairWeight_couplingOf {y : ℝ} (hy : 0 < y) : pairWeight (couplingOf y) = y⁻¹ := by
  rw [pairWeight, couplingOf, show 4 * (-(1 / 4) * Real.log y) = -Real.log y by ring,
    Real.exp_neg, Real.exp_log hy]

theorem gasActivity_couplingOf {y : ℝ} (hy : 0 < y) : gasActivity (couplingOf y) = y ^ 3 := by
  rw [gasActivity, couplingOf, show -12 * (-(1 / 4) * Real.log y) = 3 * Real.log y by ring,
    ← Real.log_rpow hy, Real.exp_log (Real.rpow_pos_of_pos hy 3)]
  norm_cast

end Params
