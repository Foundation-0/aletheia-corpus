import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def om : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.om

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.om * fr.s)

open Classical in
def pt : Pt W → (Leg fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def swapZeroOneFrame : Frame W := fr.reorder (Equiv.swap 0 1)
def swapOneTwoFrame : Frame W := fr.reorder (Equiv.swap 1 2)

def CyclicSubgroupTorsion (N : ℕ) (T : Pt W) (n : ℕ) : AddSubgroup (Leg fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.pt ((N / n) • T))

def H : ℝ := hgt fr.lam + 1

end Frame

def yc {Om : Type*} [Field Om] {V : WeierstrassCurve.Affine Om} : V.Point → Om
  | .zero => 0
  | .some _ y _ => y

def TwoTorsionField (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance TwoTorsionField.numberField {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (TwoTorsionField W) := by
  have : FiniteDimensional K (TwoTorsionField W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (TwoTorsionField W)).injective
          to_finiteDimensional := Module.Finite.trans K (TwoTorsionField W) }

theorem Frame.e_mem (fr : Frame W) (i : Fin 3) : fr.e i ∈ TwoTorsionField W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.lamInTwoTorsionField (fr : Frame W) : TwoTorsionField W :=
  ⟨fr.lam, div_mem (sub_mem (fr.e_mem 2) (fr.e_mem 0)) (sub_mem (fr.e_mem 1) (fr.e_mem 0))⟩

def RatAdjoinSimple {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def FrameNormalClosure (fr : Frame W) (T : Pt W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.swapZeroOneFrame.s, fr.swapOneTwoFrame.s, xc (fr.pt T), yc (fr.pt T), xc (fr.swapZeroOneFrame.pt T), yc (fr.swapZeroOneFrame.pt T),
      xc (fr.swapOneTwoFrame.pt T), yc (fr.swapOneTwoFrame.pt T)})) (AlgebraicClosure K)

end Frames

section Places

def Cong {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.finitePlaceAbs w 2 = 1 ∧ Core.finitePlaceAbs w x = 1 ∧ Core.finitePlaceAbs w (1 - x) = 1 ∧ Core.finitePlaceAbs w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def EmbeddingCompositum₃ (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def EmbeddingCompositum₃.left (ι τ : F →+* L) : F →+* EmbeddingCompositum₃ ι τ :=
  ι.codRestrict (EmbeddingCompositum₃ ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ EmbeddingCompositum₃ ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def EmbeddingCompositum₃.right (ι τ : F →+* L) : F →+* EmbeddingCompositum₃ ι τ :=
  τ.codRestrict (EmbeddingCompositum₃ ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ EmbeddingCompositum₃ ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end Places

section Leaves

def Setting {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : Pt W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, gal W σ T ∈ AddSubgroup.zmultiples T

def FrameEx : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def KernelPolyCoeffInTwoTorsionField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (KernelXPolynomial fr.lam (fr.CyclicSubgroupTorsion N T n)).coeff i ∈ TwoTorsionField W

def LegendreRadicalBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ fr : Frame W,
      radAbc (TwoTorsionField W) fr.lamInTwoTorsionField ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def F1 : Prop := KernelPolyCoeffInTwoTorsionField ∧ LegendreRadicalBound

def F2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (RatAdjoinSimple lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (EmbeddingCompositum₃ ι τ)),
          (p : 𝓞 (EmbeddingCompositum₃ ι τ)) ∈ w.asIdeal ∧ Cong w (EmbeddingCompositum₃.left ι τ lam) (EmbeddingCompositum₃.right ι τ lam) ∧
          ∀ a : F, Core.finitePlaceAbs w (EmbeddingCompositum₃.left ι τ a) ≤ 1 →
            Core.finitePlaceAbs w (EmbeddingCompositum₃.right ι τ a - EmbeddingCompositum₃.left ι τ a) < 1)) ∧
    Real.log |(discr (RatAdjoinSimple lam) : ℝ)| ≤
      (Module.finrank ℚ (RatAdjoinSimple lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (RatAdjoinSimple lam)).natAbs.primeFactors, Real.log p

def HeightOrRootDiscriminantBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ (fr : Frame W) (Kk : ℕ), 1024 ≤ Kk →
      hgt fr.lam ≤ (Core.PowerBoundConstant Kk : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.PowerBoundConstant Kk : ℝ) ^ 9 ∨
        logRootDiscriminant (RatAdjoinSimple fr.lamInTwoTorsionField) ≤ (Module.finrank ℚ (TwoTorsionField W) : ℝ) *
          (2 * (Core.PowerBoundConstant Kk : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (TwoTorsionField W) : ℝ) * radAbc (TwoTorsionField W) fr.lamInTwoTorsionField +
            (Module.finrank ℚ (TwoTorsionField W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / Kk + (Core.PowerBoundConstant Kk : ℝ)))

def F3 : Prop := FrameEx → LegendreRadicalBound → HeightOrRootDiscriminantBound → CyclicSubgroupBoundOfAbc

def F4 : Prop := CyclicSubgroupBoundOfAbc → NonCMBoundOfAbcAndIsogenyEstimate

end Leaves

end

end IsogenyEstimate.F
