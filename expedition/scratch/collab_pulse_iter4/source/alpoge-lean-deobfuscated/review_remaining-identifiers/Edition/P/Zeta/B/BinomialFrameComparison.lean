/- Reading edition
Constructs a coordinatewise binomial equivalence and uses a Galois reduction mismatch
estimate to compare transformed residue cone sums with binomial cone points.
-/

module

public import P.Zeta.J.JoinedDigitBinomialTransform
public import P.Zeta.B.BlockLinearActionOnCones
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.I.IndexEquivalenceInvariance
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialDigitTransfer.WeightSystem

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem binomial_matrix_neg_apply_cancel2 {R : Type*} [CommRing R] {r : ℕ} (s : R) (y : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix (-s) (ProjectiveLineShells.binomialMatrix s y) = y := by
  unfold ProjectiveLineShells.binomialMatrix
  rw [Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, neg_add_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

def binomialCoordinateEquiv {R : Type*} [CommRing R] {κ Λ : Type*} {r : ℕ} (s : R) :
    ((κ × Fin (r + 1)) × Λ → R) ≃ ((κ × Fin (r + 1)) × Λ → R) where
  toFun z x := ProjectiveLineShells.binomialMatrix s (fun l => z ((x.1.1, l), x.2)) x.1.2
  invFun z x := ProjectiveLineShells.binomialMatrix (-s) (fun l => z ((x.1.1, l), x.2)) x.1.2
  left_inv z := funext fun x => congrFun (binomial_matrix_neg_apply_cancel2 s fun l => z ((x.1.1, l), x.2)) x.1.2
  right_inv z := funext fun x => by
    have h := congrFun (binomial_matrix_neg_apply_cancel2 (-s) fun l => z ((x.1.1, l), x.2)) x.1.2
    rw [neg_neg] at h
    exact h

theorem prob_frame_galois_mismatch_le (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) {q : ℕ}
    (Z : SampleDomain → ResidueVector w.D q) (F₀ : SampleDomain → w.D → ZMod ((P : ℕ) ^ n)) (Q : SampleDomain → w.D → Fin (q / (P : ℕ) ^ n))
    (hX : ∀ j, prob (fun o => (((Z o j).val : ℕ) : ℤ) ≠
      (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q)
    (τ' : L ≃ₐ[ℚ] L) :
    prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) (fun τ : L ≃ₐ[ℚ] L =>
             (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
             w.evalOrZero P n (τ' • w.galoisIntegerLift 1 Z o)) ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
  classical
  have hrd : ∀ a, w.evalOrZero P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.evalOrZero, dif_pos hP]; rfl
  have hsub : ∀ o, evalBasisCoords (w.galoisConjugateBasis 1) (fun τ : L ≃ₐ[ℚ] L =>
        (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
        w.evalOrZero P n (τ' • w.galoisIntegerLift 1 Z o) →
      ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠ (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ) := by
    intro o ho
    by_contra hc
    push_neg at hc
    apply ho
    have hF0Eq : F₀ o = fun j => ((((Z o j).val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
      funext j
      have h := congrArg (fun z : ℤ => (z : ZMod ((P : ℕ) ^ n))) (hc j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val] at h
      rw [Int.cast_natCast]
      exact h.symm
    rw [hF0Eq, hrd]
    simp only [evalBasisCoords, Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm τ' (((Z o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  calc _ ≤ prob (fun o => ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) :=
        MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
    _ ≤ ∑ j : w.D, prob (fun o => (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) := ConjugateApproximation.prob_exists_finset_le_sum _
    _ ≤ ∑ _j : w.D, (((P : ℕ) ^ n : ℕ) : ℝ) / q := Finset.sum_le_sum fun j _ => hX j
    _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem dist_frame_binomial_cone_le {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q₂ : ℕ} [NeZero q₂]
    (hEventually17 : PrimePowersSmallRelativeToModulus ω S n q₂) {P : Nat.Primes} (hP : P ∈ ω.S) (hLogPowLe : (n : ℝ) * Real.log P ≤ S)
    (Z : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D q₂)
    (F₀ : κ × Fin (r + 1) → SampleDomain → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → SampleDomain → w.D → Fin (q₂ / (P : ℕ) ^ n))
    {m : ℕ} [NeZero m] (U : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D m)
    (hNondeg31 : Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, prob (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (v : ℤ) (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, ZeroEstimates.IsDecreasingProfile n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (hToNNRealLe : (ϱ : ℝ) ≤ S) (hGammaLe10 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : w.conjugatesNearResidues P n (tau2 S) E fun ν => w.galoisIntegerLift 1 (Z ν)) :
    dist (w.toBase5.coneSum2 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1))
      (binomialConePoint w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ S ^ (-5 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPs : P ∈ w.SubFamily := hreg.2.1 hP
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · unfold binomialConePoint ZeroEstimates.Setup2.coneSum2 ZeroEstimates.Setup2.cone2
    simp only [dif_neg h7]
    rw [DigitPartitions.finsetBoxSum_eq_zero (fun _ _ => rfl), DigitPartitions.finsetBoxSum_eq_zero (fun _ _ => rfl), dist_self]
    exact Real.rpow_nonneg hS0.le _
  haveI := (w.core P).dense
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis (w.galoisConjugateBasis 1), NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let eq : (L ≃ₐ[ℚ] L) ≃ w.D := Fintype.equivOfCardEq hAutCardEqCardD
  let evalHom : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ' =>
    (w.reduction_exists P hPs n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) evalHom) := w.conjugate_reduction_bijective hPs n
  let coordEquiv : ResidueVector w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := Equiv.ofBijective _ hb
  let productEquiv : (κ × Fin (r + 1) → ResidueVector w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => coordEquiv).trans (Equiv.curry _ _ _).symm).trans (binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)))
  let T1 : (κ × Fin (r + 1) → ResidueVector w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => eq.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _).symm).trans
      (binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)))
  have hF0 : Uniform2 fun o x => F₀ x o := hNondeg31.toPaired.toPaired
  have hG : Uniform2 fun o => productEquiv (fun y => F₀ y o) := hF0.comp (uniform_fibers_equiv productEquiv)
  have hNondegF0 : Uniform2 fun o => T1 (fun y => F₀ y o) := hF0.comp (uniform_fibers_equiv T1)
  have hNondegE : Uniform2 fun o (y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => E y o := by convert hE.1
  have hX2 : Uniform2 fun o => binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    hNondegE.comp (uniform_fibers_equiv (binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n))))
  have hA' : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ZeroEstimates.IsDecreasingProfile n (A x.1.1 x.1.2) :=
    fun x => hA (x.1.1, x.1.2, eq x.2)
  have hCoeffLe : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ), A x.1.1 x.1.2 0 μ ≤ ϱ :=
    fun x μ _ => hGammaLe10 (x.1.1, x.1.2, eq x.2) μ
  let e1 : κ × Fin (r + 1) × w.D ≃ (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eq.symm)
  have hFieldBound := ZeroEstimates.Setup2.layered_digit_sum_family_reindex w.toBase5 P n e1 hA' (E := fun x o => T1 (fun y => F₀ y o) x) hNondegF0
  have hLHS : w.toBase5.coneSum2 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
      (fun (ν : κ × Fin (r + 1) × w.D) o => ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      w.toBase5.coneSum2 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => T1 (fun y => F₀ y o) x) := by
    refine Eq.trans ?_ hFieldBound
    congr 1
    funext ν o
    obtain ⟨k, i, j⟩ := ν
    show _ = ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq (eq.symm j))) i
    rw [Equiv.apply_symm_apply]
  have hEvalEq : binomialConePoint w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E =
      w.toBase5.coneSum2 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) x) := rfl
  have hForallF : ∀ F : SampleDomain → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      w.toBase5.coneSum2 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2) (fun x o => F o x) =
        (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n (fun x => A x.1.1 x.1.2) F) := by
    intro F
    simp only [ZeroEstimates.Setup2.coneSum2, ZeroEstimates.Cone.coneSum2, ZeroEstimates.shift_finsetBoxSum]
    congr 1
    funext i
    simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
  have hPrimeF0 := hForallF fun o => T1 (fun y => F₀ y o)
  have hPrimeE := hForallF fun o => binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)
  beta_reduce at hPrimeF0 hPrimeE
  rw [hLHS, hEvalEq, hPrimeF0, hPrimeE, (w.toBase5.core P).isometry_pushforward.dist_eq]
  let g : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ' τ'' => evalHom τ' (w.galoisConjugateBasis 1 (eq τ''))
  have hMulVecEq : ∀ y : ResidueVector w.D ((P : ℕ) ^ n), Matrix.mulVec g (fun τ'' => y (eq τ'')) = coordEquiv y := by
    intro y
    funext τ'
    simp only [Matrix.mulVec, dotProduct, g, coordEquiv, Equiv.ofBijective_apply, evalBasisCoords]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans
      (Equiv.sum_comp eq (fun j => y j * evalHom τ' (w.galoisConjugateBasis 1 j)))
  have hgu : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.1 fun t =>
    ⟨fun τ'' => coordEquiv.symm t (eq τ''), by rw [hMulVecEq (coordEquiv.symm t), Equiv.apply_symm_apply]⟩
  have hgl := ZetaTheory.GridApproximation.cone_mulVec_unit (w.toBase5.sys P h7) (b := fun k : κ × Fin (r + 1) => A k.1 k.2)
    (fun k => hA (k.1, k.2, eq 1)) hgu.unit hNondegF0
  have hCoordEq : ∀ o (x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)),
      ∑ d, g x.2 d * T1 (fun y => F₀ y o) (x.1, d) = productEquiv (fun y => F₀ y o) x := by
    rintro o ⟨⟨k, i⟩, τ'⟩
    show ∑ d, g τ' d * ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq d)) i =
      ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => coordEquiv (F₀ (k, l) o) τ') i
    simp only [ProjectiveLineShells.binomialMatrix, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hMulVecEq (F₀ (k, l) o)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hConeEval : ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
      (fun o => T1 (fun y => F₀ y o)) =
      ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n (fun x => A x.1.1 x.1.2) (fun o => productEquiv (fun y => F₀ y o)) := by
    rw [← hgl, IsUnit.unit_spec]
    congr 1
    funext o x
    exact hCoordEq o x
  rw [hConeEval]
  refine (ZeroEstimates.Cone.dist_cone_sum_le_entropy (w.toBase5.sys P h7) hA' hCoeffLe hG hX2).trans ?_
  set u : ℝ := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have hSU : S * u = 1 := mul_inv_cancel₀ hS0.ne'
  have hTauEq : tau2 S = u ^ 20 := by simp only [ZeroEstimates.tau2, hu]
  have hd : (Fintype.card w.D : ℝ) ≤ S := Setup2.GrowthScale.card_le_pow_two_of_fixed_squares w hreg
  have hq2Pos : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hRatioLe : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ u ^ 80 := by
    rw [div_le_iff₀ hq2Pos]
    calc (((P : ℕ) ^ n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ n * (S * u) ^ 80 := by
          rw [hSU, one_pow, mul_one, Nat.cast_pow]
      _ = u ^ 80 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
      _ ≤ u ^ 80 * q₂ := mul_le_mul_of_nonneg_left (hEventually17 P hP) (by positivity)
  have hc0 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + tau2 S ≤ 2 * u ^ 20 := by
    have h1 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S * u ^ 80 := by
      rw [mul_div_assoc]; exact mul_le_mul hd hRatioLe (by positivity) hS0.le
    have h2 : S * u ^ 80 ≤ u ^ 20 := by
      calc S * u ^ 80 = (S * u) * u ^ 79 := by ring
        _ = u ^ 79 := by rw [hSU, one_mul]
        _ ≤ u ^ 20 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hCoordAll : ∀ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L),
      prob (fun o => coordEquiv (F₀ y.1 o) y.2 ≠ E y o) ≤
        (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + tau2 S := by
    intro y
    have h1 := prob_frame_galois_mismatch_le w hPs n (Z y.1) (F₀ y.1) (Q y.1) (hX y.1) y.2
    have h2 := hE.2 y.1 y.2
    calc prob (fun o => coordEquiv (F₀ y.1 o) y.2 ≠ E y o)
        ≤ prob (fun o => coordEquiv (F₀ y.1 o) y.2 ≠ w.evalOrZero P n (y.2 • w.galoisIntegerLift 1 (Z y.1) o)) +
          prob (fun o => E (y.1, y.2) o ≠ w.evalOrZero P n (y.2 • w.galoisIntegerLift 1 (Z y.1) o)) := by
          refine (MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_union_le _ _)
          intro o ho
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact ho (hc.1.trans hc.2.symm)
      _ ≤ _ := add_le_add h1 h2
  have hp : prob (fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
      2 * u ^ 19 := by
    have hsub : prob (fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
        prob (fun o => ∃ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), coordEquiv (F₀ y.1 o) y.2 ≠ E y o) := by
      refine MeasureTheory.measureReal_mono ?_
      intro o ho
      by_contra hc
      simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
      apply ho
      rw [sub_eq_zero]
      exact congrArg (binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n))) (funext hc)
    refine (hsub.trans (ConjugateApproximation.prob_exists_finset_le_sum _)).trans ((Finset.sum_le_sum fun y _ => hCoordAll y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ S * (2 * u ^ 20) := mul_le_mul hcard hc0 (by rw [hTauEq]; positivity) hS0.le
      _ = 2 * u ^ 19 * (S * u) := by ring
      _ = 2 * u ^ 19 := by rw [hSU, mul_one]
  have hD : Loc fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    (Loc.pair2 hG.1 hX2.1).comp fun z => z.1 - z.2
  have hLogCardLe : Real.log (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) : ℝ) ≤ S * S := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h0 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    exact mul_le_mul hcard hLogPowLe h0 hS0.le
  have hp0 : 0 ≤ prob (fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) := by
    unfold prob; exact measureReal_nonneg
  have hU19Le : 2 * u ^ 19 ≤ u ^ 18 := by
    have e : 2 * u ^ 19 = (2 * u) * u ^ 18 := by ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hBinEntropyLe : Real.binEntropy (prob fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n))
      (fun y => E y o) ≠ 0) ≤ 3 * u ^ 13 := by
    refine (binEntropy_le_three_mul_rpow hp0
      (hp.trans (hU19Le.trans (pow_le_one₀ hu0.le (by linarith))))).trans ?_
    have h1 := Real.rpow_le_rpow hp0 (hp.trans hU19Le) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (u ^ 18) ^ ((3 : ℝ) / 4) ≤ u ^ 13 := by
      rw [← Real.rpow_natCast u 18, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 13]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
    linarith
  have hEntropyLe : H (fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)) ≤
      (u ^ 6 / 4) ^ 2 := by
    have hH := entropy_le_fano_const hD 0
    have hMulLe := mul_le_mul hp hLogCardLe (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity)
    have hProdEq : 2 * u ^ 19 * (S * S) = 2 * u ^ 17 := by
      calc 2 * u ^ 19 * (S * S) = 2 * u ^ 17 * ((S * u) * (S * u)) := by ring
        _ = 2 * u ^ 17 := by rw [hSU]; ring
    have hU17Le : u ^ 17 ≤ u ^ 13 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hfin : 5 * u ^ 13 ≤ (u ^ 6 / 4) ^ 2 := by
      have e1 : (u ^ 6 / 4) ^ 2 = u ^ 12 / 16 := by ring
      have e2 : 5 * u ^ 13 = (5 * u) * u ^ 12 := by ring
      rw [e1, e2]
      have hU12Nonneg : 0 ≤ u ^ 12 := by positivity
      nlinarith
    linarith
  have hsq : √(H (fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))) ≤
      u ^ 6 / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ u ^ 6 / 4)]
    exact Real.sqrt_le_sqrt hEntropyLe
  have hRpowEq : S ^ (-5 : ℝ) = u ^ 5 := by
    rw [Real.rpow_neg hS0.le, hu, inv_pow]; norm_cast
  rw [hRpowEq]
  calc 4 * (ϱ : ℝ) * √(H fun o => productEquiv (fun y => F₀ y o) - binomialCoordinateEquiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))
      ≤ 4 * S * (u ^ 6 / 4) := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    _ = (S * u) * u ^ 5 := by ring
    _ = u ^ 5 := by rw [hSU, one_mul]

end ZetaTheory.GridApproximation.BinomialDigitTransfer.WeightSystem
