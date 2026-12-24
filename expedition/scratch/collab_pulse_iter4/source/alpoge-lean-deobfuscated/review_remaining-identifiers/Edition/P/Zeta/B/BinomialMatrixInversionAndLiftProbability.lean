/- Reading edition
Shows binomial shift matrices with opposite parameters are inverse, records probability
monotonicity and union bounds, and transfers a lifting failure estimate to cone-point
data.
-/

module
public import P.Zeta.S.ShiftedProfileWeights
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.P.PrimePowerReductionAndNonvanishing
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.DigitLifting

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem binomialMatrix_neg_cancel2 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix s (ProjectiveLineShells.binomialMatrix (-s) Z) = Z := by
  unfold ProjectiveLineShells.binomialMatrix
  rw [Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, add_neg_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

private theorem binomial_matrix_neg_apply_cancel {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix (-s) (ProjectiveLineShells.binomialMatrix s Z) = Z := by
  unfold ProjectiveLineShells.binomialMatrix
  rw [Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, neg_add_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

private def affineBinomialSwapEquiv {ν Λ R : Type} [CommRing R] {r : ℕ} (s : Λ → R) (h : (Fin (r + 1) × ν) × Λ → R) :
    ((Fin (r + 1) × ν) × Λ → R) ≃ ((ν × Fin (r + 1)) × Λ → R) where
  toFun f y := ProjectiveLineShells.binomialMatrix (-s y.2) (fun i => f ((i, y.1.1), y.2) + h ((i, y.1.1), y.2)) y.1.2
  invFun g x := ProjectiveLineShells.binomialMatrix (s x.2) (fun k => g ((x.1.2, k), x.2)) x.1.1 - h x
  left_inv f := by
    funext x
    obtain ⟨⟨i, j⟩, τ⟩ := x
    show ProjectiveLineShells.binomialMatrix (s τ) (ProjectiveLineShells.binomialMatrix (-s τ) (fun i => f ((i, j), τ) + h ((i, j), τ))) i - h ((i, j), τ) =
      f ((i, j), τ)
    rw [binomialMatrix_neg_cancel2]
    ring
  right_inv g := by
    funext y
    obtain ⟨⟨j, k⟩, τ⟩ := y
    show ProjectiveLineShells.binomialMatrix (-s τ) (fun i => (ProjectiveLineShells.binomialMatrix (s τ) (fun k => g ((j, k), τ)) i - h ((i, j), τ)) + h ((i, j), τ)) k =
      g ((j, k), τ)
    simp only [sub_add_cancel]
    rw [binomial_matrix_neg_apply_cancel]

private theorem prob_mono8 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

private theorem prob_or_le_add3 (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B :=
  measureReal_union_le _ _

private theorem prob_exists_le_sum2 {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  unfold prob
  have hU : {o | ∃ i, A i o} = ⋃ i, {o | A i o} := by
    ext o
    simp
  rw [hU]
  exact measureReal_iUnion_fintype_le _


open Classical in
theorem liftCorrection_prob_bound (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν]
    [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m] (ϖ : 𝓞 L) (X : Fin (r + 1) × ν → SampleDomain → ResidueVector w.D q₁)
    (T : SampleDomain → Fin (r + 1) × ν → ResidueVector w.D m) (Z : ν × Fin (r + 1) → SampleDomain → ResidueVector w.D (q₁ * m))
    (c : (Fin (r + 1) × ν → ResidueVector w.D m) → Fin (r + 1) × ν → 𝓞 L) {ε₁ ε₂ : ℝ}
    (hDataZ : prob (fun o => ∃ x : Fin (r + 1) × ν,
               ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.galoisIntegerLift 1 (Z (x.2, l)) o ≠
                 w.galoisIntegerLift 1 (X x) o + (q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ≤ ε₂)
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hF : w.conjugatesNearResidues P n ε₁ F fun x => w.galoisIntegerLift 1 (X x)) (hPairNondegenerate5 : Uniform2 (pair2 (fun o i => F i o) T)) :
    w.conjugatesNearResidues P n (ε₂ + (r + 1) * ε₁)
      (fun y o => ProjectiveLineShells.binomialMatrix (-w.evalOrZero P n (y.2 • ϖ)) (fun i => F ((i, y.1.1), y.2) o +
        w.evalOrZero P n (y.2 • ((q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      fun y => w.galoisIntegerLift 1 (Z y) := by
  let ρ : ((ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨?_, ?_⟩
  · have hNondegResult := Uniform2.shearMatrix hPairNondegenerate5 fun t => (affineBinomialSwapEquiv (fun τ => w.evalOrZero P n (τ • ϖ))
      (fun x => w.evalOrZero P n (x.2 • ((q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (t x.1) -
        ((q₁ * m : ℕ) : 𝓞 L) * c t x.1)))).trans ρ
    have h1 := Locality.nondegenerate_comp_equiv (Uniform2.toPaired hNondegResult) ρ.symm
    convert h1 using 1
    · funext o
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    all_goals first | rfl | (classical exact inferInstance)
  · rintro ⟨j, k⟩ τ'
    have hSmulNatCast : ∀ a : ℕ, τ' • (a : 𝓞 L) = a := fun a => by
      first
        | simp
        | (rw [← nsmul_one, smul_comm, smul_one])
        | exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ') a
    have hGatherAtPow : ∀ (a : 𝓞 L) (e : ℕ), w.evalOrZero P n (a ^ e) = w.evalOrZero P n a ^ e := fun a e => by
      rw [w.eval_of_admissible hP, w.eval_of_admissible hP, map_pow]
    have hε₁ : 0 ≤ ε₁ := le_trans measureReal_nonneg (hF.2 (0, j) τ')
    refine (prob_mono8 (B := fun o => (∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
              w.galoisIntegerLift 1 (Z (x.2, l)) o ≠
            w.galoisIntegerLift 1 (X x) o + (q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ∨
        ∃ i : Fin (r + 1), F ((i, j), τ') o ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X (i, j)) o)) ?_).trans ?_
    · intro o hOProperty
      by_contra hc
      push_neg at hc
      obtain ⟨hfr, hFi⟩ := hc
      apply hOProperty
      have key : ProjectiveLineShells.binomialMatrix (w.evalOrZero P n (τ' • ϖ)) (fun l => w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (Z (j, l)) o)) =
          fun i => F ((i, j), τ') o + w.evalOrZero P n (τ' • ((q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (T o (i, j)) -
            ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j))) := by
        funext i
        rw [ProjectiveLineShells.binomialMatrix_apply]
        beta_reduce
        rw [hFi i, ← map_add, ← smul_add, ← add_sub_assoc, ← hfr (i, j)]
        dsimp only
        rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul', smul_mul', w.primePowerReduction_mul hP, w.primePowerReduction_mul hP, smul_pow', hSmulNatCast, w.gatherAt_natCast hP, hGatherAtPow]
      show ProjectiveLineShells.binomialMatrix (-w.evalOrZero P n (τ' • ϖ)) (fun i => F ((i, j), τ') o + w.evalOrZero P n (τ' • ((q₁ : 𝓞 L) *
          lift2 (w.galoisConjugateBasis 1) (T o (i, j)) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j)))) k =
        w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (Z (j, k)) o)
      rw [← key, binomial_matrix_neg_apply_cancel]
    · refine (prob_or_le_add3 _ _).trans (add_le_add hDataZ ?_)
      refine (prob_exists_le_sum2 _).trans ?_
      calc ∑ i : Fin (r + 1), prob (fun o => F ((i, j), τ') o ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X (i, j)) o))
          ≤ ∑ _i : Fin (r + 1), ε₁ := Finset.sum_le_sum fun i _ => hF.2 (i, j) τ'
        _ = (r + 1) * ε₁ := by simp [Finset.sum_const, nsmul_eq_mul]

end ZetaTheory.GridApproximation.DigitLifting
