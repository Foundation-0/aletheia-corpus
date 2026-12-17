/- Reading edition
Tracks local representations under row scaling by units, swaps and
weighted row additions. Constructs bounded integral shears between
blocks, estimates the lift parameters and proves a local proximity bound.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.O.OrderedTransvectionMatrixInduction
import P.Arithmetic.B.BusemannLowerBoundForBoxSumsPart2
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable ModApprox)

private theorem is_frame_scale_rows_iff {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (ResidueClosureWittVectors p)) (c : σ → ResidueClosureWittVectors p) (hc : ∀ α, IsUnit (c α)) :
    IsFrame2 (Matrix.of fun α l => c α * w α l) ↔ IsFrame2 w := by
  let v : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold IsFrame2
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold IsFrame2
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem local_frame_scale_rows_iff (w : σ → 𝒜 → A.CoordPolynomial) (u : σ → A.CoordPolynomial)
    (hu : ∀ α, IsUnit (P.2 (u α))) : IsFrameAtPrime P (scaleRows u w) ↔ IsFrameAtPrime P w := by
  have h := is_frame_scale_rows_iff (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [IsFrameAtPrime, scaleRows, map_mul] using h

omit [DecidableEq σ] in
private theorem local_rep_scale_rows_iff (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (u : σ → A.CoordPolynomial)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.IsFrameApproximationAtPrime P Z (scaleRows u w) a y e p ↔ S.IsFrameApproximationAtPrime P Z w a y e p := by
  have hTransfer : IsFrameAtPrime P w → ∀ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) Z E p →
      S.point2 (scaleRows u w) a P E = S.point2 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).spanningFamily.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [IntervalDimensionModel.point2, scaleRows, map_mul] using h
  rw [IntervalDimensionModel.IsFrameApproximationAtPrime, IntervalDimensionModel.IsFrameApproximationAtPrime, local_frame_scale_rows_iff P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← hTransfer hw E hE]
    exact h E hE
  · rw [hTransfer hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_zero_row_add (w : σ → 𝒜 → A.CoordPolynomial) (c : A.CoordPolynomial) (α γ β : σ) (l : 𝒜) :
    (P.2 (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [addRowsWithCoefficients, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem local_frame_row_add [Finite σ] (w : σ → 𝒜 → A.CoordPolynomial) (c : A.CoordPolynomial) {α γ : σ} (hαγ : α ≠ γ)
    (hw : IsFrameAtPrime P w) : IsFrameAtPrime P (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [IsFrameAtPrime, IsFrame2, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_zero_row_add,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem local_rep_swap_rows (hPK : ModelPointGeometry) (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.IsFrameApproximationAtPrime P Z w a y e p) :
    S.IsFrameApproximationAtPrime P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem local_rep_row_add_of_tail_le (hPK : ModelPointGeometry) (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.CoordPolynomial) {α γ : σ} (hαγ : α ≠ γ)
    (hCongrLe2 : ∀ l, tailWeight (fun j => a (α, j)) l ≤ tailWeight (fun j => a (γ, j)) l)
    (h : S.IsFrameApproximationAtPrime P Z w a y e p) :
    S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨local_frame_row_add P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).shearMatrix _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hCongrLe2]
  exact h E hE

theorem local_row_operations_of_inputs : swapAtStep := by
  intro hPK hPrime A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => local_rep_scale_rows_iff S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ hGammaSpec hM hMCoprime h
  have hNvUnit : IsUnit ((N : ResidueClosureWittVectors P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact hMCoprime
  have hN : IsUnit (P.2 (-(N : A.CoordPolynomial))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left hNvUnit).neg
  have hWitness : IsUnit (P.2 (v : A.CoordPolynomial)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right hNvUnit
  have hCongrLe2 : ∀ l, tailWeight (fun j => orderIndicator (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      tailWeight (fun j => orderIndicator (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (hPrime S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hGammaSpec) h2
    · exact zero_le
    · exact le_rfl
  have h2 := local_rep_swap_rows S P hPK hP Z _ _ y e p α γ h
  have h3 := (local_rep_scale_rows_iff S P hP Z _ (Function.update 1 α (-(N : A.CoordPolynomial)))
    (orderIndicator (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := local_rep_row_add_of_tail_le S P hPK hP Z _ _ y e p 1 hαγ hCongrLe2 h3
  have h5 := (local_rep_scale_rows_iff S P hP Z _ (Function.update 1 γ (v : A.CoordPolynomial))
    (orderIndicator (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using hWitness
      · simp [hβ]).2 h4
  convert h5 using 2
  have hMCastEq : ((M : ℤ) : A.CoordPolynomial) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [addRowsWithCoefficients, scaleRows, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hBetaNeGamma : β = γ
    · subst hBetaNeGamma
      simp [hαγ, hβα, Equiv.swap_apply_right, hMCastEq]
      ring
    · simp [hβα, hBetaNeGamma, Ne.symm hβα, Ne.symm hBetaNeGamma, Equiv.swap_apply_of_ne_of_ne hβα hBetaNeGamma]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace BoundedBlockShear

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem shift_add6 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem shift_shift_eq_zero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem add_shift_bijective (F : 𝒜' → 𝒜 → ℤ) : IsRightInvertible fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shift_add6]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shift_add6 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shift_shift_eq_zero, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem shift_depends_on_right (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' hWitness
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [hWitness (.inr b) (by simp)]
  | inr b => rfl

private theorem shift_zero_off_left (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

private theorem abs_shift_le_exp_sub {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (hWitness : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have hRightTermBound : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using hWitness (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => hRightTermBound b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem block_shear_intertwines_rows [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, tripleForm w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    IsRowFormPullback (fun v => v + shift F v) (blockDiagWeights w w')
      (addRowsWithCoefficients (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (blockDiagWeights w w')) := by
  refine ⟨add_shift_bijective F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [tripleForm, addRowsWithCoefficients, Fintype.sum_sum_type, blockDiagWeights, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [tripleForm, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [tripleForm, addRowsWithCoefficients, Fintype.sum_sum_type, blockDiagWeights, shift]

private theorem N_le_exp_and_bound {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (hL : L.ParameterConditions) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, hProbLower, hProbUpper, hProbBound, -, -⟩ := hL.piBound2
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have hTwoLeUPow : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.logP2 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hProbBound])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.logP2 - L.x) := by
          gcongr
      _ ≤ L.π := hProbUpper
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end BoundedBlockShear

open BoundedBlockShear in
theorem bounded_block_shear_of_base : shearDisplacementLiftStep := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z hZ
  obtain ⟨hLBound, hLAux⟩ := N_le_exp_and_bound hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans hLBound
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ hLAux
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : finiteRenamingGroup, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, IsAdapted (renameFamily2 g Z) (map_mem2 φ Z) L.π ∧
      IsRowFormPullback φ (blockDiagWeights w w')
        (addRowsWithCoefficients (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.CoordPolynomial)) (blockDiagWeights w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F hFAux5 hBound40 using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x hZ).2 (Set.range Sum.inl) (shift F)
        (shift_depends_on_right F) (shift_zero_off_left F) (abs_shift_le_exp_sub F hFAux5 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, block_shear_intertwines_rows w w' top bot _ F hBound40⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace LiftParameterBounds
variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}
theorem parameter_estimates2 (h : L.ParameterConditions) : L.U ^ 13 * L.ρ ≤ L.S.depth5 ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.Db ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * evaluationError L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * degreeLogConstant A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.transferCost / 2 := by
  have un := CutParameterBounds.parameter_estimates2 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, hRangeLast⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, hFourthPiece, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, Db, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have hOneLeU : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ hOneLeU hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ hOneLeU
  have hOneLeJ : 1 ≤ L.J := x1.trans hRangeLast
  have hOneLeLam : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have hUPowMulRhoLe : L.U ^ 13 * L.ρ ≤ L.S.depth5 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨hUPowMulRhoLe, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeU (by norm_num))
      (h0.trans hT)) Db, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans hOneLeJ) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeJ two_ne_zero) (zero_le_one.trans (one 15))]
  · have hPowThirteenRhoLe : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.depth5 := by exact_mod_cast hUPowMulRhoLe
    have hOneLeUPowMulLam : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) hOneLeLam
    have hOneLeRho : (1 : ℝ) ≤ L.ρ := hOneLeUPowMulLam.trans (Nat.le_ceil _)
    have hRhoLeScaled : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have hOneLeWidth : (1 : ℝ) ≤ L.S.depth5 := by exact_mod_cast L.S.one_le
    have c0 := L.S.additionLawsExistIff.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.depth5) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hPowThirteenRhoLe 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) hOneLeWidth]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans hOneLeWidth) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have hJLeH : L.J ≤ L.h := by
      rw [LiftParameters.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ hOneLeU (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ hOneLeLam two_ne_zero)) (by linarith)
    have err : evaluationError L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [evaluationError]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * degreeLogConstant A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hRhoLeScaled (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [LiftParameters.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [LiftParameters.transferCost]; ring)
end LiftParameterBounds

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

theorem local_proximity_estimate : baseInputStatement := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu hLawAux close hCloseAux
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have hRNonneg : 0 ≤ r := hr ▸ normOf_nonneg _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.bracket2 q).b (t • x) n = t * (A.bracket2 q).b x n :=
      fun t x n => by
    rw [← (A.bracket2 q).busemann_smul_shift t 0, Filtration2.translate_zero]
  have hDistBound : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.bracket2 q).b x ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) - (A.bracket2 q).b x' ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.bracket2 q).centeredLift_bounds x x').2.2.2.2 _ IntegrableChain.o
        ((A.bracket2 q).centeredLift_bounds ((m : ℝ≥0) • y) x).2.1 (A.bracket2 q).height_origin
    rw [(A.bracket2 q).busemann_origin, (A.bracket2 q).busemann_origin, sub_zero, sub_zero, (A.bracket2 q).dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((Filtration2.dist_centerByFirstMoment_le hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.bracket2 q).b (u i) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) := fun i => by
    have norm : norm2 (g i • y).centerByFirstMoment = r := by
      rw [← hr, ← (A.bracket2 q).dist_centeredLift_origin, ← (A.bracket2 q).dist_centeredLift_origin, show (A.bracket2 q).centeredLift (g i • y) =
          g i • (A.bracket2 q).centeredLift y from
        (A.placeData_actOn q (g i) y y IntegrableChain.o).1, ← _root_.dist_smul (g i) ((A.bracket2 q).centeredLift y),
            (A.height_smul_origin_fixed q (g i) IntegrableChain.o).2]
    have own := ((A.bracket2 q).inner_le_busemann (g i • y) ((m : ℝ≥0) • g i • y)).1
    have hAbsBounds := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul (A.bracket2 q) (g i • y) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y))
      ((A.bracket2 q).centeredLift ((m : ℝ≥0) • g i • y)))).1
    rw [Filtration2.centerByFirstMoment_smul, inner_smul_right2, inner_self, norm, NNReal.coe_natCast] at own
    rw [norm] at hAbsBounds
    have low : m * (r ^ 2 - δ * r) ≤ (A.bracket2 q).b (g i • y) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (hLawAux i) hRNonneg]
    have := (abs_le.1 (hDistBound _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have hLabelSumLe := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hLabelSumLe
  have fibre := (abs_le.1 (hDistBound _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.bracket2 q).b h ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) - ∑ i,
      (A.bracket2 q).b (u i) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left hCloseAux (∑ i, c i).coe_nonneg]
  simp only [LocalExpansionData.localFiltrationValue, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
