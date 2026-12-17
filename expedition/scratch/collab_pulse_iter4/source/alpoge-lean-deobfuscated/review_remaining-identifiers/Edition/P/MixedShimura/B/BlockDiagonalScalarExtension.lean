/- Reading edition
Proves that repeated block-diagonal copies preserve pairings, compatibility and standard
form, and relates rational subspaces to their real and complex scalar extensions via
stability arguments.
-/

import P.MixedShimura.A.ArithmeticBoundsForMixedLieData
import P.Siegel.T.ThetaDualLatticeBound

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords ArithmeticCompatibleForms Std IntLatticeEnd)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem rowSchedule_mulVec_apply {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (j : κ) :
    (fun i => (rowSchedule κ A *ᵥ x) (i, j)) = A *ᵥ fun i => x (i, j) := by
  ext i
  simp [rowSchedule, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [DecidableEq ι] in
theorem pairing_rowSchedule_sum (E : Matrix ι ι ℤ) (x y : ι × κ → ℝ) :
    logDeriv2 (rowSchedule κ E) x y = ∑ j, logDeriv2 E (fun i => x (i, j)) fun i => y (i, j) := by
  have : (rowSchedule κ E).map (Int.cast : ℤ → ℝ) = rowSchedule κ (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [logDeriv2, this, ← rowSchedule_mulVec_apply, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem rowSchedule_mul_self_eq_neg_one {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : rowSchedule κ A * rowSchedule κ A = -1 := by
  rw [rowSchedule, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)
theorem rowSchedule_compat {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : ArithmeticCompatibleForms E J) : ArithmeticCompatibleForms (rowSchedule κ E) (rowSchedule κ J) where
  fiberPerm := by
    rw [rowSchedule, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.fiberPerm)
  wittVariables := by
    rw [rowSchedule, det_blockDiagonal, Finset.prod_const]
    exact h.wittVariables.pow _
  sq := rowSchedule_mul_self_eq_neg_one h.sq
  sym x y := by simp only [pairing_rowSchedule_sum, rowSchedule_mulVec_apply, h.sym fun i => x (i, _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    simp only [normSq2, pairing_rowSchedule_sum, rowSchedule_mulVec_apply]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (fun i => x (i, l)) 0
    exacts [by simp [e, logDeriv2], (h.pos _ e).le]
theorem std_rowSchedule {E : Matrix ι ι ℤ} (h : Std E) : Std (rowSchedule κ E) := ⟨rowSchedule_mul_self_eq_neg_one h.1, fun p q => by
  rw [rowSchedule, blockDiagonal_apply]
  split_ifs
  exacts [h.2 _ _, by simp]⟩
end

theorem mem_of_map_mem_span2 {K m n : Type} [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ}
    (h : x.map (Rat.cast : ℚ → K) ∈ baseChangeSubmodule K U) : x ∈ U := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have e : ∀ (f : K →ₗ[ℚ] ℚ) (x : Matrix m n ℚ), (x.map (Rat.cast : ℚ → K)).map f = f 1 • x := fun f x =>
    Matrix.ext fun i j => by rw [map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul]; exact mul_comm _ _
  have : ∀ y ∈ baseChangeSubmodule K U, ∀ f : K →ₗ[ℚ] ℚ, y.map f ∈ U := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun f => e f x ▸ U.smul_mem _ hx
    | zero => exact fun f => Matrix.map_zero f (map_zero f) ▸ U.zero_mem
    | add a b _ _ p q => exact fun f => Matrix.map_add f (map_add f) a b ▸ U.add_mem (p f) (q f)
    | smul c a _ p => exact fun f => p (f ∘ₗ LinearMap.mulLeft ℚ c)
  simpa only [e, hf, one_smul] using this _ h f

theorem map_mem_span_of_mem (K : Type) {m n : Type} [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ baseChangeSubmodule K U := Submodule.subset_span ⟨x, h, rfl⟩

variable {g r : ℕ}
theorem ratMatrixToReal_mul {l m n : Type} [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : realMatrix (x * y) = realMatrix x * realMatrix y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem branch_mul_mem_realSpan (hLevelData3 : LocalUniformization) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)}
    (st : ∀ a ∈ Siegel2.partner τ, ∀ w ∈ U, a * w ∈ U) : ∀ w ∈ U, hcLe2 τ * realMatrix w ∈ baseChangeSubmodule ℝ U := fun w hw =>
  (Submodule.span_le (p := (baseChangeSubmodule ℝ U).comap (mulRightLinearMap _ ℝ (realMatrix w)))).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change realMatrix a * realMatrix w ∈ baseChangeSubmodule ℝ U
    rw [← ratMatrixToReal_mul]
    exact map_mem_span_of_mem ℝ (st a ha w hw)) ((hLevelData3 g).2.2.2.2 τ h).1.2.2

theorem le_of_stable_contains (f : Frame) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {v} {v₀ v₁ : MixedShimura2.IsPowerProductForm g r ℚ} {U U₁ : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} (m : IsVectorRelationSpace τ v v₀ U)
    (st : ∀ a ∈ Siegel2.partner τ, ∀ w ∈ U₁, a * w ∈ U₁) (hWitness : v + realMatrix v₁ ∈ baseChangeSubmodule ℝ U₁) : U ≤ U₁ := by
  have d := theta_standard_rational f.hOneLeL4 f.hSetup (dist2 f.hOneLeL4) g
  let c : MixedShimura2.IsPowerProductForm g r ℝ →ₗ[ℝ] SymplecticIndex g × Fin r → ℝ := ⟨⟨fun x p => x p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := Finite.exists_le fun p : _ × _ => |rowSchedule (Fin r) (-hcLe2 τ) p.1 p.2|
  obtain ⟨P, p1, p2, -, hPProp, -⟩ := (ThetaMatrixArithmetic.taggedIndexImage _).choose_spec _ _ ((baseChangeSubmodule ℝ U₁).map c) X (rowSchedule_compat (d.2 τ h).1.right_base_of_compatible_forms) (std_rowSchedule d.1)
    (fun i j => hX (i, j)) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, z, e0, hz⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple (of fun p _ : SymplecticIndex g × Fin r => y p.1 p.2)
      refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
        ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (map_mem_span_of_mem ℝ hy)), fun p => z p p, funext fun p => ?_⟩)
      change (e : ℝ) * (y p.1 p.2 : ℝ) = (z p p : ℝ)
      exact_mod_cast (Matrix.ext_iff.2 hz p p : (e : ℚ) * y p.1 p.2 = z p p)))) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-hcLe2 τ * x, ?_, funext fun p => (congrFun (rowSchedule_mulVec_apply (-hcLe2 τ) (c x) p.2) p.1).symm⟩
      refine (Submodule.span_le (p := (baseChangeSubmodule ℝ U₁).comap (mulLeftLinearMap _ ℝ (-hcLe2 τ)))).2 ?_ hx
      rintro _ ⟨w, hw, rfl⟩
      change -hcLe2 τ * realMatrix w ∈ baseChangeSubmodule ℝ U₁
      rw [Matrix.neg_mul]
      exact neg_mem (branch_mul_mem_realSpan f.existsSubspace h st w hw))
  have k : ∀ x, ThetaMatrixArithmetic.realMatrix (1 - P) *ᵥ x = x - ThetaMatrixArithmetic.realMatrix P *ᵥ x := fun x => by
    rw [show ThetaMatrixArithmetic.realMatrix (1 - P) = 1 - ThetaMatrixArithmetic.realMatrix P from (map_sub ThetaMatrixArithmetic.ratMatrixToRealHom _ _).trans (by rw [map_one]; rfl), sub_mulVec, one_mulVec]
  have cm : (1 - P) ∈ IntLatticeEnd (rowSchedule (Fin r) (-hcLe2 τ)) := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show _ * ThetaMatrixArithmetic.realMatrix P = _ from hPProp]
  have z := (k _).trans (sub_eq_zero.2 (p2 _ (Submodule.mem_map_of_mem hWitness)).symm)
  generalize 1 - P = Q at k cm z
  intro w hw
  obtain ⟨y, hy, e⟩ := p1 (c (realMatrix w))
  suffices H : ThetaMatrixArithmetic.realMatrix Q *ᵥ c (realMatrix w) = 0 by
    obtain rfl : y = realMatrix w := Matrix.ext fun i j => congrFun (e.trans (sub_eq_zero.1 ((k _).symm.trans H)).symm) (i, j)
    exact mem_of_map_mem_span2 (K := ℝ) hy
  clear hy e p1 p2 hPProp k hX d f h st hWitness
  ext ⟨a, b⟩
  have := congrFun (m.2.2 (fun j => of fun i' i => Q (i', b) (i, j)) (fun j => Matrix.ext fun i' i => by
    simpa [rowSchedule, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, ThetaMatrixArithmetic.realMatrix, -Fintype.sum_sum_type] using
      Matrix.ext_iff.2 cm (i', b) (i, j)) ⟨fun i => -∑ p, Q (i, b) p * v₁ p.1 p.2, funext fun i => by
    have := congrFun z (i, b)
    simp only [mulVec, dotProduct, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
      Pi.zero_apply] at this
    rw [Fintype.sum_prod_type_right] at this
    rw [Finset.sum_apply]
    push_cast
    exact this⟩ w hw) a
  rw [Finset.sum_apply] at this
  change ∑ p, (Q (a, b) p : ℝ) * (w p.1 p.2 : ℝ) = 0
  rw [Fintype.sum_prod_type_right]
  exact_mod_cast this

theorem complexify_mem_span2 {L : Sub r} {x : ReducedFourVertexData r ℝ} (h : x ∈ baseChangeSubmodule ℝ L) : local_rules x ∈ baseChangeSubmodule ℂ L :=
  (Submodule.span_le (p := ((baseChangeSubmodule ℂ L).restrictScalars ℝ).comap ofRealCLM.toLinearMap.mapMatrix)).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact map_mem_span_of_mem ℂ hy) h

theorem scaledBox_mem_span {U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} {L : Sub r} {v} (h : ∀ w ∈ U, scaledBoxBudget v w ∈ L) {x} (hx : x ∈ baseChangeSubmodule ℝ U) :
    scaledBoxBudget (realMatrix v) x ∈ baseChangeSubmodule ℝ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have j : J (Fin g) ℝ = realMatrix (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [realMatrix, J, one_apply] <;> split_ifs <;> simp
    convert map_mem_span_of_mem ℝ (h w hw)
    rw [scaledBoxBudget, scaledBoxBudget, Matrix.map_sub _ Rat.cast_sub, j]
    change _ = realMatrix _ - realMatrix _
    rw [ratMatrixToReal_mul, ratMatrixToReal_mul, ratMatrixToReal_mul, ratMatrixToReal_mul]
    rfl
  | zero => simp [scaledBoxBudget]
  | add a b _ _ p q =>
    convert add_mem p q using 1
    simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c a _ p =>
    convert Submodule.smul_mem _ c p using 1
    simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem le_of_symm_stable_contains {s : CoordinateFamily r} {U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} {s₀ L} (m : IsCentralRelationSpace s U s₀ L) {s₁ : ReducedFourVertexData r ℚ} {L₁ : Sub r}
    (hyPolar : ∀ S ∈ L₁, S.IsSymm) (b : ∀ w ∈ U, ∀ w' ∈ U, scaledBoxBudget w w' ∈ L₁) (hs : s + local_rules (realMatrix s₁) ∈ baseChangeSubmodule ℂ L₁) : L ≤ L₁ := by
  refine fun S hS => (ThetaMatrixArithmetic.traceOrthogonal_traceOrthogonal L₁).le fun y hy => ?_
  obtain ⟨e, z, e0, hz⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple y
  have t : ∀ Y : ReducedFourVertexData r ℚ, Y.IsSymm → ((z + zᵀ).map Int.cast * Y).trace = (2 * e) * (y * Y).trace := fun Y h => by
    change (ThetaMatrixArithmetic.queryKey _ * Y).trace = _
    rw [ThetaMatrixArithmetic.intMatrixToRat_add, add_mul, trace_add, ← trace_transpose (ThetaMatrixArithmetic.queryKey zᵀ * Y), transpose_mul, h.eq, trace_mul_comm Y,
      show (ThetaMatrixArithmetic.queryKey zᵀ)ᵀ = ThetaMatrixArithmetic.queryKey z from rfl, ← hz, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have o : ∀ Y ∈ L₁, ((z + zᵀ).map Int.cast * Y).trace = 0 := fun Y h => by rw [t Y (hyPolar Y h), hy Y h, mul_zero]
  have c : ∀ Y : ReducedFourVertexData r ℚ, ((z + zᵀ).map (Int.cast : ℤ → ℂ) * local_rules (realMatrix Y)).trace = (((z + zᵀ).map Int.cast * Y).trace : ℚ) :=
    fun Y => by simp [Matrix.trace, mul_apply, local_rules, realMatrix]
  have := m.2.2.2.2 (z + zᵀ) ⟨isSymm_add_transpose_self z, fun w hw w' hw' => o _ (b w hw w' hw')⟩ ⟨-_, by
    rw [Rat.cast_neg, ← c s₁, ← add_eq_zero_iff_eq_neg, ← trace_add, ← mul_add]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ _))).2 ?_ hs
    rintro _ ⟨Y, hY, rfl⟩
    exact (c Y).trans (by rw [o Y hY, Rat.cast_zero])⟩ S hS
  rw [t S (m.2.1 S hS), trace_mul_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end MixedShimura2.MixedArithmeticBounds
