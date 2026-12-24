/- Reading edition
Studies weight filtrations given by a semisimple element, defining block-diagonal parts
and filtered stabilizer subalgebras, proving coefficient bounds for conjugated nilpotent
exponentials and assembling a sublattice volume contraction statement.
-/

import Mathlib
import P.PureShimura.S.StructuralHypothesesForZilberPink
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.GeometricPointStabilizers
open PureShimura2.Lie (isAutomorphismMatrix monoElt)

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K]

theorem exists_weight_basis_of_integral_eigen (h : Vec2 n K) (hfx : ⨆ i : ℤ, Module.End.eigenspace (ad L K h).mulVecLin (i : K) = ⊤) :
    ∃ (v : Module.Basis (Fin n) K (Vec2 n K)) (w : Fin n → ℤ),
      ∀ b, v b ∈ Module.End.eigenspace (ad L K h).mulVecLin (w b : K) := by
  classical
  set S0 : Set (Vec2 n K) := ⋃ i : ℤ, (Module.End.eigenspace (ad L K h).mulVecLin (i : K) : Set (Vec2 n K)) with hS0
  obtain ⟨b, hBasisSub, hBasisSpan, hli⟩ := exists_linearIndependent K S0
  have htop : Submodule.span K S0 = ⊤ := by
    rw [hS0, ← Submodule.iSup_eq_span]; exact hfx
  have hle : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → Vec2 n K)) := by
    rw [Subtype.range_coe, hBasisSpan, htop]
  let v0 := Module.Basis.mk hli hle
  let v := v0.reindex (v0.indexEquiv (Pi.basisFun K (Fin n)))
  have hWitness : ∀ c, v c ∈ S0 := fun c => by
    simp only [v, Module.Basis.reindex_apply, v0, Module.Basis.mk_apply]
    exact hBasisSub (Subtype.mem _)
  choose w hw using fun c => Set.mem_iUnion.1 (hWitness c)
  exact ⟨v, w, hw⟩

theorem ad_smul_of_linear (c : K) (x : Vec2 n K) : ad L K (c • x) = c • ad L K x := by
  rw [PureShimura2.L.ad_eq_ad_linear, PureShimura2.L.ad_eq_ad_linear, map_smul]

theorem ad_add_of_linear (x y : Vec2 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  rw [PureShimura2.L.ad_eq_ad_linear, PureShimura2.L.ad_eq_ad_linear, PureShimura2.L.ad_eq_ad_linear, map_add]

theorem ite_of_pos {α : Type} {p : Prop} [Decidable p] {x y : α} (h : p) : (if p then x else y) = x := by simp [h]
theorem ite_of_neg {α : Type} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) : (if p then x else y) = y := by simp [h]

def isWeightFiltered (w : Fin n → ℤ) (M : SquareMatrix n K) : Prop := ∀ a b, w a < w b → M a b = 0

def weightDiagonalPart2 (w : Fin n → ℤ) (M : SquareMatrix n K) : SquareMatrix n K := Matrix.of fun a b => if w a = w b then M a b else 0

theorem isWeightFiltered_mul {w : Fin n → ℤ} {M N : SquareMatrix n K} (hM : isWeightFiltered w M) (hN : isWeightFiltered w N) :
    isWeightFiltered w (M * N) := by
  intro a b hab
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with h | h
  · rw [hM a c h, zero_mul]
  · rw [hN c b (lt_of_le_of_lt h hab), mul_zero]

theorem weightDiagonalPart_mul {w : Fin n → ℤ} {M N : SquareMatrix n K} (hM : isWeightFiltered w M) (hN : isWeightFiltered w N) :
    weightDiagonalPart2 w (M * N) = weightDiagonalPart2 w M * weightDiagonalPart2 w N := by
  ext a b
  simp only [weightDiagonalPart2, of_apply, mul_apply]
  by_cases hab : w a = w b
  · rw [ite_of_pos hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (w a) (w c) with h | h | h
    · rw [hM a c h, zero_mul, ite_of_neg h.ne, zero_mul]
    · rw [ite_of_pos h, ite_of_pos (h.symm.trans hab)]
    · rw [hN c b (h.trans_eq hab), mul_zero, ite_of_neg (h.trans_eq hab).ne, mul_zero]
  · rw [ite_of_neg hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : w a = w c
    · by_cases h2 : w c = w b
      · exact absurd (h1.trans h2) hab
      · rw [ite_of_neg h2, mul_zero]
    · rw [ite_of_neg h1, zero_mul]

theorem weightDiagonalPart_add (w : Fin n → ℤ) (M N : SquareMatrix n K) : weightDiagonalPart2 w (M + N) = weightDiagonalPart2 w M + weightDiagonalPart2 w N := by
  ext a b; simp only [weightDiagonalPart2, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem weightDiagonalPart_scalar (w : Fin n → ℤ) (c : K) : weightDiagonalPart2 w (c • (1 : SquareMatrix n K)) = c • 1 := by
  ext a b; simp only [weightDiagonalPart2, of_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem isWeightFiltered_scalar (w : Fin n → ℤ) (c : K) : isWeightFiltered w (c • (1 : SquareMatrix n K)) := by
  intro a b hab
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  simp [Matrix.smul_apply, one_apply, this]

theorem conj_mul_distrib {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (X Y : SquareMatrix n K) :
    inv7 * (X * Y) * Q = (inv7 * X * Q) * (inv7 * Y * Q) := by
  calc inv7 * (X * Y) * Q = inv7 * X * (Q * inv7) * Y * Q := by rw [hQ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem conj_cancel {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (X : SquareMatrix n K) : Q * (inv7 * X * Q) * inv7 = X := by
  calc Q * (inv7 * X * Q) * inv7 = (Q * inv7) * X * (Q * inv7) := by simp only [mul_assoc]
    _ = X := by rw [hQ, one_mul, mul_one]

def filteredStabilizerAlgebra {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (hQ' : inv7 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (Vec2 n K)) : Subalgebra K (SquareMatrix n K) where
  carrier := {X | isWeightFiltered w (inv7 * X * Q) ∧ ∀ v ∈ s, (Q * weightDiagonalPart2 w (inv7 * X * Q) * inv7) *ᵥ v ∈ s}
  mul_mem' := by
    intro X Y hX hY
    refine ⟨?_, fun v hWitness => ?_⟩
    · rw [conj_mul_distrib hQ]; exact isWeightFiltered_mul hX.1 hY.1
    · rw [conj_mul_distrib hQ, weightDiagonalPart_mul hX.1 hY.1]
      have e : Q * (weightDiagonalPart2 w (inv7 * X * Q) * weightDiagonalPart2 w (inv7 * Y * Q)) * inv7 =
          (Q * weightDiagonalPart2 w (inv7 * X * Q) * inv7) * (Q * weightDiagonalPart2 w (inv7 * Y * Q) * inv7) := by
        calc _ = Q * weightDiagonalPart2 w (inv7 * X * Q) * (inv7 * Q) * weightDiagonalPart2 w (inv7 * Y * Q) * inv7 := by
                rw [hQ', mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact hX.2 _ (hY.2 v hWitness)
  add_mem' := by
    intro X Y hX hY
    have e : inv7 * (X + Y) * Q = inv7 * X * Q + inv7 * Y * Q := by rw [mul_add, add_mul]
    refine ⟨?_, fun v hWitness => ?_⟩
    · intro a b hab; rw [e, Matrix.add_apply, hX.1 a b hab, hY.1 a b hab, add_zero]
    · rw [e, weightDiagonalPart_add, mul_add, add_mul, add_mulVec]
      exact s.add_mem (hX.2 v hWitness) (hY.2 v hWitness)
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    have e : inv7 * (c • (1 : SquareMatrix n K)) * Q = c • 1 := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hQ']
    refine ⟨?_, fun v hWitness => ?_⟩
    · rw [e]; exact isWeightFiltered_scalar w c
    · rw [e, weightDiagonalPart_scalar, mul_smul_comm, mul_one, smul_mul_assoc, hQ, smul_mulVec, one_mulVec]
      exact s.smul_mem c hWitness

theorem conj_eq_diagonal_of_eigen {Q inv7 : SquareMatrix n K} (hQ' : inv7 * Q = 1) (A : SquareMatrix n K) (c : Fin n → K)
    (h : ∀ b, A *ᵥ (fun i => Q i b) = c b • fun i => Q i b) : inv7 * A * Q = diagonal c := by
  have e : A * Q = Q * diagonal c := by
    ext i b
    have := congrFun (h b) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, this, mul_diagonal, mul_comm]
  rw [mul_assoc, e, ← mul_assoc, hQ', one_mul]

theorem conj_ad_entry_weight_shift [CharZero K] {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (w : Fin n → ℤ) (h : Vec2 n K)
    (hD : inv7 * ad L K h * Q = diagonal fun b => (w b : K)) (i : ℤ) (x : Vec2 n K)
    (hx : ad L K h *ᵥ x = (i : K) • x) :
    ∀ a b, (inv7 * ad L K x * Q) a b ≠ 0 → w a = w b + i := by
  have e := PureShimura2.L.ad_bracket_eq_commutator (L := L) h x
  rw [hx, ad_smul_of_linear] at e
  have e' := congrArg (fun X => inv7 * X * Q) e
  simp only [mul_sub, sub_mul, conj_mul_distrib hQ, hD, smul_mul_assoc, mul_smul_comm] at e'
  intro a b hNonzero
  by_contra hc
  apply hNonzero
  have := congrFun (congrFun e' a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
  have h0 : ((w a - w b - i : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have h1 : ((w a - w b - i : ℤ) : K) * (inv7 * ad L K x * Q) a b = 0 := by
    push_cast; linear_combination -this
  exact (mul_eq_zero.1 h1).resolve_left h0

end

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K]

def isAdEquivariant (X : SquareMatrix n K) : Prop := ∀ x, X * ad L K x = ad L K (X *ᵥ x) * X

theorem isAdEquivariant_mul {X Y : SquareMatrix n K} (hX : isAdEquivariant L X) (hY : isAdEquivariant L Y) : isAdEquivariant L (X * Y) := by
  intro x
  rw [mul_assoc, hY x, ← mul_assoc, hX, mul_assoc, mulVec_mulVec]

theorem isAdEquivariant_one : isAdEquivariant L (1 : SquareMatrix n K) := fun x => by rw [one_mul, one_mulVec, mul_one]

theorem isAdEquivariant_pow {X : SquareMatrix n K} (hX : isAdEquivariant L X) (m : ℕ) : isAdEquivariant L (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isAdEquivariant_one L
  | succ m ih => rw [pow_succ]; exact isAdEquivariant_mul L ih hX

theorem isAdEquivariant_inv {X Y : SquareMatrix n K} (hX : isAdEquivariant L X) (h1 : X * Y = 1) (h2 : Y * X = 1) : isAdEquivariant L Y := by
  intro x
  have e : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  calc Y * ad L K x = Y * (ad L K (X *ᵥ (Y *ᵥ x)) * X) * Y := by
          rw [e]; simp only [mul_assoc, h1, mul_one]
    _ = Y * (X * ad L K (Y *ᵥ x)) * Y := by rw [hX]
    _ = ad L K (Y *ᵥ x) * Y := by rw [← mul_assoc Y X, h2, one_mul]

theorem exists_basis_change_matrix (v : Module.Basis (Fin n) K (Vec2 n K)) :
    ∃ Q inv7 : SquareMatrix n K, Q * inv7 = 1 ∧ inv7 * Q = 1 ∧ ∀ b, (fun i => Q i b) = v b :=
  ⟨(Pi.basisFun K (Fin n)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun b => by ext i; simp [Module.Basis.toMatrix_apply]⟩

theorem conj_conj_cancel3 {Q inv7 : SquareMatrix n K} (hQ' : inv7 * Q = 1) (D : SquareMatrix n K) : inv7 * (Q * D * inv7) * Q = D := by
  rw [show inv7 * (Q * D * inv7) * Q = (inv7 * Q) * D * (inv7 * Q) by simp only [mul_assoc], hQ', one_mul, mul_one]

theorem isAdEquivariant_of_weight_scaling [CharZero K] (v : Module.Basis (Fin n) K (Vec2 n K)) (w : Fin n → ℤ) (h : Vec2 n K)
    (hWitness : ∀ b, ad L K h *ᵥ v b = (w b : K) • v b) (t : K) (ht : t ≠ 0) (lm : SquareMatrix n K)
    (hlm : ∀ b, lm *ᵥ v b = (t ^ (w b)) • v b) : isAdEquivariant L lm := by
  obtain ⟨Q, inv7, hQ, hQ', hcol⟩ := exists_basis_change_matrix v
  have hD : inv7 * ad L K h * Q = diagonal fun b => (w b : K) :=
    conj_eq_diagonal_of_eigen hQ' _ _ fun b => by rw [hcol]; exact hWitness b
  have hL : inv7 * lm * Q = diagonal fun b => t ^ (w b) :=
    conj_eq_diagonal_of_eigen hQ' _ _ fun b => by rw [hcol]; exact hlm b
  have key : ∀ c, lm * ad L K (v c) = ad L K (lm *ᵥ v c) * lm := by
    intro c
    rw [hlm c, ad_smul_of_linear, ← conj_cancel hQ (lm * ad L K (v c)), ← conj_cancel hQ ((t ^ w c • ad L K (v c)) * lm)]
    congr 2
    rw [conj_mul_distrib hQ, conj_mul_distrib hQ, hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hWeight16 := conj_ad_entry_weight_shift L hQ w h hD (w c) (v c) (hWitness c)
    ext a b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hM : (inv7 * ad L K (v c) * Q) a b = 0
    · simp [hM]
    · rw [hWeight16 a b hM, zpow_add₀ ht]; ring
  let f : Vec2 n K →ₗ[K] SquareMatrix n K := LinearMap.mulLeft K lm ∘ₗ PureShimura2.L.adLinear L K -
    (LinearMap.mulRight K lm ∘ₗ PureShimura2.L.adLinear L K) ∘ₗ lm.mulVecLin
  have hf : f = 0 := v.ext fun c => by
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← PureShimura2.L.ad_eq_ad_linear, key c, sub_self, LinearMap.zero_apply]
  intro x
  have := LinearMap.congr_fun hf x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← PureShimura2.L.ad_eq_ad_linear, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end

section
open Filter Topology
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [NormedField K]

theorem continuous_ad_mulVec (x : Vec2 n K) : Continuous fun M : SquareMatrix n K => ad L K (M *ᵥ x) := by
  have e : ∀ v : Vec2 n K, ad L K v = ∑ i, v i • (L.c i).map (Int.cast : ℤ → K) := fun v => rfl
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const

theorem isAdEquivariant_weightDiagonalPart {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (hQ' : inv7 * Q = 1) (w : Fin n → ℤ) (t : K) (ht : t ≠ 0)
    (hNormLe35 : ‖t‖ < 1) (lm : SquareMatrix n K) (hL : inv7 * lm * Q = diagonal fun b => t ^ (w b)) (hlm : isAdEquivariant L lm)
    (Y : SquareMatrix n K) (hY : isAdEquivariant L Y) (hGraded12 : isWeightFiltered w (inv7 * Y * Q)) :
    isAdEquivariant L (Q * weightDiagonalPart2 w (inv7 * Y * Q) * inv7) := by
  set d : Fin n → K := fun b => t ^ (w b) with hd
  have hdNe : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht
  let Λ : ℕ → SquareMatrix n K := fun m => Q * diagonal (fun b => (d b ^ m)⁻¹) * inv7
  have hLamEq4 : lm = Q * diagonal d * inv7 := by rw [← hL, conj_cancel hQ]
  have hDiagMul : ∀ D1 D2 : Fin n → K, Q * diagonal D1 * inv7 * (Q * diagonal D2 * inv7) = Q * diagonal (D1 * D2) * inv7 := by
    intro D1 D2
    rw [show Q * diagonal D1 * inv7 * (Q * diagonal D2 * inv7) = Q * (diagonal D1 * (inv7 * Q) * diagonal D2) * inv7 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have hPow8 : ∀ m : ℕ, lm ^ m = Q * diagonal (fun b => d b ^ m) * inv7 := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, hLamEq4, hDiagMul]
      have e : ((fun b => d b ^ m) * d) = fun b => d b ^ (m + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e]
  have h1 : ∀ m, lm ^ m * Λ m = 1 := by
    intro m
    rw [hPow8, hDiagMul]
    have : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : K) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (hdNe b))
    rw [this, diagonal_one, mul_one, hQ]
  have h2 : ∀ m, Λ m * lm ^ m = 1 := by
    intro m
    rw [hPow8, hDiagMul]
    have : ((fun b => (d b ^ m)⁻¹) * fun b => d b ^ m) = fun _ => (1 : K) := by
      funext b; exact inv_mul_cancel₀ (pow_ne_zero _ (hdNe b))
    rw [this, diagonal_one, mul_one, hQ]
  have hX : ∀ m, isAdEquivariant L (lm ^ m * Y * Λ m) := fun m =>
    isAdEquivariant_mul L (isAdEquivariant_mul L (isAdEquivariant_pow L hlm m) hY) (isAdEquivariant_inv L (isAdEquivariant_pow L hlm m) (h1 m) (h2 m))
  have hpr : ∀ m, inv7 * (lm ^ m * Y * Λ m) * Q =
      diagonal (fun b => d b ^ m) * (inv7 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    intro m
    rw [conj_mul_distrib hQ, conj_mul_distrib hQ, hPow8, conj_conj_cancel3 hQ']
    simp only [Λ]
    rw [conj_conj_cancel3 hQ']
  have hT : Tendsto (fun m => inv7 * (lm ^ m * Y * Λ m) * Q) atTop (𝓝 (weightDiagonalPart2 w (inv7 * Y * Q))) := by
    simp only [hpr]
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [diagonal_mul, mul_diagonal, weightDiagonalPart2, of_apply]
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · rw [ite_of_neg hab.ne, hGraded12 a b hab]
      simp only [mul_zero, zero_mul]
      exact tendsto_const_nhds
    · rw [ite_of_pos hab]
      have e : ∀ m : ℕ, d a ^ m * (inv7 * Y * Q) a b * (d b ^ m)⁻¹ = (inv7 * Y * Q) a b := by
        intro m
        have : d a = d b := by simp only [hd, hab]
        rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hdNe b)), one_mul]
      simp only [e]
      exact tendsto_const_nhds
    · rw [ite_of_neg hab.ne']
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
      have e : ∀ m : ℕ, d a ^ m * (inv7 * Y * Q) a b * (d b ^ m)⁻¹ = (t ^ (k + 1)) ^ m * (inv7 * Y * Q) a b := by
        intro m
        have : d a = d b * t ^ (k + 1) := by simp only [hd, hk, zpow_add₀ ht, zpow_natCast]
        rw [this, mul_pow]
        field_simp [pow_ne_zero m (hdNe b)]
      simp only [e]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := t ^ (k + 1))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hNormLe35 (Nat.succ_ne_zero k))).mul_const ((inv7 * Y * Q) a b)
      simpa using this
  have hc : Continuous fun M : SquareMatrix n K => Q * M * inv7 :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hX' : Tendsto (fun m => lm ^ m * Y * Λ m) atTop (𝓝 (Q * weightDiagonalPart2 w (inv7 * Y * Q) * inv7)) := by
    have := (hc.tendsto _).comp hT
    simpa only [Function.comp_def, conj_cancel hQ] using this
  intro x
  have hFc : Continuous fun M : SquareMatrix n K => M * ad L K x - ad L K (M *ᵥ x) * M :=
    (continuous_id.matrix_mul continuous_const).sub ((continuous_ad_mulVec L x).matrix_mul continuous_id)
  have hLimitComp := (hFc.tendsto _).comp hX'
  have hLimit : Tendsto (fun m => (lm ^ m * Y * Λ m) * ad L K x - ad L K ((lm ^ m * Y * Λ m) *ᵥ x) * (lm ^ m * Y * Λ m))
      atTop (𝓝 0) := by
    simp only [fun m => sub_eq_zero.2 (hX m x)]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique hLimitComp hLimit)

end

section
variable {n : ℕ} {K : Type} [NormedField K]

theorem card_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (n : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha hb)

theorem coeffValLe_mul {a b : ℝ} {X Y : SquareMatrix n K} (ha : 0 ≤ a) (hX : EntriesBounded2 a X) (hY : EntriesBounded2 b Y) :
    EntriesBounded2 ((n : ℝ) * (a * b)) (X * Y) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖X i k * Y k j‖ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp

theorem coeffValLe_add {a b : ℝ} {X Y : SquareMatrix n K} (hX : EntriesBounded2 a X) (hY : EntriesBounded2 b Y) : EntriesBounded2 (a + b) (X + Y) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX i j) (hY i j))

theorem coeffValLe_mono {a b : ℝ} {X : SquareMatrix n K} (hX : EntriesBounded2 a X) (hab : a ≤ b) : EntriesBounded2 b X := fun i j => (hX i j).trans hab

theorem coeffValLe_sum_norm (X : SquareMatrix n K) : EntriesBounded2 (∑ i, ∑ j, ‖X i j‖) X := fun i j =>
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem sum_norm_nonneg (X : SquareMatrix n K) : 0 ≤ ∑ i, ∑ j, ‖X i j‖ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coeffValLe_weightDiagonalPart (w : Fin n → ℤ) {c : ℝ} {M : SquareMatrix n K} (hc : 0 ≤ c) (hM : EntriesBounded2 c M) : EntriesBounded2 c (weightDiagonalPart2 w M) := fun a b => by
  simp only [weightDiagonalPart2, of_apply]
  split_ifs with h
  · exact hM a b
  · simpa using hc

theorem coeffValLe_finset_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → SquareMatrix n K) (h : ∀ i ∈ s, EntriesBounded2 (c i) (X i)) :
    EntriesBounded2 (∑ i ∈ s, c i) (∑ i ∈ s, X i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi a b)

theorem pow_card_eq_zero_of_nilpotent {F : Type} [Field F] (A : SquareMatrix n F) (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3
  exact h3

theorem exp_nilpotent_coeff_bound [CharZero K] (A : SquareMatrix n K) (hA : A ^ n = 0) : ∃ constE : ℝ, 0 ≤ constE ∧ ∀ (R : ℝ) (s : K), 1 ≤ R →
    ‖s‖ ≤ R → EntriesBounded2 (constE * R ^ n) (IsNilpotent.exp (s • A)) := by
  let c : ℕ → ℝ := fun i => ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * ∑ p, ∑ q, ‖(A ^ i) p q‖
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (norm_nonneg _) (sum_norm_nonneg _)
  refine ⟨∑ i ∈ Finset.range n, c i, Finset.sum_nonneg fun i _ => hc i, fun R s hR hs => ?_⟩
  have hsn : (s • A) ^ n = 0 := by rw [smul_pow, hA, smul_zero]
  rw [IsNilpotent.exp_eq_sum hsn, Finset.sum_mul]
  refine coeffValLe_finset_sum _ _ _ fun i hi => ?_
  intro p q
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul, norm_mul, norm_mul, norm_pow]
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h1 : ‖s‖ ^ i ≤ R ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hs i).trans (pow_le_pow_right₀ hR hi')
  have h2 : ‖(A ^ i) p q‖ ≤ ∑ p, ∑ q, ‖(A ^ i) p q‖ := coeffValLe_sum_norm _ p q
  calc ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (‖s‖ ^ i * ‖(A ^ i) p q‖)
      ≤ ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (R ^ n * ∑ p, ∑ q, ‖(A ^ i) p q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
          (norm_nonneg _)
    _ = c i * R ^ n := by simp only [c]; ring

theorem weight_conj_converges (w : Fin n → ℤ) (t : K) (ht : t ≠ 0) (hNormLe35 : ‖t‖ ≤ 1) (M : SquareMatrix n K) (hGraded12 : isWeightFiltered w M) (c : ℝ)
    (hc : EntriesBounded2 c M) (m : ℕ) :
    EntriesBounded2 (‖t‖ ^ m * c) (diagonal (fun b => (t ^ (w b)) ^ m) * M * diagonal (fun b => ((t ^ (w b)) ^ m)⁻¹) -
      weightDiagonalPart2 w M) := by
  intro a b
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a b)
  have hm0 : 0 ≤ ‖t‖ ^ m * c := mul_nonneg (pow_nonneg (norm_nonneg _) _) hc0
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, weightDiagonalPart2, of_apply]
  rcases lt_trichotomy (w a) (w b) with hab | hab | hab
  · rw [ite_of_neg hab.ne, hGraded12 a b hab]; simpa using hm0
  · rw [ite_of_pos hab, hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ ht)), one_mul,
      sub_self, norm_zero]
    exact hm0
  · rw [ite_of_neg hab.ne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
    have e : (t ^ w a) ^ m * M a b * ((t ^ w b) ^ m)⁻¹ = (t ^ (k + 1)) ^ m * M a b := by
      rw [hk, zpow_add₀ ht, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero m (zpow_ne_zero (w b) ht)]
    rw [e, sub_zero, norm_mul, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hNormLe35 (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
      (hc a b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end

section
variable {n : ℕ} (L : LieLattice2 n)

theorem conjugate_coeff_bound {l : ℕ} [Fact l.Prime] (h Z : Vec2 n ℚ_[l]) (𝔰 : Submodule ℚ_[l] (Vec2 n ℚ_[l])) (T lam : SquareMatrix n ℚ_[l])
    (e : ℕ) (he : 0 < e) {Q inv7 : SquareMatrix n ℚ_[l]} (hQ : Q * inv7 = 1) (hQ' : inv7 * Q = 1) (w : Fin n → ℤ)
    (hD : inv7 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]))
    (hL : inv7 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b)) (hEigen13 : isAdEquivariant L lam)
    (hT : isAutomorphismMatrix L T) (hFix17 : T *ᵥ h = h) (hTs : ∀ a ∈ 𝔰, T *ᵥ a = a) (hDataZ : Z ∈ 𝔰)
    (hNilp : IsNilpotent (ad L ℚ_[l] Z)) :
    ∃ C : ℝ, ∀ ϑ : SquareMatrix n ℚ_[l], isAutomorphismMatrix L ϑ → EntriesBounded2 1 ϑ → EntriesBounded2 1 ϑ⁻¹ → ϑ ∈ filteredStabilizerAlgebra hQ hQ' w 𝔰 →
      ϑ⁻¹ ∈ filteredStabilizerAlgebra hQ hQ' w 𝔰 → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ (l : ℝ) ^ B →
      EntriesBounded2 C ((IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ) * T *
        (IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ)⁻¹) := by
  set t : ℚ_[l] := (l : ℚ_[l]) ^ e with htDef2
  have hOneLtL : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hLPos : (0 : ℝ) < l := zero_lt_one.trans hOneLtL
  have hnl : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  have hnt : ‖t‖ = ((l : ℝ)⁻¹) ^ e := by rw [htDef2, norm_pow, hnl]
  have hTNeZero : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hInvLtOne : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hOneLtL
  have hNormLe35 : ‖t‖ < 1 := by rw [hnt]; exact pow_lt_one₀ (inv_nonneg.2 hLPos.le) hInvLtOne he.ne'
  have hTNormLe : ‖t‖ ≤ (l : ℝ)⁻¹ := by
    rw [hnt]; exact pow_le_of_le_one (inv_nonneg.2 hLPos.le) hInvLtOne.le he.ne'
  have hCommute : T * ad L ℚ_[l] h = ad L ℚ_[l] h * T := by have := hT.2 h; rwa [hFix17] at this
  have hBlockZero : ∀ a b, w a ≠ w b → (inv7 * T * Q) a b = 0 := by
    intro a b hab
    have e1 := congrArg (fun X => inv7 * X * Q) hCommute
    simp only [conj_mul_distrib hQ, hD] at e1
    have e2 := congrFun (congrFun e1 a) b
    simp only [mul_diagonal, diagonal_mul] at e2
    have h0 : ((w a : ℚ_[l]) - w b) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hab
    have hEntryZero : ((w a : ℚ_[l]) - w b) * (inv7 * T * Q) a b = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 hEntryZero).resolve_left h0
  have hBlockDiag : isWeightFiltered w (inv7 * T * Q) := fun a b hab => hBlockZero a b hab.ne
  have hConjTFixed : weightDiagonalPart2 w (inv7 * T * Q) = inv7 * T * Q := by
    ext a b; simp only [weightDiagonalPart2, of_apply]
    split_ifs with hab
    · rfl
    · exact (hBlockZero a b hab).symm
  obtain ⟨constE, hCE, hE⟩ := exp_nilpotent_coeff_bound (ad L ℚ_[l] Z) (pow_card_eq_zero_of_nilpotent _ hNilp)
  have hQBound := sum_norm_nonneg Q
  have hQInvBound := sum_norm_nonneg inv7
  have hTBound := sum_norm_nonneg T
  set qNormSum := ∑ i, ∑ j, ‖Q i j‖
  set qInvNormSum := ∑ i, ∑ j, ‖inv7 i j‖
  set tNormSum := ∑ i, ∑ j, ‖T i j‖
  have hc1 : 0 ≤ (n : ℝ) * (n * (n * (qInvNormSum * 1) * tNormSum) * 1) :=
    card_mul_nonneg (card_mul_nonneg (card_mul_nonneg hQInvBound zero_le_one) hTBound) zero_le_one
  set nestedScale : ℝ := (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (qInvNormSum * 1) * tNormSum) * 1) * qNormSum)
  have hCorrectionNonneg : 0 ≤ nestedScale := card_mul_nonneg hc1 hQBound
  set K1 : ℝ := (n : ℝ) * ((n : ℝ) * (qNormSum * nestedScale) * qInvNormSum)
  have hK1 : 0 ≤ K1 := card_mul_nonneg (card_mul_nonneg hQBound hCorrectionNonneg) hQInvBound
  refine ⟨K1 + (n : ℝ) * ((n : ℝ) * (constE * K1) * constE), ?_⟩
  intro ϑ hThetaSpec hb1 hb2 hStabilizes hInvPreserves B s hs
  set R : ℝ := (l : ℝ) ^ B with hRDef
  have hR : 1 ≤ R := one_le_pow₀ hOneLtL.le
  set m := 2 * n * B with hm
  set A := ad L ℚ_[l] Z
  have hAn : A ^ n = 0 := pow_card_eq_zero_of_nilpotent _ hNilp
  have hnil : IsNilpotent (s • A) := ⟨n, by rw [smul_pow, hAn, smul_zero]⟩
  set E := IsNilpotent.exp (s • A)
  set E' := IsNilpotent.exp (-(s • A))
  have hExpMulExpNeg : E * E' = 1 := IsNilpotent.exp_mul_exp_neg_self hnil
  have hECoeffBound : EntriesBounded2 (constE * R ^ n) E := hE R s hR hs
  have hExpCoeff : EntriesBounded2 (constE * R ^ n) E' := by
    show EntriesBounded2 _ (IsNilpotent.exp (-(s • A)))
    rw [← neg_smul]; exact hE R (-s) hR (by rwa [norm_neg])
  have hDetUnit3 : IsUnit ϑ.det := (Matrix.isUnit_iff_isUnit_det ϑ).1 hThetaSpec.1
  have hThetaMulInv : ϑ * ϑ⁻¹ = 1 := Matrix.mul_nonsing_inv ϑ hDetUnit3
  have hInvMulTheta : ϑ⁻¹ * ϑ = 1 := Matrix.nonsing_inv_mul ϑ hDetUnit3
  set d : Fin n → ℚ_[l] := fun b => t ^ (w b) with hd
  have hdNe : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ hTNeZero
  have hLamEq4 : lam = Q * diagonal d * inv7 := by rw [← hL, conj_cancel hQ]
  have hDiagMul : ∀ D1 D2 : Fin n → ℚ_[l], Q * diagonal D1 * inv7 * (Q * diagonal D2 * inv7) = Q * diagonal (D1 * D2) * inv7 := by
    intro D1 D2
    rw [show Q * diagonal D1 * inv7 * (Q * diagonal D2 * inv7) = Q * (diagonal D1 * (inv7 * Q) * diagonal D2) * inv7 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have hPow8 : lam ^ m = Q * diagonal (fun b => d b ^ m) * inv7 := by
    induction m with
    | zero => simp [hQ]
    | succ k ih =>
      rw [pow_succ, ih, hLamEq4, hDiagMul]
      have hPowMulSucc : ((fun b => d b ^ k) * d) = fun b => d b ^ (k + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [hPowMulSucc]
  set Λ := Q * diagonal (fun b => (d b ^ m)⁻¹) * inv7
  have h1 : lam ^ m * Λ = 1 := by
    rw [hPow8, hDiagMul]
    have hPowMulInv : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : ℚ_[l]) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (hdNe b))
    rw [hPowMulInv, diagonal_one, mul_one, hQ]
  have hProdInv : (E * lam ^ m * ϑ)⁻¹ = ϑ⁻¹ * (Λ * E') := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv hExpMulExpNeg]
  rw [hProdInv]
  set Y := ϑ * T * ϑ⁻¹ with hYDef
  have e1 : E * lam ^ m * ϑ * T * (ϑ⁻¹ * (Λ * E')) = E * (lam ^ m * Y * Λ) * E' := by
    simp only [hYDef, mul_assoc]
  rw [e1]
  have hThetaMem7 : isAdEquivariant L ϑ := hThetaSpec.2
  have hThetaInvMem : isAdEquivariant L ϑ⁻¹ := isAdEquivariant_inv L hThetaMem7 hThetaMulInv hInvMulTheta
  have hYMem8 : isAdEquivariant L Y := isAdEquivariant_mul L (isAdEquivariant_mul L hThetaMem7 hT.2) hThetaInvMem
  have hConjYEq : inv7 * Y * Q = (inv7 * ϑ * Q) * (inv7 * T * Q) * (inv7 * ϑ⁻¹ * Q) := by
    simp only [hYDef, conj_mul_distrib hQ]
  have hConjY : isWeightFiltered w (inv7 * Y * Q) := by
    rw [hConjYEq]; exact isWeightFiltered_mul (isWeightFiltered_mul hStabilizes.1 hBlockDiag) hInvPreserves.1
  set conjLift := Q * weightDiagonalPart2 w (inv7 * Y * Q) * inv7 with hLiftEq8
  have hLiftMem4 : isAdEquivariant L conjLift := isAdEquivariant_weightDiagonalPart L hQ hQ' w t hTNeZero hNormLe35 lam hL hEigen13 Y hYMem8 hConjY
  set z := Q * weightDiagonalPart2 w (inv7 * ϑ * Q) * inv7
  set z' := Q * weightDiagonalPart2 w (inv7 * ϑ⁻¹ * Q) * inv7
  have hLiftEq : conjLift = z * T * z' := by
    have hConjExpand : z * T * z' = Q * (weightDiagonalPart2 w (inv7 * ϑ * Q) * (inv7 * T * Q) * weightDiagonalPart2 w (inv7 * ϑ⁻¹ * Q)) * inv7 := by
      simp only [z, z', mul_assoc]
    rw [hConjExpand, hLiftEq8, hConjYEq, weightDiagonalPart_mul (isWeightFiltered_mul hStabilizes.1 hBlockDiag) hInvPreserves.1, weightDiagonalPart_mul hStabilizes.1 hBlockDiag, hConjTFixed]
  have hZMulZInv : z * z' = 1 := by
    have hZMulZExpand : z * z' = Q * (weightDiagonalPart2 w (inv7 * ϑ * Q) * weightDiagonalPart2 w (inv7 * ϑ⁻¹ * Q)) * inv7 := by
      calc z * z' = Q * weightDiagonalPart2 w (inv7 * ϑ * Q) * (inv7 * Q) * weightDiagonalPart2 w (inv7 * ϑ⁻¹ * Q) * inv7 := by
            simp only [z, z', mul_assoc]
        _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have hAtOne := weightDiagonalPart_scalar w (1 : ℚ_[l])
    rw [one_smul] at hAtOne
    rw [hZMulZExpand, ← weightDiagonalPart_mul hStabilizes.1 hInvPreserves.1, ← conj_mul_distrib hQ, hThetaMulInv, mul_one, hQ', hAtOne, mul_one, hQ]
  have hLiftFixes : conjLift *ᵥ Z = Z := by
    have hZInvMemS : z' *ᵥ Z ∈ 𝔰 := hInvPreserves.2 Z hDataZ
    rw [hLiftEq, ← mulVec_mulVec, ← mulVec_mulVec, hTs _ hZInvMemS, mulVec_mulVec, hZMulZInv, one_mulVec]
  have hcomm : Commute conjLift A := by
    show conjLift * A = A * conjLift
    rw [hLiftMem4 Z, hLiftFixes]
  have hCommuteE : Commute conjLift E := by
    show Commute conjLift (IsNilpotent.exp (s • A))
    rw [IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, hAn, smul_zero])]
    exact Commute.sum_right _ _ _ fun i _ => ((hcomm.smul_right s).pow_right i).smul_right _
  set xm := lam ^ m * Y * Λ with hXmDef
  have hXm : xm = conjLift + Q * (inv7 * xm * Q - weightDiagonalPart2 w (inv7 * Y * Q)) * inv7 := by
    rw [mul_sub, sub_mul, conj_cancel hQ]; exact (add_sub_cancel _ _).symm
  have hsplit : E * xm * E' = conjLift + E * (Q * (inv7 * xm * Q - weightDiagonalPart2 w (inv7 * Y * Q)) * inv7) * E' := by
    conv_lhs => rw [hXm]
    rw [mul_add, add_mul, ← hCommuteE.eq, mul_assoc conjLift, hExpMulExpNeg, mul_one]
  rw [hsplit]
  have hConjYCoeff : EntriesBounded2 nestedScale (inv7 * Y * Q) := by
    rw [show inv7 * Y * Q = inv7 * ϑ * T * ϑ⁻¹ * Q by simp only [hYDef, mul_assoc]]
    exact coeffValLe_mul hc1 (coeffValLe_mul (card_mul_nonneg (card_mul_nonneg hQInvBound zero_le_one) hTBound)
      (coeffValLe_mul (card_mul_nonneg hQInvBound zero_le_one) (coeffValLe_mul hQInvBound (coeffValLe_sum_norm inv7) hb1) (coeffValLe_sum_norm T)) hb2) (coeffValLe_sum_norm Q)
  have hLiftCoeff2 : EntriesBounded2 K1 conjLift :=
    coeffValLe_mul (card_mul_nonneg hQBound hCorrectionNonneg) (coeffValLe_mul hQBound (coeffValLe_sum_norm Q) (coeffValLe_weightDiagonalPart w hCorrectionNonneg hConjYCoeff)) (coeffValLe_sum_norm inv7)
  have hNormPowNonneg : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hpr : inv7 * xm * Q = diagonal (fun b => d b ^ m) * (inv7 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    rw [hXmDef, conj_mul_distrib hQ, conj_mul_distrib hQ, hPow8, conj_conj_cancel3 hQ', conj_conj_cancel3 hQ']
  have hScaledCoeffBound : EntriesBounded2 (‖t‖ ^ m * nestedScale) (inv7 * xm * Q - weightDiagonalPart2 w (inv7 * Y * Q)) := by
    rw [hpr]; exact weight_conj_converges w t hTNeZero hNormLe35.le _ hConjY nestedScale hConjYCoeff m
  have hProdBound := coeffValLe_mul (card_mul_nonneg hQBound (mul_nonneg hNormPowNonneg hCorrectionNonneg)) (coeffValLe_mul hQBound (coeffValLe_sum_norm Q) hScaledCoeffBound) (coeffValLe_sum_norm inv7)
  have hKNonneg : 0 ≤ (n : ℝ) * ((n : ℝ) * (qNormSum * (‖t‖ ^ m * nestedScale)) * qInvNormSum) :=
    card_mul_nonneg (card_mul_nonneg hQBound (mul_nonneg hNormPowNonneg hCorrectionNonneg)) hQInvBound
  have hCoeffNonneg : 0 ≤ constE * R ^ n := mul_nonneg hCE (pow_nonneg (zero_le_one.trans hR) _)
  have hProdCoeff2 := coeffValLe_mul (card_mul_nonneg hCoeffNonneg hKNonneg) (coeffValLe_mul hCoeffNonneg hECoeffBound hProdBound) hExpCoeff
  refine coeffValLe_mono (coeffValLe_add hLiftCoeff2 hProdCoeff2) (add_le_add le_rfl ?_)
  have hRPowSq : R ^ n * R ^ n = (l : ℝ) ^ m := by
    rw [hRDef, ← pow_mul, ← pow_add, hm]; congr 1; ring
  have hρ : ‖t‖ ^ m * (R ^ n * R ^ n) ≤ 1 := by
    rw [hRPowSq]
    calc ‖t‖ ^ m * (l : ℝ) ^ m ≤ ((l : ℝ)⁻¹) ^ m * (l : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hTNormLe m) (pow_nonneg hLPos.le _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hLPos.ne', one_pow]
  have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * (constE * K1) * constE) := card_mul_nonneg (card_mul_nonneg hCE hK1) hCE
  calc (n : ℝ) * ((n : ℝ) * (constE * R ^ n * ((n : ℝ) * ((n : ℝ) * (qNormSum * (‖t‖ ^ m * nestedScale)) * qInvNormSum))) * (constE * R ^ n))
      = (n : ℝ) * ((n : ℝ) * (constE * K1) * constE) * (‖t‖ ^ m * (R ^ n * R ^ n)) := by simp only [K1]; ring
    _ ≤ (n : ℝ) * ((n : ℝ) * (constE * K1) * constE) * 1 := mul_le_mul_of_nonneg_left hρ hfac
    _ = _ := mul_one _

end

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K]

theorem mem_filteredStabilizerAlgebra {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (hQ' : inv7 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (Vec2 n K)) (X : SquareMatrix n K) :
    X ∈ filteredStabilizerAlgebra hQ hQ' w s ↔ (isWeightFiltered w (inv7 * X * Q) ∧ ∀ v ∈ s, (Q * weightDiagonalPart2 w (inv7 * X * Q) * inv7) *ᵥ v ∈ s) :=
  Iff.rfl

theorem ad_zero_weight_mem {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (hQ' : inv7 * Q = 1) (w : Fin n → ℤ) (h : Vec2 n K)
    (hD : inv7 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (Vec2 n K)) (x : Vec2 n K)
    (hx : ad L K h *ᵥ x = ((0 : ℤ) : K) • x) (hxn : ∀ b ∈ s, ad L K b *ᵥ x ∈ s) :
    ad L K x ∈ filteredStabilizerAlgebra hQ hQ' w s := by
  have hWeight16 := conj_ad_entry_weight_shift L hQ w h hD 0 x hx
  have hm : weightDiagonalPart2 w (inv7 * ad L K x * Q) = inv7 * ad L K x * Q := by
    ext a b; simp only [weightDiagonalPart2, of_apply]
    split_ifs with hab
    · rfl
    · by_contra hNonzero
      exact hab (by have := hWeight16 a b (Ne.symm hNonzero); omega)
  rw [mem_filteredStabilizerAlgebra]
  refine ⟨fun a b hab => ?_, fun v hWitness => ?_⟩
  · by_contra hNonzero
    have := hWeight16 a b hNonzero
    omega
  · rw [hm, conj_cancel hQ, PureShimura2.L.ad_mul_vec_antisymm]
    exact s.neg_mem (hxn v hWitness)

theorem ad_pos_weight_mem {Q inv7 : SquareMatrix n K} (hQ : Q * inv7 = 1) (hQ' : inv7 * Q = 1) (w : Fin n → ℤ) (h : Vec2 n K)
    (hD : inv7 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (Vec2 n K)) (i : ℤ) (hi : 0 < i)
    (x : Vec2 n K) (hx : ad L K h *ᵥ x = (i : K) • x) : ad L K x ∈ filteredStabilizerAlgebra hQ hQ' w s := by
  have hWeight16 := conj_ad_entry_weight_shift L hQ w h hD i x hx
  have hm : weightDiagonalPart2 w (inv7 * ad L K x * Q) = 0 := by
    ext a b; simp only [weightDiagonalPart2, of_apply, Matrix.zero_apply]
    split_ifs with hab
    · by_contra hNonzero
      have := hWeight16 a b hNonzero
      omega
    · rfl
  rw [mem_filteredStabilizerAlgebra]
  refine ⟨fun a b hab => ?_, fun v _ => ?_⟩
  · by_contra hNonzero
    have := hWeight16 a b hNonzero
    omega
  · rw [hm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact s.zero_mem

end

theorem sublattice_volume_contraction : isotropicDecay := by
  intro n L l _ h Z 𝔰 T lam e he hfx hEigen13 hT hTs hDataZ hNilp
  obtain ⟨v, w, hw⟩ := exists_weight_basis_of_integral_eigen L h hfx
  have hWitness : ∀ b, ad L ℚ_[l] h *ᵥ v b = (w b : ℚ_[l]) • v b := fun b => Module.End.mem_eigenspace_iff.1 (hw b)
  obtain ⟨Q, inv7, hQ, hQ', hcol⟩ := exists_basis_change_matrix v
  have hD : inv7 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]) :=
    conj_eq_diagonal_of_eigen hQ' _ _ fun b => by rw [hcol]; exact hWitness b
  have hlv : ∀ b, lam *ᵥ v b = ((l : ℚ_[l]) ^ e) ^ (w b) • v b := fun b => hEigen13 (w b) (v b) (hw b)
  have hL : inv7 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b) :=
    conj_eq_diagonal_of_eigen hQ' _ _ fun b => by rw [hcol]; exact hlv b
  have hLamIn : isAdEquivariant L lam :=
    isAdEquivariant_of_weight_scaling L v w h hWitness _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) lam hlv
  have hFix17 : T *ᵥ h = h := hTs h (Set.mem_insert _ _)
  have hTFixesS : ∀ a ∈ 𝔰, T *ᵥ a = a := fun a ha => hTs a (Set.mem_insert_of_mem _ ha)
  obtain ⟨C, hC⟩ := conjugate_coeff_bound L h Z 𝔰 T lam e he hQ hQ' w hD hL hLamIn hT hFix17 hTFixesS hDataZ hNilp
  have hS : (wt L h 0 ⊓ lieNormalizer L 𝔰 ⊔ ⨆ i > 0, wt L h i) ≤
      (Subalgebra.toSubmodule (filteredStabilizerAlgebra hQ hQ' w 𝔰)).comap (PureShimura2.L.adLinear L ℚ_[l]) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hx0 : ad L ℚ_[l] h *ᵥ x = ((0 : ℤ) : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx.1
      have hxn : ∀ b ∈ 𝔰, ad L ℚ_[l] b *ᵥ x ∈ 𝔰 := by
        intro b hb
        have h2 := hx.2
        simp only [lieNormalizer, Submodule.mem_iInf] at h2
        exact h2 b hb
      show PureShimura2.L.adLinear L ℚ_[l] x ∈ filteredStabilizerAlgebra hQ hQ' w 𝔰
      rw [← PureShimura2.L.ad_eq_ad_linear]
      exact ad_zero_weight_mem L hQ hQ' w h hD 𝔰 x hx0 hxn
    · intro x hx
      have hxi : ad L ℚ_[l] h *ᵥ x = (i : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx
      show PureShimura2.L.adLinear L ℚ_[l] x ∈ filteredStabilizerAlgebra hQ hQ' w 𝔰
      rw [← PureShimura2.L.ad_eq_ad_linear]
      exact ad_pos_weight_mem L hQ hQ' w h hD 𝔰 i hi x hxi
  have hsub : Algebra.adjoin ℚ_[l] (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ lieNormalizer L 𝔰 ⊔ ⨆ i > 0, wt L h i)) ≤
      filteredStabilizerAlgebra hQ hQ' w 𝔰 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h3 := hS hx
    rw [Submodule.mem_comap, ← PureShimura2.L.ad_eq_ad_linear] at h3
    exact h3
  refine ⟨C, fun ϑ hK hadj B s hs => ?_⟩
  exact hC ϑ hK.1 hK.2.1 hK.2.2 (hsub (hadj ϑ (Set.mem_insert _ _)))
    (hsub (hadj ϑ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) B s (by exact_mod_cast hs)

end PureShimura2.E7
