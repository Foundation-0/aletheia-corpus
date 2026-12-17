/- Reading edition
Defines matrix equations involving derivations and a ring endomorphism, proves a
compatibility identity, and develops bounded algebraic specialization under coordinate and
rank conditions.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.G.GraphBoundsAndFunctionComposition
import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.PureShimura.F.FrameRealizationComparison
import P.PureShimura.R.RegularSubringResidueAndDerivations
import P.PureShimura.W.WeightedQuotientsUnderReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.J
open Matrix PureShimura2 PureShimura2.matrixSubring2
structure LayeredIndex (U : Type) (n N : ℕ) where
  hxPolar : Fin n → U → U → Prop
  z : Fin n → U
  β : Fin N → U
  hLine2 : Fin n → Fin N → U
  h : ∀ l r, hxPolar l (β r) (hLine2 l r)
abbrev PolynomialAction (n : ℕ) := Bool ⊕ Fin n
abbrev PreservesUpper (U : Type) (n : ℕ) := (Option (Fin n) × U × U) ⊕ (Fin n × Fin n)
section
variable {U A A' : Type} [Fintype U] [CommRing A] [CommRing A'] {n N : ℕ} (I : LayeredIndex U n N)
def DifferentialSystem (w : PolynomialAction n → Matrix U (Fin N) A) (κ : Option (Fin n) → Matrix U U A) (T : Matrix (Fin n) (Fin n) A)
    (Γ : Fin n → Matrix (Fin N) (Fin N) A) (e : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i u u', I.hxPolar i u u' → (w (.inl false) * Γ i + w (.inr i)) u = w (.inl false) u') ∧
  w (.inl true) * e = κ none * w (.inl false) ∧
  (κ none * w (.inl false)).submatrix I.z id = T * (w (.inl false)).submatrix I.z id ∧
  ∀ i, (κ (some i) * w (.inl false) + κ none * (w (.inl false) * Γ i + w (.inr i))).submatrix I.β id =
    ∑ l, T l i • (κ none * w (.inl false)).submatrix (I.hLine2 l) id
def EncodedDifferentialSystem (w : PolynomialAction n → Matrix U (Fin N) A) (k : PreservesUpper U n → A) := DifferentialSystem I w (fun o => of fun u v => k (.inl (o, u, v))) (of fun b i => k (.inr (b, i)))
def applyOperator (π : A →+* A) (d : Fin n → Derivation ℤ A A) : PolynomialAction n → A → A
  | .inl false => id
  | .inl true => π
  | .inr i => d i
def differentialCoefficients (d : Fin n → Derivation ℤ A A) (κ : U → U → A) (t : Fin n → A) : PreservesUpper U n → A
  | .inl (none, u, v) => κ u v
  | .inl (some i, u, v) => d i (κ u v)
  | .inr (b, i) => d i (t b)
variable {I} {w : PolynomialAction n → Matrix U (Fin N) A} {k : PreservesUpper U n → A} {Γ : Fin n → SquareMatrix N A} {e : SquareMatrix N A} (φ : A →+* A')
theorem EncodedDifferentialSystem.map (h : EncodedDifferentialSystem I w k Γ e) : EncodedDifferentialSystem I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => ?_, Matrix.ext fun p k => ?_, Matrix.ext fun p k => ?_, fun i => Matrix.ext fun p k => ?_⟩
  on_goal 1 => have := congrArg φ (congrFun (a i u u' n) k)
  on_goal 2 => have := congrArg φ (congrFun₂ b p k)
  on_goal 3 => have := congrArg φ (congrFun₂ c p k)
  on_goal 4 => have := congrArg φ (congrFun₂ (d i) p k)
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem EncodedDifferentialSystem.of_map_injective3 (f : Function.Injective φ) (h : EncodedDifferentialSystem I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ)) :
    EncodedDifferentialSystem I w k Γ e := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => f ?_, Matrix.ext fun p k => f ?_, Matrix.ext fun p k => f ?_,
    fun i => Matrix.ext fun p k => f ?_⟩
  on_goal 1 => have := congrFun (a i u u' n) k
  on_goal 2 => have := congrFun₂ b p k
  on_goal 3 => have := congrFun₂ c p k
  on_goal 4 => have := congrFun₂ (d i) p k
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem EncodedDifferentialSystem.indicatorWeight (h : EncodedDifferentialSystem I w k Γ e) (i : Fin n) : (w (.inl false)).submatrix I.β id * Γ i =
    (w (.inl false)).submatrix (I.hLine2 i) id - (w (.inr i)).submatrix I.β id :=
  eq_sub_of_add_eq (funext fun r => h.1 i _ _ (I.h i r))
omit [Fintype U] in
theorem solve {B X : SquareMatrix N A} {Y : SquareMatrix N A'} (u : IsUnit B.det) (h : B.map φ * Y = X.map φ) : Y = (B⁻¹ * X).map φ := by
  rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.one_mul]
theorem dropUnit (f : Function.Injective φ) (u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det)
    (h : ∃ Γ e, EncodedDifferentialSystem I (fun o => (w o).map φ) (φ ∘ k) Γ e) : ∃ Γ e, EncodedDifferentialSystem I w k Γ e := by
  obtain ⟨Γ, e, h⟩ := h
  have a := funext fun i => solve φ (u false) (Y := Γ i) (X := (w (.inl false)).submatrix (I.hLine2 i) id - (w (.inr i)).submatrix I.β id)
    ((h.indicatorWeight i).trans (Matrix.map_sub _ φ.map_sub _ _).symm)
  have b := solve φ (u true) (Y := e) (X := ((of fun u v => k (.inl (none, u, v))) * w (.inl false)).submatrix I.β id)
    ((congrArg (·.submatrix I.β id) h.2.1).trans (congrArg (submatrix · I.β id)
      (Matrix.map_mul (f := φ) (L := of fun u v => k (.inl (none, u, v))) (M := w (.inl false))).symm))
  rw [a, b] at h
  exact ⟨_, _, h.of_map_injective3 φ f⟩

theorem complexDimension2 {α β γ : Type} [Fintype β] (d : Derivation ℤ A A) (M : Matrix α β A) (M' : Matrix β γ A) :
    (M * M').map d = M.map d * M' + M * M'.map d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {π : A →+* A} {d : Fin n → Derivation ℤ A A} {κ : Matrix U U A} {t : Fin n → A} {j : Matrix U (Fin N) A}
theorem exists_solution_of_split_factorization {m : ℕ} {ρ : Matrix U (Fin m) A} {V : Matrix (Fin N) (Fin m) A} {W : Matrix (Fin m) (Fin N) A} {g : SquareMatrix m A}
    (monomialProduct : j * V = ρ) (hMemIff14 : V * W = 1) (a : ∀ i u u', I.hxPolar i u u' → ρ.map (d i) u = ρ u') (b : ρ.map π * g = κ * ρ)
    (c : ∀ b, (κ * ρ) (I.z b) = ∑ i, d i (t b) • ρ (I.z i))
    (e : ∀ i r, (κ * ρ).map (d i) (I.β r) = ∑ l, d i (t l) • (κ * ρ) (I.hLine2 l r)) :
    ∃ Γ e, EncodedDifferentialSystem I (fun o => j.map (applyOperator π d o)) (differentialCoefficients d κ t) Γ e := by
  have hRhoMulW : ρ * W = j := by rw [← monomialProduct, Matrix.mul_assoc, hMemIff14, Matrix.mul_one]
  have hDerivRel : ∀ i, j * (V.map (d i) * W) + j.map (d i) = ρ.map (d i) * W := fun i => by
    rw [← monomialProduct, complexDimension2, Matrix.add_mul, Matrix.mul_assoc, hMemIff14, Matrix.mul_one, Matrix.mul_assoc, add_comm]
  have hKappaMul : κ * j = κ * ρ * W := by rw [Matrix.mul_assoc, hRhoMulW]
  refine ⟨fun i => V.map (d i) * W, V.map π * g * W, fun i u u' h => ?_, ?_, ?_, fun i => ?_⟩
  · exact (congrFun (hDerivRel i) u).trans ((congrArg (· ᵥ* W) (a i u u' h)).trans (congrFun hRhoMulW u'))
  · change j.map π * _ = κ * j
    rw [hKappaMul, ← b, ← monomialProduct, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  · change (κ * j).submatrix I.z id = (of fun b i => d i (t b)) * j.submatrix I.z id
    rw [hKappaMul, ← hRhoMulW]
    funext p
    refine (congrArg (· ᵥ* W) (c p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply (M := of fun b i => d i (t b))]
    rfl
  · change (κ.map (d i) * j + κ * (j * (V.map (d i) * W) + j.map (d i))).submatrix I.β id =
      ∑ l, d i (t l) • (κ * j).submatrix (I.hLine2 l) id
    rw [hDerivRel, hKappaMul, ← hRhoMulW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← complexDimension2]
    funext p
    refine (congrArg (· ᵥ* W) (e i p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply]
    rfl
theorem flat (h : EncodedDifferentialSystem I (fun o => j.map (applyOperator π d o)) (differentialCoefficients d κ t) Γ e) {Z : SquareMatrix N A} (z : Z * j.submatrix I.β id = 1)
    (ch : ∀ i a, d i (π a) = ∑ l, d i (t l) * π (d l a)) (i : Fin n) :
    e.map (d i) + e * Γ i = (∑ l, d i (t l) • (Γ l).map π) * e := by
  have b : ∀ f : Fin N → U, (j.submatrix f id).map π * e = (κ * j).submatrix f id := fun f => congrArg (·.submatrix f id) h.2.1
  have g : ∀ l, j.submatrix I.β id * Γ l = j.submatrix (I.hLine2 l) id - (j.submatrix I.β id).map (d l) := h.indicatorWeight
  have c : ((κ * j).submatrix I.β id).map (d i) + (κ * j).submatrix I.β id * Γ i = ∑ l, d i (t l) • (κ * j).submatrix (I.hLine2 l) id := by
    refine Eq.trans ?_ (h.2.2.2 i)
    change ((κ * j).map (d i) + κ * j * Γ i).submatrix I.β id = (κ.map (d i) * j + κ * (j * Γ i + j.map (d i))).submatrix I.β id
    rw [complexDimension2, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_comm (κ * j.map _)]
  have f : ((j.submatrix I.β id).map π).map (d i) = ∑ l, d i (t l) • ((j.submatrix I.β id).map (d l)).map π :=
    Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact ch i _
  have z' : Z.map π * (j.submatrix I.β id).map π = 1 := by rw [← Matrix.map_mul, z, Matrix.map_one _ π.map_zero π.map_one]
  simp only [← b] at c
  generalize j.submatrix I.β id = B at *
  refine (IsUnit.of_mul_eq_one_right _ z').mul_left_cancel ?_
  rw [complexDimension2, f, add_assoc, ← eq_sub_iff_add_eq', mul_assoc, ← mul_add] at c
  rw [c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, g,
    Matrix.map_sub _ π.map_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

section
variable {P : isChartPlace A N n} (ok : P.withinBounds)
include ok
theorem covariant_derivative_matrix_identity (i : Fin n) (r : Vec2 N A) : (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) =
    (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i + (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := by
  funext j
  have a : (of fun j => r ᵥ* P.c j).map (P.d i) j = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) :=
    congrFun (complexDimension2 (P.d i) (of fun _ : Unit => r) (P.c j)) ()
  have b : ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j = r ᵥ* continuous_ad P.c ((P.Γ i)ᵀ j) := by
    rw [continuous_ad, vecMul_sum]
    funext k
    simp only [vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply]
  change (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j = (of fun j => r ᵥ* P.c j).map (P.d i) j + (r ᵥ* P.c j) ᵥ* P.Γ i +
    ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 (ok.shiftDerivation i j), vecMul_add, vecMul_add]
  abel
theorem exists_right_inverse [NoZeroDivisors A] [CharZero A] : ∃ X : Matrix (Fin N) (Fin n) A, P.l * X = 1 := by
  have a : continuous_ad P.c P.h *ᵥ P.h = 0 := funext fun k => by
    refine add_self_eq_zero.1 ?_
    simp only [continuous_ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring
  have b : P.l *ᵥ P.h = 0 := neg_eq_zero.1 (by rw [← neg_mulVec, ← ok.inducedMap.2, ← mulVec_mulVec, a, mulVec_zero])
  refine ⟨(of fun i => P.d i ∘ P.h - P.Γ i *ᵥ P.h)ᵀ, Matrix.ext fun p i => ?_⟩
  have c : P.d i (P.l p ⬝ᵥ P.h) = (P.d i ∘ P.l p) ⬝ᵥ P.h + P.l p ⬝ᵥ (P.d i ∘ P.h) :=
    congrFun₂ (complexDimension2 (P.d i) P.l (of fun k (_ : Unit) => P.h k)) p ()
  have e : (P.d i ∘ P.l p + P.l p ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.hsCompat i p
  rw [show P.l p ⬝ᵥ P.h = 0 from congrFun b p, map_zero] at c
  rw [add_dotProduct, ← dotProduct_mulVec] at e
  change P.l p ⬝ᵥ (P.d i ∘ P.h - P.Γ i *ᵥ P.h) = _
  rw [dotProduct_sub, Matrix.one_apply]
  simp only [eq_comm (a := p)]
  split_ifs at e ⊢ <;> linear_combination -c - e
end
end

open K (levelPowerOperator smallCols Place2 polyQbar IsBoundedDefinable hasGraphSizeBound BoundedGraphInput hcLe3 scaleOfGrowthBound Sc predicate_bound_at_level le_affineLineGrading_of_le)
open MatrixGroup (AuxiliaryBounds TorsionExponents Is AlgNumbers)
open M (hCrossIntegral FrobeniusNorm GeneralPosition2 SubFamily IsBoundedIntegral)
structure GenericDerivativeAndHeightInputs (F : ℕ → ℕ) : Prop where
  g : MonotoneWithAckermannLowerBound F
  adjugateTracePairing : K.complexEquivalenceExtension
  wi : K.complexFiberWitnesses
  hrZeroCond : K.coordinateHeightTransfer
  r1 : M.AlgRelTransitivity F
  gatherAt : genericDerivativeBound F
  existsDigitVector : boundedGenericValueLocus F
section
variable {F : ℕ → ℕ} {R R' : ℕ} {α β γ σ : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [FiniteCoords ℂ γ] [Fintype σ] {a : α} {x : β}
theorem algebraic_over_coords_mono (h : firstRadius ℂ R a x) (l : R ≤ R') : firstRadius ℂ R' a x := fun j => (h j).imp fun _ k => ⟨AlgebraicHeight.permutation_expansion_mono k.1 l, k.2⟩
theorem algebraic_over_coords_pi {y : σ → β} : firstRadius ℂ R a y ↔ ∀ i, firstRadius ℂ R a (y i) := ⟨fun h i j => h (i, j), fun h j => h j.1 j.2⟩
theorem algebraic_over_coords_prod {y : γ} (h : firstRadius ℂ R a x) (h' : firstRadius ℂ R a y) : firstRadius ℂ R a (x, y) := Sum.rec h h'
theorem algebraic_over_prepend_coords {c : γ} (h : firstRadius ℂ R x c) : firstRadius ℂ R (a, x) c := fun j => by
  obtain ⟨P, p, e, t, n⟩ := h j
  have v : ∀ t : ℂ, ev (K := ℂ) ((a, x), t) (MvPolynomial.rename (Sum.map Sum.inr id) P) = ev (x, t) P := fun t =>
    (MvPolynomial.eval_rename _ _ _).trans (congrArg (MvPolynomial.eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact ⟨_, AlgebraicHeight.boundedPoly_rename (Sum.inr_injective.sumMap Function.injective_id) p, (v _).trans e, t, (v t).trans_ne n⟩
variable (H : GenericDerivativeAndHeightInputs F) (b : ScaleAtLeast65536 R) {f : β → γ} (i : ℕ) (hf : hasGraphSizeBound complexEquality (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods i)) f 30)
theorem growth_bound_le_scale_add_four (j : ℕ) (l : j ≤ 36 := by omega) : A j ((scaleOfGrowthBound H.g b).affineLineGrading i) ≤ (scaleOfGrowthBound H.g b).affineLineGrading (i + 4) :=
  (K.aLeM H.g (n := 4) l _).trans_eq ((Function.iterate_add_apply F 4 i R).symm.trans (congrArg (F^[·] R) (add_comm 4 i)))
include hf
theorem apply_algebraic_over_input (x : β) : firstRadius ℂ (A 32 ((scaleOfGrowthBound H.g b).affineLineGrading i)) x (f x) :=
  ((H.wi β γ _ ((hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods i)).exists_model_with_given_periods 30) (levelPowerOperator.of_prod_fst hf.g.c).le (levelPowerOperator.r hf.g.c).le _ hf.g.h () x _ rfl).2
    (Set.countable_singleton (f x))).1
theorem valClosure (c : lexKey ℂ α ≤ R) (h : firstRadius ℂ ((scaleOfGrowthBound H.g b).affineLineGrading i) a x) : firstRadius ℂ ((scaleOfGrowthBound H.g b).affineLineGrading (i + 5)) a (f x) := fun j =>
  algebraic_over_coords_mono (H.r1 α β _ ((scaleOfGrowthBound H.g b).exists_model_with_given_periods (i + 4)) (c.trans ((scaleOfGrowthBound H.g b).up (i := 0))) ((levelPowerOperator.of_prod_fst hf.g.c).le.trans (growth_bound_le_scale_add_four H b i 30)) a x _
    (algebraic_over_coords_mono h (scaleOfGrowthBound H.g b).up) (algebraic_over_prepend_coords fun _ => algebraic_over_coords_mono (apply_algebraic_over_input H b i hf x) (growth_bound_le_scale_add_four H b i 32) j)) ((scaleOfGrowthBound H.g b).succ_of_scale_by_q _).ge ()
theorem bounded_coords_map_add_four (h : hasBoundedCoords ℂ ((scaleOfGrowthBound H.g b).affineLineGrading i) x) : hasBoundedCoords ℂ ((scaleOfGrowthBound H.g b).affineLineGrading (i + 4)) (f x) := fun j =>
  AlgebraicHeight.alg_bound_mono (H.hrZeroCond.1 β γ _ ((hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods i)).exists_model_with_given_periods 32) ((levelPowerOperator.of_prod_fst hf.g.c).le.trans (AlgebraicHeight.monotone_A (by omega) _))
    ((levelPowerOperator.r hf.g.c).le.trans (AlgebraicHeight.monotone_A (by omega) _)) x _ (fun j => AlgebraicHeight.alg_bound_mono (h j) (AlgebraicHeight.le_ack_iterate2 32 _)) (apply_algebraic_over_input H b i hf x) j)
    (growth_bound_le_scale_add_four H b i 33)
end

section
variable {T : AuxiliaryBounds} {m : T.termModel} {n R R' : ℕ} (a : complementDigitSum m n) {x ξ : T.X} {B : Subgroup T.G} {ι : Type}
theorem frobenius_norm_mono (h : FrobeniusNorm m R) (l : R ≤ R') : FrobeniusNorm m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.predicate_bound_mono h.2.2.2.2.2 l⟩
theorem exists_polynomial_coord_evaluation {f : T.R} (h : SubFamily m R f) : ∃ p : (m.κ → ℂ) → ℂ, ArithmeticCompatibleForms ℂ R p ∧ ∀ x, T.ev x f = p (hCrossIntegral m x) := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨fun y => MvPolynomial.aeval y P, fun _ => ⟨MvPolynomial.rename (·, ()) (MvPolynomial.map (algebraMap AlgNumbers ℂ) P),
    AlgebraicHeight.boundedPoly_rename (Prod.mk_left_injective ()) ⟨le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) p.1, fun μ => ?_⟩,
    fun y => ((MvPolynomial.eval_rename (·, ()) (fun j => y j.1) _).trans (MvPolynomial.eval_map (algebraMap AlgNumbers ℂ) y P)).symm⟩, fun x => ev_aeval_coordinates m x P⟩
  rw [MvPolynomial.coeff_map]
  exact K.P.height_bound_map _ (p.2 μ)
theorem coord_mul_jacobian_degree_bound : T.extendedDegree (T.k * (T.n + 1) + 2) (m.z (a.I 0) * m.J a.I) := by
  rw [mul_comm (m.z _)]
  exact homogeneous_mul3 (j := 1) (ModPFrobenius.P.homogeneous_degree_of_index a.I) (m.hOneLeZ2 _)
theorem supported_on_smul (h : GeneralPosition2 ξ) (hx : a.Support2 x) (g : T.G) : a.Support2 (g • ξ) := fun e => hx (by
  rw [← inv_inv g, ← ev_rho_eq_ev_inv_smul, map_eq_zero_iff _ h, map_eq_zero_iff _ (T.ρ _).injective] at e
  rw [e, map_zero])
theorem val_algebraic_constant (q : AlgNumbers) : Val B x (algebraicConstants T q) q := ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, invariant_one, homogeneous_algebraMap3 q, homogeneous_one4,
  by simp, by rw [map_one, mul_one, phi_algebraicConstants], by rw [map_one, mul_one]; exact ((T.ev x).commutes q).symm⟩
theorem val_sum12 (s : Finset ι) {f : ι → T.F} {v : ι → ℂ} (h : ∀ i, Val B x (f i) (v i)) : Val B x (∑ i ∈ s, f i) (∑ i ∈ s, v i) :=
  Finset.sum_hom_rel (r := Val B x) val_zero14 fun i _ _ => val_add21 (h i)
theorem operator_map_algebraic_linear_comb [Fintype ι] {g : T.G} {π : T.F →+* T.F} (p : encodedChartWitness g π) (o : PolynomialAction n) (c : ι → AlgNumbers) (f : ι → T.F) :
    applyOperator π a.d o (∑ i, algebraicConstants T (c i) * f i) = ∑ i, algebraicConstants T (c i) * applyOperator π a.d o (f i) := by
  have e : ∀ q, π (algebraicConstants T q) = algebraicConstants T q := fun q => T.φ.injective (by
    rw [p, phi_algebraicConstants, P.ext_iota]; exact congrArg _ ((T.ρ _).commutes q))
  rcases o with (_ | _) | i
  exacts [rfl, by simp only [applyOperator, map_sum, map_mul, e], by
    simp only [applyOperator, map_sum, Derivation.leibniz, derivation_algebraic_number_zero, mul_zero, add_zero, smul_eq_mul]]
abbrev WittMultiIndex (κ : Type) [Fintype κ] (R d : ℕ) := {p : Fin (R + 1) × (κ → Fin (R * d + 1)) // ∑ i, (p.2 i).1 = d * p.1.1}
def modularAction {κ : Type} [Fintype κ] (R d : ℕ) (i : κ) (p : (κ → ℂ) → ℂ) (y : κ → ℂ) (μ : WittMultiIndex κ R d) : ℂ :=
  (∏ j, y j ^ (μ.1.2 j).1) / (y i * p y) ^ μ.1.1.1
open Classical in
theorem exists_normalized_monomial_spanning (hx : a.Support2 x) (R : ℕ) {p : (m.κ → ℂ) → ℂ} (hp : ∀ x, T.ev x (m.J a.I) = p (hCrossIntegral m x)) :
    ∃ φ : WittMultiIndex m.κ R (T.k * (T.n + 1) + 2) → T.F, (∀ x, a.Support2 x → ∀ μ, Val m.Γ x (φ μ) (modularAction R _ (a.I 0) p (hCrossIntegral m x) μ)) ∧
      ∀ f, Corresponds R m a (fun _ => True) f → ∃ c : _ → AlgNumbers, f = ∑ μ, algebraicConstants T (c μ) * φ μ := by
  have dg : ∀ μ : WittMultiIndex m.κ R (T.k * (T.n + 1) + 2), T.extendedDegree ((T.k * (T.n + 1) + 2) * μ.1.1.1) (∏ j, m.z j ^ (μ.1.2 j).1) := fun μ s x => by
    simp only [← μ.2, map_prod, map_pow, homogeneous_iff.1 (m.hOneLeZ2 _) s x, mul_pow, pow_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  choose φ hφ using fun μ => (T.mem_const_range_iff _).2 ⟨_, _, _, dg μ, homogeneous_pow5 (coord_mul_jacobian_degree_bound a) μ.1.1.1, rfl⟩
  have hPowNeZero : ∀ e, T.ι ((m.z (a.I 0) * m.J a.I) ^ e) ≠ 0 := fun e => by rw [map_pow]; exact pow_ne_zero _ (iota_ne_zero_of_ev_ne_zero hx)
  refine ⟨φ, fun x h μ => ?_, ?_⟩
  · have e : T.ev x ((m.z (a.I 0) * m.J a.I) ^ μ.1.1.1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h
    refine ⟨_, _, Finset.prod_induction _ (· ∈ T.fixedPoints m.Γ) (fun _ _ => invariant_mul2) invariant_one fun j _ => invariant_pow (P.z_mem_invariants j) _, _,
      invariant_pow (invariant_mul2 (P.z_mem_invariants _) (m.hJMem5 _)) _, dg μ, homogeneous_pow5 (coord_mul_jacobian_degree_bound a) _, e, by rw [hφ, div_mul_cancel₀ _ (hPowNeZero _)],
      (eq_div_iff e).1 ?_⟩
    simp only [modularAction, map_prod, map_pow, map_mul, hp, hCrossIntegral]
  rintro f ⟨e, le, Φ, fx, -, d, q⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : MvPolynomial m.κ AlgNumbers, Q.IsHomogeneous (e * (T.k * (T.n + 1) + 2)) ∧ MvPolynomial.aeval m.z Q = Φ := by
    obtain ⟨Q, rfl⟩ : ∃ Q, MvPolynomial.aeval m.z Q = Φ := (Algebra.adjoin_range_eq_range_aeval AlgNumbers m.z).le ((m.full _).1 fx)
    have := homogeneous_decomposition_unique d (fun i => homogeneous_aeval_coordinates m (Q.homogeneousComponent_isHomogeneous i))
      ((congrArg _ Q.sum_homogeneousComponent.symm).trans (map_sum _ _ _))
    by_cases h : e * (T.k * (T.n + 1) + 2) ∈ Finset.range (Q.totalDegree + 1)
    exacts [⟨_, Q.homogeneousComponent_isHomogeneous _, (this.1 _ h).trans (if_pos rfl)⟩,
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, (map_zero _).trans (this.2 h).symm⟩]
  have : Nonempty (WittMultiIndex m.κ R (T.k * (T.n + 1) + 2)) := ⟨⟨0, by simp⟩⟩
  choose! μ h1 h2 using fun ν (h : ν ∈ Q.support) => show ∃ μ : WittMultiIndex m.κ R (T.k * (T.n + 1) + 2), μ.1.1.1 = e ∧ ∀ j, (μ.1.2 j).1 = ν j from
    have s : ∑ j, ν j = e * (T.k * (T.n + 1) + 2) := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.1 h)
    ⟨⟨(⟨e, Nat.lt_succ_of_le le⟩, fun j => ⟨ν j, Nat.lt_succ_of_le (((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq s).trans (Nat.mul_le_mul_right _ le))⟩), s.trans (mul_comm _ _)⟩, rfl, fun _ => rfl⟩
  refine ⟨fun μ' => ∑ ν ∈ Q.support with μ ν = μ', Q.coeff ν, Eq.trans (T.φ.injective ?_)
    ((Finset.sum_fiberwise Q.support μ fun ν => algebraicConstants T (Q.coeff ν) * φ (μ ν)).symm.trans (Finset.sum_congr rfl fun μ' _ => ?_))⟩
  · rw [← map_pow, ← eq_div_iff (hPowNeZero e)] at q
    rw [q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν h => ?_
    rw [map_mul, map_mul, phi_algebraicConstants, hφ, h1 ν h, mul_div_assoc, Finset.prod_congr rfl fun j _ => congrArg (m.z j ^ ·) (h2 ν h j)]
  · rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν h => by rw [(Finset.mem_filter.1 h).2]
end

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : Sc) [K.CompatibleData complexEquality s] {κ U V M : Type} [Fintype κ] [Fintype U] [Fintype V] [Fintype M] {n N R d : ℕ}
  [levelPowerOperator s (Fintype.card κ) 0] [levelPowerOperator s (Fintype.card U) 0] [levelPowerOperator s (Fintype.card V) 0] [levelPowerOperator s (Fintype.card M) 0] [levelPowerOperator s n 0] [levelPowerOperator s N 0]
theorem hFactor8 {α β : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] {f : α → β} {j : ℕ} [h : BoundedGraphInput complexEquality s (fun p : α × Unit => f p.1) j] (l : j ≤ 26 := by decide) :
    hasGraphSizeBound complexEquality s f 30 :=
  have := levelPowerOperator.r h.p.g.c
  have := levelPowerOperator.of_prod_fst (levelPowerOperator.of_prod_fst h.p.g.c).le
  have i : Place2 ℂ s (fun p : α × β => p) (max j j + 1) := .id'
  have q : polyQbar ℂ s (fun p : α × β => ((p.1, ()), p.2)) (max j j + 1) :=
    ⟨i.c, Sum.rec (Sum.rec (fun y => i.h (.inl y)) (·.elim)) fun y => i.h (.inr y)⟩
  ⟨(h.p.g.comp _ _ _ (h' := q)).up⟩
open Classical in
theorem modular_action_complexity_bound [levelPowerOperator s R 0] [levelPowerOperator s d 0] (i : κ) {p : (κ → ℂ) → ℂ} (h : ArithmeticCompatibleForms ℂ R p) : hasGraphSizeBound complexEquality s (modularAction R d i p) 30 := by
  have := (Place2.of_dist_le2 (s := s) h).comp
  unfold modularAction
  exact hFactor8 s
theorem graph_bound_dot_product_matrix (c : U → V → M → ℂ) [smallCols ℂ s c 0] : hasGraphSizeBound complexEquality s (fun v : M → ℂ => of fun u k => c u k ⬝ᵥ v) 30 := hFactor8 s
theorem invariant_linear_specialization_test {C : Matrix U V ℂ → Prop} {Q : (PolynomialAction n → Matrix U V ℂ) × (κ → ℂ) → Prop} {S : ((PolynomialAction n × M) ⊕ κ → ℂ) → Prop}
    (c : coeffBound2 (s.affineLineGrading 0) C) (q : coeffBound2 (s.affineLineGrading 0) Q) (h : coeffBound2 (s.affineLineGrading 0) S) : IsBoundedDefinable complexEquality s (fun _ (p : (M → ℂ) × (U → V → M → ℂ)) =>
      C (of fun u k => p.2 u k ⬝ᵥ p.1) ∧ ∀ v, S v → Q (fun o => of fun u k => p.2 u k ⬝ᵥ fun μ => v (.inl (o, μ)), v ∘ .inr)) 30 := by
  have := (IsBoundedDefinable.of_dist_le2 (s := s) c).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := s) q).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := s) h).comp
  exact IsBoundedDefinable.up inferInstance (by decide)
variable (I : LayeredIndex U n N)
def GateVarIndex (v : Matrix U (Fin N) ℂ) : Prop := ¬(v.submatrix I.β id).det = 0 ∧ ∃ X : Matrix (Fin N) (Fin n) ℂ, v.submatrix I.z id * X = 1
def Qq (p : (PolynomialAction n → Matrix U (Fin N) ℂ) × (PreservesUpper U n → ℂ)) : Prop :=
  (∀ b, ¬((p.1 (.inl b)).submatrix I.β id).det = 0) → ∃ Γ e, EncodedDifferentialSystem I p.1 p.2 Γ e
theorem rank_conditions_invariant : coeffBound2 (s.affineLineGrading 30) (GateVarIndex I) := by
  unfold GateVarIndex
  exact K.predicate_bound_of_prod_unit s 30
theorem system_solvability_invariant : coeffBound2 (s.affineLineGrading 36) (Qq I) := by
  have : IsBoundedDefinable complexEquality s (fun _ (p : (PolynomialAction n → Matrix U (Fin N) ℂ) × (Option (Fin n) → Matrix U U ℂ) × Matrix (Fin n) (Fin n) ℂ) =>
      ∃ Γ e, DifferentialSystem I p.1 p.2.1 p.2.2 Γ e) 30 := by
    unfold DifferentialSystem
    exact IsBoundedDefinable.up inferInstance (by decide)
  have : IsBoundedDefinable complexEquality s (fun _ (p : (PolynomialAction n → Matrix U (Fin N) ℂ) × (PreservesUpper U n → ℂ)) => ∃ Γ e, EncodedDifferentialSystem I p.1 p.2 Γ e) 32 :=
    (this.comp _ (fun p : (PolynomialAction n → Matrix U (Fin N) ℂ) × (PreservesUpper U n → ℂ) =>
      (p.1, fun o => of fun u v => p.2 (.inl (o, u, v)), of fun b i => p.2 (.inr (b, i)))) _).up (by decide)
  unfold Qq
  exact predicate_bound_at_level s 36
theorem graph_bound_normalized_matrix : hasGraphSizeBound complexEquality s (fun v : Matrix U (Fin N) ℂ => v * (v.submatrix I.β id)⁻¹) 30 := hFactor8 s
theorem graph_bound_sum_alternating_minors (p q : Fin n → U) : hasGraphSizeBound complexEquality s (fun v : Matrix U (Fin N) ℂ =>
    of fun j k => ∑ i, (v (p i) k * v (q i) j - v (p i) j * v (q i) k)) 30 := hFactor8 s
theorem graph_bound_matrix_leibniz_sum : hasGraphSizeBound complexEquality s (fun p : SquareMatrix N ℂ × SquareMatrix N ℂ × SquareMatrix N ℂ => p.1 + p.2.1 * p.2.2 + p.2.2ᵀ * p.2.1) 30 := hFactor8 s
theorem graph_bound_inverse_trace_matrix : hasGraphSizeBound complexEquality s (fun c : Fin N → SquareMatrix N ℂ => (of fun i j => (c i * c j).trace)⁻¹) 30 := hFactor8 s
theorem graph_bound_scaled_congruence_entry (u v : U) (i : κ) [levelPowerOperator s R 0] [levelPowerOperator s d 0] {q : (κ → ℂ) → ℂ} (h : ArithmeticCompatibleForms ℂ R q) :
    hasGraphSizeBound complexEquality s (fun p : (Matrix U U ℂ × Matrix U (Fin N) ℂ × SquareMatrix N ℂ) × (κ → ℂ) =>
      (p.1.1 * p.1.2.1 * p.1.2.2 * (p.1.1 * p.1.2.1)ᵀ) u v * (p.2 i * q p.2) ^ d) 30 := by
  have := (Place2.of_dist_le2 (s := s) h).comp
  exact hFactor8 s
theorem graph_bound_coordinate_ratios (p : Fin n → κ) (i : κ) : hasGraphSizeBound complexEquality s (fun y : κ → ℂ => fun b => y (p b) / y i) 30 := hFactor8 s
end

section
variable {F : ℕ → ℕ} (H : GenericDerivativeAndHeightInputs F) {T : AuxiliaryBounds} {m : T.termModel} {n N R : ℕ} (a : complementDigitSum m n) {x ξ : T.X} {ε : T.F →+* ℂ} {g : T.G} {π : T.F →+* T.F}
  {U V κ : Type} [Fintype U] [Fintype V] [Fintype κ]
theorem coordinate_count_fun_le (h : Fintype.card κ ≤ R) : lexKey ℂ (κ → ℂ) ≤ R := ((Fintype.card_prod κ Unit).trans (mul_one _)).trans_le h
theorem level_power_operator_of_le (b : ScaleAtLeast65536 R) {k : ℕ} (h : k ≤ R) (i : ℕ) : levelPowerOperator (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods i)) k 0 := ⟨h.trans ((scaleOfGrowthBound H.g b).up (Nat.zero_le i))⟩
theorem quintic_arith_bound (b : ScaleAtLeast65536 R) (k i : ℕ) {j : ℕ} [levelPowerOperator (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods 0)) k j] (l : j ≤ 9 := by decide) :
    levelPowerOperator (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods (i + 1))) k 0 := ⟨((le_affineLineGrading_of_le (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods 0)) k 9 l).trans (H.g.le R)).trans ((scaleOfGrowthBound H.g b).up (Nat.le_add_left 1 i))⟩
theorem val_sum_algebraic_mul {B : Subgroup T.G} (c : κ → AlgNumbers) {f : κ → T.F} {v : κ → ℂ} (h : ∀ i, Val B x (f i) (v i)) :
    Val B x (∑ i, algebraicConstants T (c i) * f i) ((fun i => (c i : ℂ)) ⬝ᵥ v) := val_sum12 _ fun i => val_mul53 (val_algebraic_constant _) (h i)
include H in
open Classical in
theorem spec (h0 : FrobeniusNorm m R) (gp : FrameworkConditions ξ ε) (hx : a.Support2 x) (pb : encodedChartWitness g π) (hValTransfer2 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c)
    {p : (m.κ → ℂ) → ℂ} (hp : ArithmeticCompatibleForms ℂ R p) (hEvalEq52 : ∀ x, T.ev x (m.J a.I) = p (hCrossIntegral m x)) (hStab2 : hasBoundedCoords ℂ R (hCrossIntegral m x))
    (r1 : firstRadius ℂ R (hCrossIntegral m ξ) (hCrossIntegral m ξ)) (hFlatRep : firstRadius ℂ R (hCrossIntegral m ξ) (hCrossIntegral m (g • ξ))) (hCardU : Fintype.card U ≤ R) (hCardV2 : Fintype.card V ≤ R)
    (hCardKappa : Fintype.card κ ≤ R) {j₀ : Matrix U V T.F} (valuation_condition_algebraic_iff : ∀ u v, Corresponds R m a (fun _ => True) (j₀ u v)) {k : κ → T.F}
    (rk : firstRadius ℂ R (hCrossIntegral m ξ) (ε ∘ k)) {C : Matrix U V ℂ → Prop} {Q : (PolynomialAction n → Matrix U V ℂ) × (κ → ℂ) → Prop} (hBSize : coeffBound2 R C) (hQInvariant2 : coeffBound2 R Q)
    (hC : ∀ v : Matrix U V ℂ, (∀ u i, Val ⊥ x (j₀ u i) (v u i)) → C v)
    (hQ : ∀ x (w : PolynomialAction n → Matrix U V ℂ) k', (∀ o u i, Val ⊥ x (applyOperator π a.d o (j₀ u i)) (w o u i)) → (∀ i, Val ⊥ x (k i) (k' i)) → Q (w, k')) :
    ∃ j : Matrix U V T.F, (∃ v : Matrix U V ℂ, (∀ u i, Val m.Γ x (j u i) (v u i)) ∧ C v) ∧
      Q (fun o => (j.map (applyOperator π a.d o)).map ε, ε ∘ k) ∧ firstRadius ℂ (F^[17] R) (hCrossIntegral m ξ) (j.map ε) := by
  have b := h0.1
  have u0 := fun i => (scaleOfGrowthBound H.g b).up (Nat.zero_le i)
  have := fun i => H.adjugateTracePairing.hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods i)
  have := level_power_operator_of_le H b h0.2.1
  have := level_power_operator_of_le H b h0.2.2.2.1
  have := level_power_operator_of_le H b h0.2.2.2.2.1
  have := level_power_operator_of_le H b (a.hn.trans_le h0.2.2.2.1)
  have := level_power_operator_of_le H b le_rfl
  have := level_power_operator_of_le H b hCardU
  have := level_power_operator_of_le H b hCardV2
  have := level_power_operator_of_le H b hCardKappa
  have hBoundFamily := fun i => quintic_arith_bound H b (Fintype.card (WittMultiIndex m.κ R (T.k * (T.n + 1) + 2))) i
  have hBaseBound := have := quintic_arith_bound H b (T.k * (T.n + 1) + 2) 0; modular_action_complexity_bound (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods (0 + 1))) (d := T.k * (T.n + 1) + 2) (a.I 0) hp
  obtain ⟨φ, v1, v2⟩ := exists_normalized_monomial_spanning a hx R hEvalEq52
  choose c hc using fun u i => v2 _ (valuation_condition_algebraic_iff u i)
  have hSupported : a.Support2 ξ := one_smul T.G ξ ▸ supported_on_smul a gp.1 hx 1
  have hStepR := valClosure H b 1 hBaseBound (coordinate_count_fun_le h0.2.1) (algebraic_over_coords_mono r1 (u0 _))
  have hStepAlt := valClosure H b 1 hBaseBound (coordinate_count_fun_le h0.2.1) (algebraic_over_coords_mono hFlatRep (u0 _))
  have hStepJ := bounded_coords_map_add_four H b 1 hBaseBound fun j => AlgebraicHeight.alg_bound_mono (hStab2 j) (u0 _)
  rw [← funext fun μ => val_unique (gp.2 _) (P.val_bot4 (v1 ξ hSupported μ))] at hStepR
  rw [← funext fun μ => val_unique (gp.2 _) ((hValTransfer2 _ _ _).2 (P.val_bot4 (v1 _ (supported_on_smul a gp.1 hx g) μ)))] at hStepAlt
  generalize modularAction R (T.k * (T.n + 1) + 2) (a.I 0) p = mv at *
  obtain ⟨S, hSSpec, hSAux, firstCost⟩ := H.existsDigitVector T m _ (frobenius_norm_mono h0 (u0 7)) ξ ε gp _ (Sum.elim (fun o : PolynomialAction n × _ => applyOperator π a.d o.1 (φ o.2)) k)
    (((le_affineLineGrading_of_le (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods (0 + 1))) _ 9).trans (growth_bound_le_scale_add_four H b 1 9)).trans (scaleOfGrowthBound H.g b).up) (algebraic_over_coords_pi.2 (by
      rintro (⟨(_ | _) | i, μ⟩ | i)
      exacts [algebraic_over_coords_mono (algebraic_over_coords_pi.1 hStepR μ) (scaleOfGrowthBound H.g b).up, algebraic_over_coords_mono (algebraic_over_coords_pi.1 hStepAlt μ) (scaleOfGrowthBound H.g b).up, algebraic_over_coords_mono (H.gatherAt T m _ (frobenius_norm_mono h0 (u0 _)) ξ ε gp n a i _ hSupported
        (algebraic_over_coords_pi.1 hStepR μ)) ((scaleOfGrowthBound H.g b).succ_of_scale_by_q 6).ge, algebraic_over_coords_mono (algebraic_over_coords_pi.1 rk i) (u0 _)]))
  have D := invariant_linear_specialization_test (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods (7 + 1))) (K.P.predicate_bound_mono hBSize (u0 _)) (K.P.predicate_bound_mono hQInvariant2 (u0 _)) (K.P.predicate_bound_mono hSSpec ((scaleOfGrowthBound H.g b).succ_of_scale_by_q 7).ge)
  obtain ⟨y, ⟨hyMem, y2⟩, ry⟩ := (H.wi _ _ _ ((hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods 8)).exists_model_with_given_periods 30) (levelPowerOperator.of_prod_fst D.c).le (levelPowerOperator.r D.c).le _ D.h () (mv (hCrossIntegral m x))
    (fun u i μ => (c u i μ : ℂ)) ⟨hC _ fun u i => hc u i ▸ val_sum_algebraic_mul _ fun μ => P.val_bot4 (v1 x hx μ), fun v hv => by
      obtain ⟨x', h⟩ := firstCost v hv
      refine hQ x' _ _ (fun o u i => ?_) fun i => h (.inr i)
      rw [hc, operator_map_algebraic_linear_comb a pb]
      exact val_sum_algebraic_mul _ fun μ => h (.inl (o, μ))⟩).1
  have ay : hasBoundedCoords ℂ ((scaleOfGrowthBound H.g b).affineLineGrading (8 + 4)) y := fun j => AlgebraicHeight.alg_bound_mono (H.hrZeroCond.1 _ _ _ ((hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods 8)).exists_model_with_given_periods 32)
    ((levelPowerOperator.of_prod_fst D.c).le.trans (AlgebraicHeight.monotone_A (by omega) _)) ((levelPowerOperator.r D.c).le.trans (AlgebraicHeight.monotone_A (by omega) _)) _ y
    (fun j => AlgebraicHeight.alg_bound_mono (hStepJ j) (((scaleOfGrowthBound H.g b).up (j := 8)).trans (AlgebraicHeight.le_ack_iterate2 32 _))) ry j) (growth_bound_le_scale_add_four H b 8 33)
  obtain ⟨c', rfl⟩ : ∃ c' : U → V → _ → AlgNumbers, y = fun u i μ => (c' u i μ : ℂ) := ⟨fun u i μ => ⟨y u i μ, mem_algebraicClosure_iff.2
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((ay (u, i, μ, ())).imp fun _ h => ⟨h.1, h.2.2.2⟩))⟩, rfl⟩
  have e : ∀ o, ((of fun u i => ∑ μ, algebraicConstants T (c' u i μ) * φ μ).map (applyOperator π a.d o)).map ε =
      of fun u i => (fun μ => (c' u i μ : ℂ)) ⬝ᵥ fun μ => ε (applyOperator π a.d o (φ μ)) := fun o => Matrix.ext fun u i =>
    (congrArg ε (operator_map_algebraic_linear_comb a pb o _ _)).trans (val_unique (gp.2 _) (val_sum_algebraic_mul _ fun _ => gp.2 _))
  refine ⟨_, ⟨_, fun u i => val_sum_algebraic_mul _ (v1 x hx), hyMem⟩, funext e ▸ y2 _ hSAux, ?_⟩
  have : smallCols ℂ (hcLe3 ((scaleOfGrowthBound H.g b).exists_model_with_given_periods (11 + 1))) (fun u i μ => (c' u i μ : ℂ)) 0 := ⟨ay⟩
  have := valClosure H b (11 + 1) (graph_bound_dot_product_matrix _ fun u i μ => (c' u i μ : ℂ)) (coordinate_count_fun_le h0.2.1) (algebraic_over_coords_mono hStepR ((scaleOfGrowthBound H.g b).up (i := 1 + 5)))
  exact (congrArg _ (e (.inl false))).mpr this

theorem dual_apply_sum_mul_eval {I : LayeredIndex U n N} {A : Type} [Field A] (i : T.F →+* A) {w : PolynomialAction n → Matrix U (Fin N) T.F} {k : PreservesUpper U n → T.F}
    {w' : PolynomialAction n → Matrix U (Fin N) ℂ} {k' : PreservesUpper U n → ℂ} (hw : ∀ o u i, Val ⊥ x (w o u i) (w' o u i)) (hk : ∀ i, Val ⊥ x (k i) (k' i))
    (d : ∀ b, ¬((w' (.inl b)).submatrix I.β id).det = 0)
    (h : (∀ b, ¬(((w (.inl b)).map i).submatrix I.β id).det = 0) → ∃ Γ e, EncodedDifferentialSystem I (fun o => (w o).map i) (i ∘ k) Γ e) :
    (∃ Γ e, EncodedDifferentialSystem I w' k' Γ e) ∧ ∃ (Γ : Fin n → SquareMatrix N (regularSubring T ⊥ x)) (e Z : SquareMatrix N (regularSubring T ⊥ x)),
      EncodedDifferentialSystem I w k (fun i => (Γ i).map (↑)) (e.map (↑)) ∧ Z.map (↑) * (w (.inl false)).submatrix I.β id = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w₀ : PolynomialAction n → Matrix U (Fin N) (regularSubring T ⊥ x), w = fun o => (w₀ o).map (regularSubring T ⊥ x).subtype :=
    ⟨fun o u i => ⟨_, _, hw o u i⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k₀ : PreservesUpper U n → regularSubring T ⊥ x, k = (regularSubring T ⊥ x).subtype ∘ k₀ := ⟨fun i => ⟨_, _, hk i⟩, rfl⟩
  obtain rfl : w' = fun o => (w o).map (residueMap11 T ⊥ x) := funext fun o => Matrix.ext fun u i => val_unique (hw o u i) (val_residueMap _)
  obtain rfl : k' = residueMap11 T ⊥ x ∘ k := funext fun i => val_unique (hk i) (val_residueMap _)
  have u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det := fun b =>
    have z := ((residueMap11 T ⊥ x).map_det ((w (.inl b)).submatrix I.β id)).trans_ne (d b)
    .of_mul_eq_one ⟨_, _, val_inv24 (val_residueMap _) z⟩ (Subtype.ext (mul_inv_cancel₀ fun e => z (by
      rw [show ((w (.inl b)).submatrix I.β id).det = 0 from Subtype.ext e, map_zero])))
  obtain ⟨Γ, e, E⟩ := dropUnit (i.comp (regularSubring T ⊥ x).subtype) (i.injective.comp Subtype.val_injective) u (h fun b =>
    ((i.comp (regularSubring T ⊥ x).subtype).map_det ((w (.inl b)).submatrix I.β id)).symm.trans_ne ((u b).map _).ne_zero)
  exact ⟨⟨_, _, E.map _⟩, Γ, e, _, E.map (regularSubring T ⊥ x).subtype, (Matrix.map_mul (f := (regularSubring T ⊥ x).subtype)).symm.trans
    ((congrArg (·.map (regularSubring T ⊥ x).subtype) (nonsing_inv_mul _ (u false))).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
theorem val_chart_coordinate_ratio (h : a.Support2 x) (b : Fin n) : Val m.Γ x (a.t b) (hCrossIntegral m x (a.I (b.cast a.hn).succ) / hCrossIntegral m x (a.I 0)) :=
  have z := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨1, _, P.z_mem_invariants _, _, P.z_mem_invariants _, m.hOneLeZ2 _, m.hOneLeZ2 _, z, by rw [(a.ht b).1, div_mul_cancel₀ _ (iota_ne_zero_of_ev_ne_zero z)], div_mul_cancel₀ _ z⟩
theorem exists_framework_of_general_position (h : GeneralPosition2 ξ) : ∃ ε, FrameworkConditions ξ ε := by
  have l : ∀ f, f ∈ regularSubring T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.mem_const_range_iff _).1 ⟨f, rfl⟩
    obtain rfl | z := eq_or_ne q 0
    · rw [map_zero, div_zero, map_eq_zero] at e
      exact e ▸ zero_mem _
    have y := (map_ne_zero_iff _ h).2 z
    exact ⟨_, j, p, mem_invariants_bot _, q, mem_invariants_bot _, dp, dq, y, by rw [e, div_mul_cancel₀ _ (iota_ne_zero_of_ev_ne_zero y)], div_mul_cancel₀ _ y⟩
  exact ⟨(residueMap11 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ l), h, fun f => val_residueMap ⟨f, l f⟩⟩
theorem bounded_monomial_of_degree_le_one {A : Type} [CommRing A] (b : 1 ≤ R) (ν : κ →₀ ℕ) (z : ℤ) (l : ν.sum (fun _ => id) ≤ 1) (h : |z| ≤ 1) :
    productCoeff R (MvPolynomial.monomial ν (z : A)) := by
  classical
  have c : ∀ z : ℤ, |z| ≤ 1 → flagWeightsSatisfy R (z : A) := fun z h => ⟨_, Polynomial.X_sub_C_ne_zero z,
    (Polynomial.natDegree_X_sub_C_le _).trans b, fun i => le_trans (by
      rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, h, -eq_intCast]) (Nat.one_le_cast.2 b), by simp⟩
  refine ⟨((MvPolynomial.totalDegree_monomial_le _ _).trans l).trans b, fun ν' => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [c z h, Int.cast_zero (R := A) ▸ c 0 (by simp)]
theorem coordinate_monic_relation_bound (b : 1 ≤ R) (i : m.κ) : IsBoundedIntegral m R (m.z i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (m.z i), (Polynomial.natDegree_X_sub_C_le _).trans b, fun k => ?_, by simp⟩
  rcases k with _ | _ | k
  · refine ⟨_, bounded_monomial_of_degree_le_one b (.single i 1) (-1) (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, map_intCast]
    simp
  · refine ⟨_, bounded_monomial_of_degree_le_one b 0 1 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp
  · refine ⟨_, bounded_monomial_of_degree_le_one b 0 0 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp [Polynomial.coeff_X]
theorem exists_encoding_of_length_le_three2 : ∀ w : List (Fin n), w.length ≤ 3 → ∀ b, ∃ u : LatticeExpression n, dyadicScale u = w ∧ u.2 = b
  | [], _, b => ⟨(![none, none, none], b), by simp [dyadicScale], rfl⟩
  | [i], _, b => ⟨(![some i, none, none], b), by simp [dyadicScale], rfl⟩
  | [i, j], _, b => ⟨(![some i, some j, none], b), by simp [dyadicScale], rfl⟩
  | [i, j, k], _, b => ⟨(![some i, some j, some k], b), by simp [dyadicScale], rfl⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp only [List.length_cons] at h; omega
theorem decode_all_none_eq_nil (b : Fin n) : dyadicScale (fun _ => none, b) = [] := by simp [dyadicScale]
theorem towerCombinationSystem {A : Type} [CommRing A] (Q : isChartPlace A N n) {j : Matrix (LatticeExpression n) (Fin N) A} (z : ∀ b, Q.l b = j (fun _ => none, b))
    (h : ∀ i u u', dyadicScale u' = i :: dyadicScale u ∧ u'.2 = u.2 → (j * Q.Γ i + j.map (Q.d i)) u = j u') (u : LatticeExpression n) : Q.jets (dyadicScale u) u.2 = j u := by
  induction e : dyadicScale u generalizing u with
  | nil =>
    refine (z _).trans (congrArg j (Prod.ext (funext fun i => ?_) rfl))
    cases q : u.1 i with
    | none => rfl
    | some k => exact absurd (e ▸ show k ∈ dyadicScale u from List.mem_filterMap.2 ⟨some k, List.mem_ofFn.2 ⟨i, q⟩, rfl⟩) List.not_mem_nil
  | cons i w ih =>
    have l : (dyadicScale u).length ≤ 3 := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    obtain ⟨u', rfl, p⟩ := exists_encoding_of_length_le_three2 w (by rw [e, List.length_cons] at l; omega) u.2
    rw [← h i u' u ⟨e, p.symm⟩, ← p]
    exact (congrArg (fun r => Q.d i ∘ r + r ᵥ* Q.Γ i) (ih u' rfl)).trans (add_comm _ _)
theorem map_eq_self_of_fixed_left_product {A : Type} [CommRing A] (σ : A →+* A) {Z B Γ : SquareMatrix N A} (z : Z * B = 1) (b : B.map σ = B) (h : (B * Γ).map σ = B * Γ) :
    Γ.map σ = Γ := by
  rw [Matrix.map_mul, b] at h
  exact (IsUnit.of_mul_eq_one_right _ z).mul_left_cancel h
end
end PureShimuraBounds2.C.J
