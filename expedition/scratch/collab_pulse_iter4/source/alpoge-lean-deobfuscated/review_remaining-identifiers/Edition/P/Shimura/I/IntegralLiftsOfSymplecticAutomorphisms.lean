/- Reading edition
Develops integrality of rational matrices and compatibility between integral symplectic
elements and integral automorphisms of the Lie lattice. It then lifts domain automorphisms
to level-fixing elements and proves the congruence-subgroup statement.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.Shimura.P.ParabolicLieBlockAutomorphisms
import P.Shimura.P.PolynomialGrowthAndArithmeticSubgroups
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly.RelationInput
open Matrix Complex PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.ResidueSubspaceFamily
open PureShimura2.L (hgZero2 cast_integral_matrix_mul cast_integral_matrix_inv_products)
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic intToRat toR)
open Siegel2.CongruenceAndGaloisLifting (rat_matrix_mul rat_matrix_one)
open MixedShimura2 (toSubmodule2 scaledBoxBudget jacobiBlockMatrix matrixBlock e3 IsPowerProductForm ReducedFourVertexData IsParabolicInfinitesimal LieBlockAlgebraStatement JacobiGroupLiftStatement ComplexStructureEquivariance low FixesLowVectors lowerRightBlock2 castBlock siegelBlockMatrices toC)
variable {n g r : ℕ}

def HasIntegralEntries {ι κ : Type} (A : Matrix ι κ ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
section
variable {ι κ κ' : Type} {A : Matrix ι κ ℚ} {B : Matrix κ κ' ℚ} {c : ℚ}
theorem HasIntegralEntries.mul [Fintype κ] (a : HasIntegralEntries A) (b : HasIntegralEntries B) : HasIntegralEntries (A * B) := fun i j => Subring.sum_mem _ fun k _ => mul_mem (a i k) (b k j)
theorem HasIntegralEntries.smul (a : HasIntegralEntries A) (h : c ∈ (Int.castRingHom ℚ).range) : HasIntegralEntries (c • A) := fun i j => mul_mem h (a i j)
theorem HasIntegralEntries.neg2 (a : HasIntegralEntries A) : HasIntegralEntries (-A) := fun i j => neg_mem (a i j)
theorem HasIntegralEntries.translateWitt (a : HasIntegralEntries A) : HasIntegralEntries Aᵀ := fun i j => a j i
theorem zero_integral : HasIntegralEntries (0 : Matrix ι κ ℚ) := fun _ _ => zero_mem _
theorem one_integral [DecidableEq ι] : HasIntegralEntries (1 : Matrix ι ι ℚ) := fun i j => by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem integral_iff_exists_int_matrix {A : MatrixFamily g ℚ} : HasIntegralEntries A ↔ ∃ B, A = intToRat B := ⟨fun h => by
  choose B e using fun i j => RingHom.mem_range.1 (h i j)
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩, fun ⟨B, e⟩ i j => ⟨B i j, by rw [e]; rfl⟩⟩
theorem symplectic_form_map_cast (K : Type) [Field K] : (J (Fin g) ℤ).map (Int.castRingHom K) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem J_mem2 : HasIntegralEntries (J (Fin g) ℚ) := integral_iff_exists_int_matrix.2 ⟨_, (symplectic_form_map_cast ℚ).symm⟩
theorem integral_block_assembly {a v v' S c d} (ha : HasIntegralEntries a) (hWitness : HasIntegralEntries v) (hv' : HasIntegralEntries v') (hS : HasIntegralEntries S) (hc : HasIntegralEntries c) (hd : HasIntegralEntries d) :
    HasIntegralEntries (matrixBlock a v v' S c d : MatrixFamily (g + r) ℚ) := fun i j => by
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  obtain ⟨j, rfl⟩ := (e3 g r).surjective j
  simp only [matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j
  exacts [ha _ _, zero_mem _, hWitness _ _, hv' _ _, hc _ _, hS _ _, zero_mem _, zero_mem _, hd _ _]
theorem derivRatio {c : ℚ} {v : IsPowerProductForm g r ℚ} (h : c ∈ (Int.castRingHom ℚ).range) (hWitness : HasIntegralEntries v) : HasIntegralEntries (toSubmodule2 c 0 v 0) :=
  integral_block_assembly zero_integral hWitness (hWitness.translateWitt.mul J_mem2).neg2 zero_integral (one_integral.smul (neg_mem h)) (one_integral.smul h)
section
variable (K : Type) [Field K] [CharZero K]
theorem fixes_low_iff_cast {β : SubFamily (g + r)} : FixesLowVectors β ↔ ∀ j, β.1.map (Int.cast : ℤ → K) *ᵥ low K g j = low K g j :=
  forall_congr' fun j => by
    simp only [low, mulVec_single_one, funext_iff, col_apply, map_apply, Pi.single_apply]
    refine forall_congr' fun i => ?_
    split_ifs <;> norm_cast
theorem int_symplectic_iff_cast {B : MatrixFamily g ℤ} : B ∈ symplecticGroup (Fin g) ℤ ↔ B.map (Int.cast : ℤ → K) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', ← symplectic_form_map_cast K, ← (Matrix.map_injective (f := Int.castRingHom K) Int.cast_injective).eq_iff]
  simp only [Matrix.map_mul]
  rfl
end

theorem conj (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (M : LieBlockAlgebraStatement) (M2 : JacobiGroupLiftStatement) (hwLe : ComplexStructureEquivariance) {φ : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} (h : harm φ)
    (i0 : ∀ A, IsParabolicInfinitesimal A → φ A = 0 → A = 0) (isAutomorphism_of_congruence : ∀ A, IsParabolicInfinitesimal A → HasIntegralEntries A → HasIntegralEntries (φ A)) (periodVector3 : ∃ B, HasIntegralEntries B ∧ φ (lowerRightBlock2 g r) = lowerRightBlock2 g r + (2 : ℚ) • B)
    (complexDimension2 : ∀ T ∈ siegelBlockMatrices g r, ∀ A, IsParabolicInfinitesimal A → MixedShimura2.inducedMap T = toC A → ∃ T' ∈ siegelBlockMatrices g r, MixedShimura2.inducedMap T' = toC (φ A)) :
    ∃ β : SubFamily (g + r), FixesLowVectors β ∧ ∀ A, IsParabolicInfinitesimal A → φ A * intToRat β.1 = intToRat β.1 * A := by
  rcases r with _ | r
  · have hZeroExtension : ∀ A : MatrixFamily (g + 0) ℚ, IsInfinitesimallySymplectic A → IsParabolicInfinitesimal A := fun A a => ⟨a, 0, fun j => j.elim0⟩
    have pu : ∀ A : MatrixFamily (g + 0) ℂ, castBlock A = A := fun A => by ext (i | i) (j | j) <;> rfl
    have gc : ∀ T ∈ siegelBlockMatrices g 0, MixedShimura2.inducedMap T = MixedShimura2.local_rules (Siegel2.hcLe2 T) := fun T t => (pu _).symm.trans
      ((congrArg castBlock (hwLe g 0 T t).2.2.1).trans ((M g 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
    have hToRealToComplex : ∀ A : MatrixFamily (g + 0) ℚ, MixedShimura2.local_rules (toR A) = toC A := fun A => by ext; simp [MixedShimura2.local_rules, toR, toC]
    obtain ⟨β, e⟩ := ResidueSubspaceFamily.tripleUltrafilter l1 routing_lower_bound φ (fun A a => (h.par A (hZeroExtension A a)).1) (fun A B a b => h.monoElt A B (hZeroExtension A a) (hZeroExtension B b))
      (fun B b => (h.hSurj13 B (hZeroExtension B b)).imp fun A a => ⟨a.1.1, a.2⟩) (fun A a => i0 A (hZeroExtension A a)) (fun Y ⟨y, τ, t, e⟩ => by
        obtain ⟨T, t', e'⟩ := complexDimension2 τ ⟨t.1, t⟩ Y (hZeroExtension Y y) (by rw [gc τ ⟨t.1, t⟩, e, hToRealToComplex])
        rw [gc T t', ← hToRealToComplex] at e'
        exact ⟨(h.par Y (hZeroExtension Y y)).1, T, t'.2, Matrix.map_injective ofReal_injective e'⟩)
      fun A a => integral_iff_exists_int_matrix.1 (isAutomorphism_of_congruence _ (hZeroExtension _ (isInfinitesimallySymplectic_map (Int.castRingHom ℚ) a)) (integral_iff_exists_int_matrix.2 ⟨A, rfl⟩))
    exact ⟨β, fun j => j.elim0, fun A a => e A a.1⟩
  obtain ⟨γ, s, b, S, q, e, hWitness, H⟩ := hundred_le_lam M 0 h M2
  obtain ⟨B, hBSpec, eB⟩ := periodVector3
  have hGammaEntries : HasIntegralEntries γ := fun i k => by
    have := congrFun₂ (hWitness (single k 0 1)) i 0
    rw [mul_single_apply_same, mul_one] at this
    exact this ▸ isAutomorphism_of_congruence _ (P M 0 _ zero_mem_symplectic_lie3 isSymm_zero) (derivRatio (zero_mem _) fun i j => by
      rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) _ _
  obtain rfl : b = (2 : ℚ) • vectorBlockProjection B := by simpa [lowerRightBlock2, vector_block_of_blockMatrix] using congrArg vectorBlockProjection (e.symm.trans eB)
  obtain rfl : S = (2 : ℚ) • pS B := by simpa [lowerRightBlock2, symm_block_of_blockMatrix] using congrArg pS (e.symm.trans eB)
  have hBEntries : HasIntegralEntries (vectorBlockProjection B) := fun _ _ => hBSpec _ _
  have hDoubleBEntries := hBEntries.smul (c := 2) ⟨2, rfl⟩
  obtain ⟨β, eβ⟩ := integral_iff_exists_int_matrix.1 (show HasIntegralEntries (jacobiBlockMatrix γ ((2 : ℚ) • vectorBlockProjection B) ((2 : ℚ)⁻¹ • (2 : ℚ) • pS B)) from
    integral_block_assembly hGammaEntries hDoubleBEntries ((hDoubleBEntries.translateWitt.mul J_mem2).mul hGammaEntries).neg2 (by
      rw [Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
      exact fun i j => sub_mem (hBSpec _ _) ((hDoubleBEntries.translateWitt.mul J_mem2).mul hBEntries i j)) one_integral one_integral)
  obtain ⟨p1, p2⟩ := (((M2 g (r + 1)).1 ℚ).1 _).2 ⟨γ, s, _, _, q.smul _, eβ.symm⟩
  exact ⟨⟨β, (int_symplectic_iff_cast ℚ).2 p1⟩, (fixes_low_iff_cast ℚ).2 p2, eβ ▸ H⟩

variable {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {β β' : SubFamily (g + r)} {a a' : SquareMatrix n ℤ}
section
variable (K : Type) [Field K] [CharZero K]
theorem extended_representation_rat_cast2 (x : Vec2 n ℚ) : growthRate ρ K (splitting_map K x) = (ρ x).map Rat.cast := by
  have : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  rw [this]
  ext i j
  simp [growthRate, Fintype.linearCombination_apply, Matrix.sum_apply, splitting_map]
theorem rat_cast_int_matrix_mul_vec (a : SquareMatrix n ℤ) (x : Vec2 n ℚ) : splitting_map K (a.map Int.cast *ᵥ x) = a.map Int.cast *ᵥ splitting_map K x :=
  funext fun i => by simp [splitting_map, mulVec, dotProduct]
theorem cast_adjoint_mulVec (x y : Vec2 n ℚ) : splitting_map K (ad D.L ℚ x *ᵥ y) = ad D.L K (splitting_map K x) *ᵥ splitting_map K y :=
  funext fun i => ((Rat.castHom K).map_mulVec _ y i).trans (by rw [S.ad_map_ringHom]; rfl)
theorem rat_vector_cast_injective : Function.Injective (splitting_map K : Vec2 n ℚ → _) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
omit [CharZero K] in
theorem right_independent_of_basis_change {f : Vec2 n K →ₗ[K] MatrixFamily g K} {a : SquareMatrix n K} {p : MatrixFamily g K} (h : ∀ i, f (a *ᵥ Pi.single i 1) * p = p * f (Pi.single i 1))
    (x : Vec2 n K) : f (a *ᵥ x) * p = p * f x := by
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
end
theorem integral_embedding_mulVec (a : SquareMatrix n ℤ) (b : Vec2 n ℤ) : matrixCentralizer (a *ᵥ b) = a.map Int.cast *ᵥ matrixCentralizer b := funext fun i => by simp [matrixCentralizer, mulVec, dotProduct]
variable (ρ) in
def UniformPowerComparison (β : SubFamily (g + r)) (a : SquareMatrix n ℤ) : Prop := ∀ x, ρ (a.map Int.cast *ᵥ x) * intToRat β.1 = intToRat β.1 * ρ x
theorem UniformPowerComparison.mul (h : UniformPowerComparison ρ β a) (h' : UniformPowerComparison ρ β' a') : UniformPowerComparison ρ (β * β') (a * a') := fun x => by
  rw [show (a * a').map (Int.cast : ℤ → ℚ) = a.map Int.cast * a'.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℚ),
    ← mulVec_mulVec, show intToRat (β * β').1 = intToRat β.1 * intToRat β'.1 from rat_matrix_mul _ _, ← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem cast_mul_inv_and_inv_mul (β : SubFamily g) : intToRat β.1 * intToRat (β⁻¹).1 = 1 ∧ intToRat (β⁻¹).1 * intToRat β.1 = 1 :=
  ⟨(rat_matrix_mul _ _).symm.trans ((congrArg (intToRat ·.1) (mul_inv_cancel β)).trans rat_matrix_one),
    (rat_matrix_mul _ _).symm.trans ((congrArg (intToRat ·.1) (inv_mul_cancel β)).trans rat_matrix_one)⟩
theorem UniformPowerComparison.inv2 {γ : IntGL n} (h : UniformPowerComparison ρ β γ.1) : UniformPowerComparison ρ β⁻¹ (γ⁻¹).1 := fun x => by
  have := h (hgZero2 ℚ γ⁻¹ *ᵥ x)
  rw [mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec] at this
  rw [← one_mul (ρ _ * _), ← (cast_mul_inv_and_inv_mul β).2, mul_assoc, ← mul_assoc (intToRat β.1), ← this, mul_assoc, (cast_mul_inv_and_inv_mul β).1, mul_one]
theorem compat_one_iff : UniformPowerComparison ρ 1 a ↔ ∀ x, ρ (a.map Int.cast *ᵥ x) = ρ x := forall_congr' fun x => by
  rw [show intToRat (1 : SubFamily (g + r)).1 = 1 from rat_matrix_one, mul_one, one_mul]
theorem UniformPowerComparison.ad (K : Type) [Field K] [CharZero K] (p : FixesLowVectors β) (h : UniformPowerComparison ρ β a) : IsSymplecticIntertwiner ρ K (β.1.map Int.cast) (a.map Int.cast) :=
  ⟨(int_symplectic_iff_cast K).1 β.2, (fixes_low_iff_cast K).1 p, right_independent_of_basis_change K fun i => by
    have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
    simp only [Matrix.map_mul] at this
    rw [show (Pi.single i 1 : Vec2 n K) = splitting_map K (Pi.single i 1) from funext fun j => by by_cases e : j = i <;> simp [splitting_map, e],
      ← rat_cast_int_matrix_mul_vec, extended_representation_rat_cast2, extended_representation_rat_cast2, show β.1.map (Int.cast : ℤ → K) = (intToRat β.1).map (Rat.castHom K) by ext; simp [intToRat]]
    exact this⟩
theorem exists_compatible_rational_matrix (Q : RepresentationData 𝔲 D ρ) (p : FixesLowVectors β) (p' : FixesLowVectors β⁻¹) : ∃ a, UniformPowerComparison ρ β a := by
  have s : (intToRat (β⁻¹).1)ᵀ * J _ ℚ * intToRat (β⁻¹).1 = J _ ℚ := SymplecticGroup.mem_iff'.1 ((int_symplectic_iff_cast ℚ).1 (β⁻¹).2)
  have s1 : J _ ℚ * intToRat β.1 = (intToRat (β⁻¹).1)ᵀ * J _ ℚ := by rw [← s, mul_assoc, (cast_mul_inv_and_inv_mul β).2, mul_one, s]
  have s2 : (intToRat β.1)ᵀ * J _ ℚ = J _ ℚ * intToRat (β⁻¹).1 := by
    have := congrArg transpose s1
    rwa [transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg, neg_mul, neg_inj] at this
  have : ∀ i, ∃ b, ρ (matrixCentralizer b) = intToRat β.1 * ρ (Pi.single i 1) * intToRat (β⁻¹).1 := fun i => by
    obtain ⟨B, eB⟩ := (Q.int (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [matrixCentralizer, e]⟩
    obtain ⟨u, c, v⟩ := (Q.mem_range_ev_iff_is_symm _).2 ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, e⟩ := (Q.mem_range_ev_iff_is_symm (intToRat β.1 * ρ (Pi.single i 1) * intToRat (β⁻¹).1)).1 ⟨by
      rw [IsInfinitesimallySymplectic, transpose_mul, transpose_mul, mul_assoc, mul_assoc, s2, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), s1,
        ← mul_assoc _ (J _ ℚ), mul_assoc _ (J _ ℚ) (ρ _), mul_assoc _ (J _ ℚ * _), ← mul_add, ← add_mul, u, zero_mul, mul_zero], c, fun j => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show intToRat (β⁻¹).1 *ᵥ _ = _ from (fixes_low_iff_cast ℚ).1 p' j, v, mulVec_smul,
        show intToRat β.1 *ᵥ _ = _ from (fixes_low_iff_cast ℚ).1 p j]⟩
    obtain ⟨b, rfl⟩ := (Q.int x).2 ⟨β.1 * B * (β⁻¹).1, by rw [e, eB, rat_matrix_mul, rat_matrix_mul]⟩
    exact ⟨b, e⟩
  choose b hb using this
  refine ⟨(of b)ᵀ, right_independent_of_basis_change ℚ fun i => ?_⟩
  rw [mulVec_single_one]
  change ρ (matrixCentralizer (b i)) * _ = _
  rw [hb, mul_assoc, (cast_mul_inv_and_inv_mul β).2, mul_one]
theorem exists_integral_compatible (M2 : JacobiGroupLiftStatement) (Q : RepresentationData 𝔲 D ρ) (β : SubFamily (g + r)) (p : FixesLowVectors β) : ∃ γ : IntGL n, UniformPowerComparison ρ β γ.1 := by
  obtain ⟨G, hG⟩ := (M2 g r).2.1
  have p' := (hG _).1 (G.inv_mem ((hG β).2 p))
  obtain ⟨a, h⟩ := exists_compatible_rational_matrix Q p p'
  obtain ⟨a', h'⟩ := exists_compatible_rational_matrix Q p' (by rwa [inv_inv])
  have e : a * a' = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) (ext_of_mulVec fun x => by
    have := h.mul h'
    rw [mul_inv_cancel, compat_one_iff] at this
    simpa using Q.inj (this x))
  exact ⟨⟨a, a', e, mul_eq_one_comm.1 e⟩, h⟩
theorem exists_lift_of_domain_automorphism (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (M : LieBlockAlgebraStatement) (M2 : JacobiGroupLiftStatement) (hwLe : ComplexStructureEquivariance) (Q : RepresentationData 𝔲 D ρ) {μ₀} (pt : ∀ μ, μ ∈ hermitianDomain2 D μ₀ ↔ ∃ T, IsSiegelLift ρ T μ)
    {δ : IntGL n} (h : IsAut2 D μ₀ (hgZero2 ℝ δ)) {z} (hz : hgZero2 ℚ δ *ᵥ D.w = D.w + (2 : ℚ) • matrixCentralizer z) : ∃ β, FixesLowVectors β ∧ UniformPowerComparison ρ β δ.1 := by
  obtain ⟨l, hl⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.inj)
  obtain ⟨φ, e⟩ : ∃ φ : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ, ∀ x, φ (ρ x) = ρ (hgZero2 ℚ δ *ᵥ x) :=
    ⟨ρ ∘ₗ (hgZero2 ℚ δ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => ρ (hgZero2 ℚ δ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  have pr : ∀ x, IsParabolicInfinitesimal (ρ x) := fun x => (Q.mem_range_ev_iff_is_symm _).2 ⟨x, rfl⟩
  have hTwoINeZero : (2 * I : ℂ) ≠ 0 := by simp
  refine (conj l1 routing_lower_bound M M2 hwLe (φ := φ) ⟨fun A s => ?_, fun A B s s' => ?_, fun A s => ?_, fun S q => ?fx⟩ (fun A s z => ?_) (fun A s z => ?_)
    ⟨-ρ (matrixCentralizer z), (integral_iff_exists_int_matrix.2 ((Q.int _).1 ⟨z, rfl⟩)).neg2, by
      rw [← neg_neg (lowerRightBlock2 g r), ← Q.w, map_neg, e, hz, map_add, map_smul, neg_add, smul_neg]⟩
    fun T t A s c => ?_).imp fun β q => ⟨q.1, fun x => (congrArg (· * _) (e x).symm).trans (q.2 _ (pr x))⟩
  case fx =>
    obtain ⟨x, ex⟩ := (Q.mem_range_ev_iff_is_symm _).1 (P M 0 0 zero_mem_symplectic_lie3 q)
    have : ad D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := Q.inj (by
      rw [Q.monoElt, Q.w, map_smul, ex, neg_mul, mul_neg, neg_sub_neg, lowerRightBlock2, b2 M zero_mem_symplectic_lie3, smul M]; simp [pairing_zero_right2])
    rw [← ex, e, rat_vector_cast_injective ℝ ((rat_cast_int_matrix_mul_vec ℝ _ x).trans (h.2.2.1 _ (show ad D.L ℝ _ *ᵥ _ = _ by
      rw [← cast_adjoint_mulVec, this]; ext; simp [splitting_map])))]
  all_goals obtain ⟨x, rfl⟩ := (Q.mem_range_ev_iff_is_symm _).1 s
  · exact e x ▸ pr _
  · obtain ⟨y, rfl⟩ := (Q.mem_range_ev_iff_is_symm _).1 s'
    rw [← Q.monoElt, e, e, e, ← Q.monoElt]
    refine congrArg ρ (rat_vector_cast_injective ℝ ?_)
    rw [rat_cast_int_matrix_mul_vec, cast_adjoint_mulVec, cast_adjoint_mulVec, rat_cast_int_matrix_mul_vec, rat_cast_int_matrix_mul_vec, mulVec_mulVec, h.2.1, mulVec_mulVec]
  · exact ⟨_, pr (hgZero2 ℚ δ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (cast_integral_matrix_inv_products δ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (cast_integral_matrix_inv_products δ).2, ← mulVec_mulVec, Q.inj ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero, map_zero]
  · obtain ⟨b, rfl⟩ := (Q.int x).2 (integral_iff_exists_int_matrix.1 z)
    exact e _ ▸ integral_iff_exists_int_matrix.2 ((Q.int _).1 ⟨_, (integral_embedding_mulVec _ b).symm⟩)
  · obtain ⟨T', t', c'⟩ := (pt _).1 (h.2.2.2.le ⟨(2 * I : ℂ)⁻¹ • splitting_map ℂ x, (pt _).2 ⟨T, t, by
      rw [map_smul, smul_inv_smul₀ hTwoINeZero, extended_representation_rat_cast2]; exact c⟩, rfl⟩)
    refine ⟨T', t', ?_⟩
    beta_reduce at c'
    rw [c', e, mulVec_smul, map_smul, smul_inv_smul₀ hTwoINeZero, show (hgZero2 ℝ δ).map ofReal = δ.1.map Int.cast by ext; simp, ← rat_cast_int_matrix_mul_vec, extended_representation_rat_cast2]
    rfl

theorem congruence_lift_of_inputs (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (M : LieBlockAlgebraStatement) (M2 : JacobiGroupLiftStatement) (hwLe : ComplexStructureEquivariance) (periodPoints2 : DomainPointsHaveHermitianLifts) (transfer_of_domain_lifts : AutomorphismOrbitCompatibility) : sourceThreeBounds := by
  rintro n g r 𝔲 D ρ T₀ μ₀ Q h₀ Λ hΛ ⟨G, hG⟩
  choose! A hA using exists_integral_compatible M2 Q
  obtain ⟨w, hWSpec⟩ := (Q.int D.w).2 (integral_iff_exists_int_matrix.1 (Q.w ▸ (derivRatio (one_mem _) zero_integral).neg2))
  let t := fun k : Fin n → ZMod 2 => Classical.epsilon fun γ : IntGL n => γ ∈ S.integralHull D μ₀ ∧ (fun i => ((γ.1 *ᵥ w) i : ZMod 2)) = k
  refine ⟨⟨⟨⟨{γ | ∃ β ∈ Λ, UniformPowerComparison ρ β γ.1}, fun ⟨β, b, h⟩ ⟨β', b', h'⟩ => ⟨_, Λ.mul_mem b b', h.mul h'⟩⟩,
    1, Λ.one_mem, compat_one_iff.2 fun x => by simp⟩, fun ⟨β, b, h⟩ => ⟨_, Λ.inv_mem b, h.inv2⟩⟩,
    ⟨fun γ ⟨β, b, h⟩ => (transfer_of_domain_lifts n g r 𝔲 D ρ T₀ μ₀ Q h₀).1 _ _ (h.ad ℝ (hΛ β b)), Set.image2 (fun k β => t k * A β) Set.univ G,
      Set.finite_univ.image2 _ G.finite_toSet, fun γ h => ?_⟩,
    fun γ ⟨β, b, h⟩ => ⟨β, b, h.ad ℚ (hΛ β b)⟩, fun β b => ⟨A β, ⟨β, b, hA β (hΛ β b)⟩, (hA β (hΛ β b)).ad ℚ (hΛ β b)⟩⟩
  obtain ⟨k, h1, h2⟩ : ∃ k, t k ∈ S.integralHull D μ₀ ∧ (fun i => (((t k).1 *ᵥ w) i : ZMod 2)) = fun i => ((γ.1 *ᵥ w) i : ZMod 2) :=
    ⟨_, Classical.epsilon_spec (p := fun γ' : IntGL n => γ' ∈ S.integralHull D μ₀ ∧ (fun i => ((γ'.1 *ᵥ w) i : ZMod 2)) = _) ⟨γ, h, rfl⟩⟩
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun h2 i)
  have e : hgZero2 ℚ γ *ᵥ matrixCentralizer w = hgZero2 ℚ (t k) *ᵥ matrixCentralizer w + (2 : ℚ) • matrixCentralizer z := by
    rw [← integral_embedding_mulVec, ← integral_embedding_mulVec]
    funext i
    simp only [matrixCentralizer, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast eq_add_of_sub_eq' (hz i)
  obtain ⟨β, p, q⟩ := exists_lift_of_domain_automorphism l1 routing_lower_bound M M2 hwLe Q (periodPoints2 n g r 𝔲 D ρ T₀ μ₀ Q h₀).2 ((S.integralHull D μ₀).mul_mem ((S.integralHull D μ₀).inv_mem h1) h)
    (z := ((t k)⁻¹).1 *ᵥ z) (by
      rw [hWSpec, cast_integral_matrix_mul, ← mulVec_mulVec, e, mulVec_add, mulVec_mulVec, (cast_integral_matrix_inv_products _).2, one_mulVec, mulVec_smul, integral_embedding_mulVec])
  obtain ⟨β', b, p', m⟩ := hG β p
  refine ⟨_, ⟨k, trivial, β', b, rfl⟩, _, m, ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc]
  exact (hA β' p').inv2.mul q
theorem admissible_of_index (a : OptimalSubvarietyInputs) : DomainPointsHaveHermitianLifts → AutomorphismOrbitCompatibility → sourceThreeBounds := congruence_lift_of_inputs a.G.f.hCoefficientNorm a.G.f.hLTwo a.l.hML2 a.l.hOptimalInput a.l.hMFourth
end MixedShimura3.FinalAssembly.RelationInput
