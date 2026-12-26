/- Reading edition
Defines matrices and vectors supported on weights in a set, proves closure under products,
sums, inverses and ring maps, then builds a grading element whose exponential of lowering
operators gives lattice automorphisms.
-/

import P.PureShimura.F.FrobeniusLocalCrystalStepData
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
variable {n l p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : SquareMatrix n A} {x y Z Z' : Vec2 n A} {S T U : Set (Fin l → ℤ)}

variable (H) in
def SubFamily (S : Set (Fin l → ℤ)) (g : SquareMatrix n A) : Prop := ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ S
variable (H) in
def IsIrreducibleClosed (S : Set (Fin l → ℤ)) (x : Vec2 n A) : Prop := ∀ i, x i ≠ 0 → H.wt i ∈ S
theorem SubFamily.mul (a : SubFamily H S g) (b : SubFamily H T g') (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : SubFamily H U (g * g') := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * g' c j ≠ 0 from e)
  exact sub_add_sub_cancel (H.wt i) (H.wt c) (H.wt j) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ _ (right_ne_zero_of_mul e))
theorem SubFamily.modularAction (a : SubFamily H S g) (b : IsIrreducibleClosed H T x) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : IsIrreducibleClosed H U (g *ᵥ x) := fun i e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * x c ≠ 0 from e)
  exact sub_add_cancel (H.wt i) (H.wt c) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ (right_ne_zero_of_mul e))
theorem SubFamily.add (a : SubFamily H S g) (b : SubFamily H S g') : SubFamily H S (g + g') := fun i j e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i j z)) (by_contra fun z => c (b i j z))).trans (add_zero 0))
theorem SubFamily.smul (a : SubFamily H S g) (c : A) : SubFamily H S (c • g) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem SubFamily.map (a : SubFamily H S g) (τ : A →+* B) : SubFamily H S (g.map τ) := fun i j e => a i j fun z => e ((congrArg τ z).trans (map_zero τ))
theorem IsIrreducibleClosed.add (a : IsIrreducibleClosed H S x) (b : IsIrreducibleClosed H S y) : IsIrreducibleClosed H S (x + y) := fun i e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i z)) (by_contra fun z => c (b i z))).trans (add_zero 0))
theorem IsIrreducibleClosed.smul (a : IsIrreducibleClosed H S x) (c : A) : IsIrreducibleClosed H S (c • x) := fun i e => a i (right_ne_zero_of_mul e)
theorem IsIrreducibleClosed.neg2 (a : IsIrreducibleClosed H S x) : IsIrreducibleClosed H S (-x) := fun i e => a i (neg_ne_zero.1 e)
theorem IsIrreducibleClosed.map (a : IsIrreducibleClosed H S x) (τ : A →+* B) : IsIrreducibleClosed H S (τ ∘ x) := fun i e => a i fun z => e ((congrArg τ z).trans (map_zero τ))
theorem diagonal_weightSupported (h : 0 ∈ S) (d : Fin n → A) : SubFamily H S (diagonal d) := fun i j e => by
  obtain rfl : i = j := by_contra fun c => e (diagonal_apply_ne d c)
  rwa [sub_self]
theorem ad_apply_eq_sum (x : Vec2 n A) (i j : Fin n) : ad H.L A x i j = ∑ c, x c * H.L.c c i j := by simp [ad, Matrix.sum_apply]
theorem IsIrreducibleClosed.ad (a : IsIrreducibleClosed H S x) : SubFamily H S (ad H.L A x) := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ad_apply_eq_sum x i j ▸ e)
  rw [H.inducedMap c j i fun z => e (by rw [z, Int.cast_zero, mul_zero]), add_sub_cancel_right]
  exact a c (left_ne_zero_of_mul e)
theorem SubFamily.of_mul_of_regular_det (M : AddSubmonoid (Fin l → ℤ)) (a : SubFamily H M g) (r : IsRegular g.det) (b : SubFamily H S (k * g))
    (h : ∀ s ∈ S, ∀ t ∈ M, s + t ∈ S) : SubFamily H S k := by
  have m : ∀ q : Polynomial A, SubFamily H M (Polynomial.aeval g q) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact diagonal_weightSupported M.zero_mem _
    | add _ _ u v => rw [map_add]; exact u.add v
    | monomial j c u => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact u.mul a fun _ s _ t => M.add_mem s t
  have e := congrArg (Polynomial.aeval g) (Polynomial.X_mul_divX_add g.charpoly)
  rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have s := b.mul (m g.charpoly.divX) h
  rw [mul_assoc, eq_neg_of_add_eq_zero_left e, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at s
  refine fun i j z => s i j (neg_ne_zero.2 fun c => z (r.left.mul_left_eq_zero_iff.1 ?_))
  rw [det_eq_sign_charpoly_coeff, mul_assoc]
  exact (congrArg _ c).trans (mul_zero _)
theorem SubFamily.inv2 (M : AddSubmonoid (Fin l → ℤ)) (a : SubFamily H M g) (u : IsUnit g.det) : SubFamily H M g⁻¹ :=
  a.of_mul_of_regular_det M u.isRegular (by rw [nonsing_inv_mul _ u]; exact diagonal_weightSupported M.zero_mem _) fun _ s _ t => M.add_mem s t
variable (μ) in
def nonnegDotSubmonoid : AddSubmonoid (Fin l → ℤ) where
  carrier := {s | 0 ≤ s ⬝ᵥ μ}
  zero_mem' := (zero_dotProduct μ).ge
  add_mem' {a b} s t := (add_nonneg (show 0 ≤ a ⬝ᵥ μ from s) (show 0 ≤ b ⬝ᵥ μ from t)).trans_eq (add_dotProduct _ _ _).symm
theorem isWeightTriangular_iff_subFamily : isWeightTriangular H μ g ↔ SubFamily H (nonnegDotSubmonoid μ) g := forall₂_congr fun i j => by
  show _ ↔ (_ → 0 ≤ _ ⬝ᵥ μ)
  rw [sub_dotProduct, sub_nonneg, ← not_lt, not_imp_not]
theorem isWeightTriangular_mul (a : isWeightTriangular H μ g) (b : isWeightTriangular H μ g') : isWeightTriangular H μ (g * g') :=
  isWeightTriangular_iff_subFamily.2 ((isWeightTriangular_iff_subFamily.1 a).mul (isWeightTriangular_iff_subFamily.1 b) fun _ s _ t => (nonnegDotSubmonoid μ).add_mem s t)
theorem inv10 (a : isWeightTriangular H μ g) (u : IsUnit g.det) : isWeightTriangular H μ g⁻¹ := isWeightTriangular_iff_subFamily.2 ((isWeightTriangular_iff_subFamily.1 a).inv2 _ u)
theorem weightLowerTriangular_of_mul_right (a : isWeightTriangular H μ g) (r : IsRegular g.det) (b : isWeightTriangular H μ (k * g)) : isWeightTriangular H μ k :=
  isWeightTriangular_iff_subFamily.2 ((isWeightTriangular_iff_subFamily.1 a).of_mul_of_regular_det _ r (isWeightTriangular_iff_subFamily.1 b) fun _ s _ t => (nonnegDotSubmonoid μ).add_mem s t)
theorem isWeightTriangular_map (a : isWeightTriangular H μ g) (τ : A →+* B) : isWeightTriangular H μ (g.map τ) := fun i j h => (congrArg τ (a i j h)).trans (map_zero τ)
theorem ad_map_ringHom (τ : A →+* B) (v : Vec2 n A) : ad H.L B (τ ∘ v) = (ad H.L A v).map τ := by
  ext i j; simp [ad_apply_eq_sum]
theorem map_mulVec_comp3 (τ : A →+* B) (G : SquareMatrix n A) (v : Vec2 n A) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem map_smul_mul_ad_eq (τ : A →+* B) {c : A} (h : ∀ x, c • (g * ad H.L A x) = ad H.L A (g *ᵥ x) * g) (v : Vec2 n B) :
    τ c • (g.map τ * ad H.L B v) = ad H.L B (g.map τ *ᵥ v) * g.map τ := by
  have q : ∀ i, τ c • (g.map τ * ad H.L B (Pi.single i 1)) = ad H.L B (g.map τ *ᵥ Pi.single i 1) * g.map τ := fun i => by
    rw [show (Pi.single i 1 : Vec2 n B) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      map_mulVec_comp3, ad_map_ringHom, ad_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => (map_mul τ _ _).symm
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, L.ad_sum, L.ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_comm (τ c), q]
theorem bounded_det2 (a : isLatticeAutomorphism H Λ g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 a.1.1
theorem isLatticeAutomorphism_one : isLatticeAutomorphism H Λ (1 : SquareMatrix n A) := ⟨⟨isUnit_one, fun x => by simp⟩, diagonal_weightSupported (H := H) (S := Λ) Λ.zero_mem _⟩
theorem bounded_mul4 (a : isLatticeAutomorphism H Λ g) (b : isLatticeAutomorphism H Λ g') : isLatticeAutomorphism H Λ (g * g') :=
  ⟨⟨a.1.1.mul b.1.1, L.harm.mul a.1.2 b.1.2⟩, SubFamily.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 b.2 fun _ s _ t => Λ.add_mem s t⟩
theorem nonsing_inv (a : isLatticeAutomorphism H Λ g) : isLatticeAutomorphism H Λ g⁻¹ := ⟨⟨isUnit_nonsing_inv_iff.2 a.1.1, L.harm.inv2 a.1.2 (mul_nonsing_inv _ (bounded_det2 a))⟩,
  SubFamily.inv2 Λ.toAddSubmonoid a.2 (bounded_det2 a)⟩
theorem map_ringHom2 (a : isLatticeAutomorphism H Λ g) (τ : A →+* B) : isLatticeAutomorphism H Λ (g.map τ) := ⟨⟨a.1.1.map τ.mapMatrix, fun v => by
  simpa using map_smul_mul_ad_eq τ (c := 1) (fun x => (one_smul _ _).trans (a.1.2 x)) v⟩, SubFamily.map (H := H) (S := Λ) a.2 τ⟩
theorem inv_map (u : IsUnit g.det) (τ : A →+* B) : g⁻¹.map τ = (g.map τ)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero τ) (map_one τ)])).symm
theorem pScaling_map (τ : A →+* B) : (hCofWeight p H μ A).map τ = hCofWeight p H μ B := by
  rw [hCofWeight, diagonal_map (map_zero τ)]; simp only [map_pow, map_natCast]; rfl
theorem pScaling_mul_left_cancel (r : IsRegular (p : A)) (e : hCofWeight p H μ A * g = hCofWeight p H μ A * g') : g = g' := Matrix.ext fun i j =>
  (r.pow _).left ((diagonal_mul _ g i j).symm.trans ((congrFun₂ e i j).trans (diagonal_mul _ g' i j)))
theorem smul_left_cancel_of_isRegular {c : A} (r : IsRegular c) (e : c • g = c • g') : g = g' := Matrix.ext fun i j => r.left (congrFun₂ e i j)

variable (H μ A) in
structure TaggedIndex : Prop where
  k : IsUnit (killingMatrix2 H.L A).det
  six_isUnit : IsUnit (6 : A)
  w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1
theorem killingMatrix_map2 (τ : A →+* B) : (killingMatrix2 H.L A).map τ = killingMatrix2 H.L B := Matrix.ext fun _ _ => map_intCast τ _
theorem curve_point_gives_solution (s : FiniteGrowthAlgebra.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TaggedIndex H μ A := by
  refine ⟨(killingMatrix2 H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (killingMatrix2 H.L A).det = (killingMatrix2 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (killingMatrix_map2 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.killingMatrix2 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
variable (H μ) in
def weightDiagonal2 (A : Type) [CommRing A] : SquareMatrix n A := diagonal fun i => ((H.wt i ⬝ᵥ μ : ℤ) : A)
variable (H μ) in
def adjointProjector (A : Type) [CommRing A] : SquareMatrix n A := diagonal fun i => if H.wt i ⬝ᵥ μ = -1 then 1 else 0
variable (H μ) in
def liftToGenericFiber (g : SquareMatrix n A) : SquareMatrix n A := adjointProjector H μ A * g * adjointProjector H μ A + (1 - adjointProjector H μ A)
theorem SubmoduleModel : adjointProjector H μ A * adjointProjector H μ A = adjointProjector H μ A := by
  rw [adjointProjector, diagonal_mul_diagonal]; congr; ext i; split_ifs <;> simp
theorem intervalGrading (a b c : Fin n → A) (h : ∀ q i j, H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ → a i = b q * c j) (x : Vec2 n A) :
    diagonal a * ad H.L A x = ad H.L A (diagonal b *ᵥ x) * diagonal c := Matrix.ext fun i j => by
  rw [diagonal_mul, mul_diagonal, ad_apply_eq_sum, ad_apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  · rw [mulVec_diagonal, h q i j (by rw [H.inducedMap q j i z, add_dotProduct])]; ring
theorem adjointProjector_transpose_killing : (adjointProjector H (-μ) A)ᵀ * killingMatrix2 H.L A = killingMatrix2 H.L A * adjointProjector H μ A := Matrix.ext fun i j => by
  rw [adjointProjector, adjointProjector, diagonal_transpose, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : (H.L.c i * H.L.c j).trace = 0
  · simp [killingMatrix2, z]
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, ∑ b, H.L.c i a b * H.L.c j b a ≠ 0 from z)
  obtain ⟨b, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have e := congrArg (· ⬝ᵥ μ) ((H.inducedMap i b a (left_ne_zero_of_mul z)).trans (congrArg _ (H.inducedMap j a b (right_ne_zero_of_mul z))))
  simp only [add_dotProduct] at e
  rw [dotProduct_neg, show -(H.wt i ⬝ᵥ μ) = H.wt j ⬝ᵥ μ by omega]

namespace TaggedIndex
variable (G : TaggedIndex H μ A)
include G
theorem map (τ : A →+* B) : TaggedIndex H μ B := ⟨(τ.map_det (killingMatrix2 H.L A)).trans (congrArg det (killingMatrix_map2 τ)) ▸ G.k.map τ, map_ofNat τ 6 ▸ G.six_isUnit.map τ, G.w⟩
theorem neg2 : TaggedIndex H (-μ) A := ⟨G.k, G.six_isUnit, fun i => by rw [dotProduct_neg, abs_neg]; exact G.w i⟩
theorem eq_zero_of_zsmul_eq_zero : Ring.inverse (2 : A) * 2 = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.six_isUnit))
theorem traceOrthogonal (h : ∀ y, y ⬝ᵥ killingMatrix2 H.L A *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← nonsing_inv_mul _ G.k, ← mulVec_mulVec, show killingMatrix2 H.L A *ᵥ x = 0 from
    funext fun i => (single_one_dotProduct i _).symm.trans (h _), mulVec_zero]
theorem inj (e : ad H.L A x = ad H.L A y) : x = y := sub_eq_zero.1 (G.traceOrthogonal fun z => by
  rw [L.killing_eq_trace_ad_mul, L.ad_sub, e, sub_self, mul_zero, trace_zero])
theorem weightDifference (a : SubFamily H S (ad H.L A x)) : IsIrreducibleClosed H S x := by
  classical
  have : (fun c => if H.wt c ∈ S then x c else 0) = x := G.inj (Matrix.ext fun i j => by
    by_cases m : H.wt i - H.wt j ∈ S
    · rw [ad_apply_eq_sum, ad_apply_eq_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : H.L.c c i j = 0
      · simp [z]
      · rw [H.inducedMap c j i z, add_sub_cancel_right] at m
        simp [m]
    · exact (by_contra fun z => m (IsIrreducibleClosed.ad (fun c e => by_contra fun q => e (by simp [q])) i j z)).trans
        (by_contra fun z => m (a i j (Ne.symm z))))
  exact fun i e => by_contra fun q => e (by rw [← this]; simp [q])
theorem exp_zero2 : ∃ h, ad H.L A h = weightDiagonal2 H μ A := by
  obtain ⟨h, e⟩ : ∃ h, killingMatrix2 H.L A *ᵥ h = fun i => (ad H.L A (Pi.single i 1) * weightDiagonal2 H μ A).trace :=
    ⟨(killingMatrix2 H.L A)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ G.k, one_mulVec]⟩
  have t : ∀ x, (ad H.L A x * (ad H.L A h - weightDiagonal2 H μ A)).trace = 0 := fun x => by
    rw [mul_sub, trace_sub, ← L.killing_eq_trace_ad_mul, e, sub_eq_zero]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [L.ad_sum, L.ad_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  have d : ∀ x, ad H.L A (weightDiagonal2 H μ A *ᵥ x) = weightDiagonal2 H μ A * ad H.L A x - ad H.L A x * weightDiagonal2 H μ A := fun x => Matrix.ext fun i j => by
    rw [weightDiagonal2, Matrix.sub_apply, diagonal_mul, mul_diagonal, ad_apply_eq_sum, ad_apply_eq_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : H.L.c q i j = 0
    · simp [z]
    · rw [mulVec_diagonal, H.inducedMap q j i z, add_dotProduct]; push_cast; ring
  refine ⟨h, sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun j => (G.traceOrthogonal fun y => ?_).trans (zero_mulVec _).symm)⟩
  rw [← t (ad H.L A (Pi.single j 1) *ᵥ y), L.killing_eq_trace_ad_mul, sub_mulVec, L.ad_sub, d, L.ad_bracket_eq_commutator, L.ad_bracket_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm (ad H.L A (Pi.single j 1))]
def h : Vec2 n A := G.exp_zero2.choose
theorem ad_gradingElement : ad H.L A G.h = weightDiagonal2 H μ A := G.exp_zero2.choose_spec
theorem gradingElement_weight_zero : IsIrreducibleClosed H {0} G.h := G.weightDifference (G.ad_gradingElement ▸ diagonal_weightSupported (Set.mem_singleton 0) _)
theorem comp_eq2 (τ : A →+* B) (G' : TaggedIndex H μ B) : τ ∘ G.h = G'.h := G'.inj (by
  rw [ad_map_ringHom, ad_gradingElement, ad_gradingElement, weightDiagonal2, diagonal_map (map_zero τ)]; simp only [map_intCast]; rfl)
theorem exists_representation_and_projection (a : SubFamily H {s | s ⬝ᵥ μ < -2} g) : g = 0 := Matrix.ext fun i j => by_contra fun z => by
  have := a i j z; have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct] at *; omega
omit G in
theorem lo (a : ActiveKeysBounded H μ Λ Z) : SubFamily H {s | s ⬝ᵥ μ = -1} (ad H.L A Z) := IsIrreducibleClosed.ad fun i e => (a i e).1
theorem exists_fourth_roots (a : ActiveKeysBounded H μ Λ Z) (b : ActiveKeysBounded H μ Λ Z') : ad H.L A Z *ᵥ Z' = 0 := funext fun i => by_contra fun z => by
  have := (lo a).modularAction (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ = -2}) (fun i e => (b i e).1)
    (fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) i z
  have := abs_le.1 (G.w i)
  simp only [Set.mem_setOf] at *; omega
theorem degree_blockSum_ge {Z'' : Vec2 n A} (a : ActiveKeysBounded H μ Λ Z) (b : ActiveKeysBounded H μ Λ Z') (c : ActiveKeysBounded H μ Λ Z'') :
    ad H.L A Z * (ad H.L A Z' * ad H.L A Z'') = 0 := G.exists_representation_and_projection ((lo a).mul ((lo b).mul (U := {s | s ⬝ᵥ μ = -2}) (lo c)
  fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) fun _ s _ t =>
    ((add_dotProduct _ _ _).trans (congrArg₂ _ s t)).trans_lt (by norm_num))
theorem ex_add (a : ActiveKeysBounded H μ Λ Z) (b : ActiveKeysBounded H μ Λ Z') : ex H (Z + Z') = ex H Z * ex H Z' := by
  have c : ad H.L A Z' * ad H.L A Z = ad H.L A Z * ad H.L A Z' := by rw [← sub_eq_zero, ← L.ad_bracket_eq_commutator, G.exists_fourth_roots b a, L.ad_zero]
  simp only [ex, L.ad_add, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, c, G.degree_blockSum_ge a a b,
    G.degree_blockSum_ge a b b, mul_zero, smul_zero, add_zero]
  linear_combination (norm := module) G.eq_zero_of_zsmul_eq_zero • (ad H.L A Z * ad H.L A Z')
omit G in
theorem ex_zero : ex H (0 : Vec2 n A) = 1 := by simp [ex, L.ad_zero]
theorem ex_neg_mul_ex (a : ActiveKeysBounded H μ Λ Z) : ex H (-Z) * ex H Z = 1 := by
  rw [← G.ex_add (IsIrreducibleClosed.neg2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) a) a, neg_add_cancel, ex_zero]
theorem map_ex (τ : A →+* B) (Z : Vec2 n A) : (ex H Z).map τ = ex H (τ ∘ Z) := by
  have : τ (Ring.inverse 2) = Ring.inverse 2 := by
    linear_combination Ring.inverse 2 * ((congrArg (τ _ * ·) (map_ofNat τ 2)).symm.trans ((map_mul τ _ _).symm.trans
      ((congrArg τ G.eq_zero_of_zsmul_eq_zero).trans (map_one τ)))) - τ (Ring.inverse 2) * (G.map τ).eq_zero_of_zsmul_eq_zero
  rw [ex, ex, ad_map_ringHom, ← this, sq, sq, ← Matrix.map_mul]
  generalize ad H.L A Z * ad H.L A Z = M
  ext i j
  simp [one_apply, apply_ite τ]
theorem exp_isLatticeAutomorphism (a : ActiveKeysBounded H μ Λ Z) : isLatticeAutomorphism H Λ (ex H Z) := by
  have s : SubFamily H Λ (ad H.L A Z) := IsIrreducibleClosed.ad fun i e => (a i e).2
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (G.ex_neg_mul_ex a)), fun x => ?_⟩, ((diagonal_weightSupported (H := H) (S := Λ) Λ.zero_mem _).add s).add
    (SubFamily.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  have t := G.degree_blockSum_ge a a a
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.ad_bracket_eq_commutator, zero_mulVec, L.ad_zero] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.ad_add, L.ad_smul, L.ad_bracket_eq_commutator]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := smul_left_cancel_of_isRegular G.six_isUnit.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.eq_zero_of_zsmul_eq_zero • (a * (b * a) - b * (a * a))
theorem ex_lo_eq (a : ActiveKeysBounded H μ Λ Z) (b : ActiveKeysBounded H μ Λ Z') : ex H Z *ᵥ Z' = Z' := by
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, G.exists_fourth_roots a b, mulVec_zero, smul_zero, add_zero]
theorem exp_mulVec_gradingElement (a : ActiveKeysBounded H μ Λ Z) : ex H Z *ᵥ G.h = G.h + Z := by
  have : ad H.L A Z *ᵥ G.h = Z := by
    rw [L.ad_mul_vec_antisymm, ad_gradingElement]
    ext i
    by_cases z : Z i = 0
    · simp [weightDiagonal2, mulVec_diagonal, z]
    · simp [weightDiagonal2, mulVec_diagonal, (a i z).1]
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, this, G.exists_fourth_roots a a, smul_zero, add_zero]
end TaggedIndex

end PureShimura2.LatticeModel.TriBits
