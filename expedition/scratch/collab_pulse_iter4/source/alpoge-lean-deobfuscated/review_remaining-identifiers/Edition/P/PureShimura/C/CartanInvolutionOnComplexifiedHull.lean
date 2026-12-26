/- Reading edition
Builds the involution 1 + 2·ad(y)² and the associated conjugate-linear map for a point y
with ad(y)³ = −ad(y), proving it is an involutive bracket automorphism making the Killing
pairing nondegenerate, hence excluding abelian ideals.
-/

import Mathlib
import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements
import P.PureShimura.H.HullDecompositionStructureBounds
set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2
open Matrix

section
variable {n : ℕ} (L : LieLattice2 n) {R : Type} [Field R] [CharZero R]

theorem ad_neg2 (x : Vec2 n R) : ad L R (-x) = -ad L R x := by
  simp only [ad, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem ad_mulVec_leibniz (y a b : Vec2 n R) : ad L R y *ᵥ (ad L R a *ᵥ b) =
    ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b := by
  rw [ad_bracket, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem ad_sq_bracket_of_neg_eigen (y : Vec2 n R) (p q : Vec2 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R y *ᵥ (ad L R y *ᵥ (ad L R p *ᵥ q)) =
      (-2 : R) • (ad L R p *ᵥ q) + (2 : R) • (ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q)) := by
  have d : ∀ a b, ad L R y *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b :=
    fun a b => ad_mulVec_leibniz L y a b
  rw [d p q, Matrix.mulVec_add, d p (ad L R y *ᵥ q), d (ad L R y *ᵥ p) q, hp, hq, ad_neg2, Matrix.neg_mulVec,
    Matrix.mulVec_neg]
  module

theorem bracket_ad_images_eq (y : Vec2 n R) (h3 : ad L R y ^ 3 = -ad L R y) (p q : Vec2 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q) = ad L R p *ᵥ q := by
  set A := ad L R y with hA
  set w := ad L R p *ᵥ q with hw
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => ad_mulVec_leibniz L y a b
  have h1 : A *ᵥ w = ad L R p *ᵥ (A *ᵥ q) + ad L R (A *ᵥ p) *ᵥ q := d p q
  have h2 : A *ᵥ (A *ᵥ w) = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by
    rw [h1, Matrix.mulVec_add, d p (A *ᵥ q), d (A *ᵥ p) q, hp, hq, ad_neg2, Matrix.neg_mulVec, Matrix.mulVec_neg]
    module
  have hCubeNeg : A *ᵥ (A *ᵥ (A *ᵥ w)) = -(A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have h4 : A *ᵥ (A *ᵥ (A *ᵥ w)) = (-4 : R) • (A *ᵥ w) := by
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d (A *ᵥ p) (A *ᵥ q), hp, hq, ad_neg2,
      Matrix.neg_mulVec, Matrix.mulVec_neg, h1]
    module
  have h5 : A *ᵥ w = 0 := by
    have : (3 : R) • (A *ᵥ w) = 0 := by
      have e := hCubeNeg.symm.trans h4
      calc (3 : R) • (A *ᵥ w) = -(A *ᵥ w) - (-4 : R) • (A *ᵥ w) := by module
        _ = 0 := by rw [e, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hSqZero : A *ᵥ (A *ᵥ w) = 0 := by rw [h5, Matrix.mulVec_zero]
  rw [hSqZero] at h2
  have : (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q) - w) = 0 := by
    rw [smul_sub]
    calc (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) - (2 : R) • w = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by module
      _ = 0 := h2.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem involution_preserves_bracket (y : Vec2 n R) (h3 : ad L R y ^ 3 = -ad L R y) (u v : Vec2 n R) :
    (1 + (2 : R) • ad L R y ^ 2) *ᵥ (ad L R u *ᵥ v) =
      ad L R ((1 + (2 : R) • ad L R y ^ 2) *ᵥ u) *ᵥ ((1 + (2 : R) • ad L R y ^ 2) *ᵥ v) := by
  set A := ad L R y with hA
  have hMulVecExpand : ∀ x, (1 + (2 : R) • A ^ 2) *ᵥ x = x + (2 : R) • (A *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
  have a3 : ∀ x, A *ᵥ (A *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => ad_mulVec_leibniz L y a b
  set u0 := u + A *ᵥ (A *ᵥ u)
  set u1 := -(A *ᵥ (A *ᵥ u))
  set v0 := v + A *ᵥ (A *ᵥ v)
  set v1 := -(A *ᵥ (A *ᵥ v))
  have hu : u = u0 + u1 := by simp [u0, u1]
  have hWitness : v = v0 + v1 := by simp [v0, v1]
  have hu0 : A *ᵥ u0 = 0 := by simp only [u0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hAvZero : A *ᵥ v0 = 0 := by simp only [v0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hu1 : A *ᵥ (A *ᵥ u1) = -u1 := by simp only [u1, Matrix.mulVec_neg, a3, neg_neg]
  have hv1 : A *ᵥ (A *ᵥ v1) = -v1 := by simp only [v1, Matrix.mulVec_neg, a3, neg_neg]
  have hU : (1 + (2 : R) • A ^ 2) *ᵥ u = u0 - u1 := by rw [hMulVecExpand]; simp only [u0, u1]; module
  have hV2 : (1 + (2 : R) • A ^ 2) *ᵥ v = v0 - v1 := by rw [hMulVecExpand]; simp only [v0, v1]; module
  have k := bracket_ad_images_eq L y h3 u1 v1 hu1 hv1
  have z0 : ad L R (0 : Vec2 n R) = 0 := by simp [ad]
  have hAdZeroZero : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v0)) = 0 := by rw [d u0 v0, hu0, hAvZero, z0, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  have hAdNegZeroOne : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v1)) = -(ad L R u0 *ᵥ v1) := by
    rw [d u0 v1, hu0, z0, Matrix.zero_mulVec, add_zero, d u0 (A *ᵥ v1), hu0, z0, Matrix.zero_mulVec, add_zero, hv1,
      Matrix.mulVec_neg]
  have hAdNegOneZero : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v0)) = -(ad L R u1 *ᵥ v0) := by
    rw [d u1 v0, hAvZero, Matrix.mulVec_zero, zero_add, d (A *ᵥ u1) v0, hAvZero, Matrix.mulVec_zero, zero_add, hu1, ad_neg2,
      Matrix.neg_mulVec]
  have hAdZeroOne : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v1)) = 0 := by
    have e := ad_sq_bracket_of_neg_eigen L y u1 v1 hu1 hv1
    rw [k] at e
    rw [e]
    module
  have hAdBilin : ∀ a b c e : Vec2 n R, ad L R (a + b) *ᵥ (c + e) =
      ad L R a *ᵥ c + ad L R a *ᵥ e + ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [ad_add3, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have hbs : ∀ a b c e : Vec2 n R, ad L R (a - b) *ᵥ (c - e) =
      ad L R a *ᵥ c - ad L R a *ᵥ e - ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [sub_eq_add_neg, sub_eq_add_neg, hAdBilin, ad_neg2, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg]
    abel
  have L1 : ad L R u *ᵥ v = ad L R u0 *ᵥ v0 + ad L R u0 *ᵥ v1 + ad L R u1 *ᵥ v0 + ad L R u1 *ᵥ v1 := by
    rw [← hAdBilin, ← hu, ← hWitness]
  rw [hU, hV2, hbs, hMulVecExpand, L1]
  simp only [Matrix.mulVec_add]
  rw [hAdZeroZero, hAdNegZeroOne, hAdNegOneZero, hAdZeroOne]
  module
end

theorem trace_commutator_product_eq_zero {n : ℕ} (X U matV matW : SquareMatrix n ℂ) (hXUComm : X * U = U * X) (hXVComm : X * matV = matV * X) (hUWComm : U * matW = matW * U) :
    ((X * matW - matW * X) * (U * matV - matV * U)).trace = 0 := by
  have e1 : (X * matW * matV * U).trace = (X * matW * U * matV).trace := by
    rw [Matrix.trace_mul_comm (X * matW * matV) U]
    rw [show U * (X * matW * matV) = X * matW * U * matV by
      rw [← mul_assoc, ← mul_assoc, ← hXUComm, mul_assoc X U matW, hUWComm, ← mul_assoc]]
  have e2 : (matW * X * matV * U).trace = (matW * X * U * matV).trace := by
    rw [Matrix.trace_mul_comm (matW * X * matV) U]
    rw [show U * (matW * X * matV) = matW * X * U * matV by
      rw [← mul_assoc, ← mul_assoc, hUWComm, mul_assoc matW U X, ← hXUComm, ← mul_assoc]]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [e1, e2]
  ring

section
variable (D : Datum2) (y : Vec2 D.n ℝ)

theorem ad_complexify3 (x : Vec2 D.n ℝ) : ad D.L ℂ (permutationTags x) = (ad D.L ℝ x).map Complex.ofRealHom := by
  ext i j
  simp [ad, permutationTags, Matrix.sum_apply]

theorem killingMatrix_complex_eq_map : killingMatrix2 D.L ℂ = (killingMatrix2 D.L ℝ).map Complex.ofRealHom := by
  ext i j
  simp [killingMatrix2]

theorem ad_cube_eq_neg (hy : y ∈ D.X) : ad D.L ℂ (permutationTags y) ^ 3 = -ad D.L ℂ (permutationTags y) := by
  obtain ⟨h3, -⟩ : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  rw [ad_complexify3, ← Matrix.map_pow, h3, Matrix.map_neg _ (map_neg Complex.ofRealHom)]

def cartanInvolutionMatrix : SquareMatrix D.n ℂ := 1 + (2 : ℂ) • ad D.L ℂ (permutationTags y) ^ 2

def cartanConjugation (x : Vec2 D.n ℂ) : Vec2 D.n ℂ := -(cartanInvolutionMatrix D y *ᵥ star x)

theorem cartanInvolutionMatrix_eq_map : cartanInvolutionMatrix D y = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2).map Complex.ofRealHom := by
  unfold cartanInvolutionMatrix
  rw [ad_complexify3]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pow_two, Matrix.mul_apply]

theorem star_mulVec_real_matrix (M : SquareMatrix D.n ℝ) (x : Vec2 D.n ℂ) :
    star (M.map Complex.ofRealHom *ᵥ x) = M.map Complex.ofRealHom *ᵥ star x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem star_ad_mulVec3 (x z : Vec2 D.n ℂ) : star (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (star x) *ᵥ star z := by
  ext k
  simp [Matrix.mulVec, dotProduct, ad_apply5, Pi.star_apply, star_sum, star_mul', Complex.star_def]

theorem cartanInvolutionMatrix_mulVec (x : Vec2 D.n ℂ) :
    cartanInvolutionMatrix D y *ᵥ x = x + (2 : ℂ) • (ad D.L ℂ (permutationTags y) *ᵥ (ad D.L ℂ (permutationTags y) *ᵥ x)) := by
  unfold cartanInvolutionMatrix
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]

theorem ad_cube_mulVec_eq_neg (hy : y ∈ D.X) (x : Vec2 D.n ℂ) :
    ad D.L ℂ (permutationTags y) *ᵥ (ad D.L ℂ (permutationTags y) *ᵥ (ad D.L ℂ (permutationTags y) *ᵥ x)) = -(ad D.L ℂ (permutationTags y) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show ad D.L ℂ (permutationTags y) * ad D.L ℂ (permutationTags y) * ad D.L ℂ (permutationTags y) = ad D.L ℂ (permutationTags y) ^ 3 by rw [pow_succ, pow_two],
    ad_cube_eq_neg D y hy, Matrix.neg_mulVec]

theorem cartanInvolution_involutive (hy : y ∈ D.X) (x : Vec2 D.n ℂ) : cartanInvolutionMatrix D y *ᵥ (cartanInvolutionMatrix D y *ᵥ x) = x := by
  rw [cartanInvolutionMatrix_mulVec D y x, cartanInvolutionMatrix_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ad_cube_mulVec_eq_neg D y hy (ad D.L ℂ (permutationTags y) *ᵥ x)]
  module

theorem cartanConjugation_involutive (hy : y ∈ D.X) (x : Vec2 D.n ℂ) : cartanConjugation D y (cartanConjugation D y x) = x := by
  unfold cartanConjugation
  rw [star_neg, cartanInvolutionMatrix_eq_map, star_mulVec_real_matrix, star_star, ← cartanInvolutionMatrix_eq_map, Matrix.mulVec_neg, neg_neg, cartanInvolution_involutive D y hy]

theorem cartanConjugation_bracket (hy : y ∈ D.X) (x z : Vec2 D.n ℂ) :
    cartanConjugation D y (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (cartanConjugation D y z) *ᵥ cartanConjugation D y x := by
  unfold cartanConjugation
  rw [star_ad_mulVec3]
  unfold cartanInvolutionMatrix
  rw [involution_preserves_bracket D.L (permutationTags y) (ad_cube_eq_neg D y hy), ad_neg2, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  conv_rhs => rw [ad_mulVec_antisymm3]

theorem re_quadratic_form_real_matrix (P : SquareMatrix D.n ℝ) (x : Vec2 D.n ℂ) : (x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x).re =
    (fun i => (x i).re) ⬝ᵥ P *ᵥ (fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ P *ᵥ (fun i => (x i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.star_apply, Complex.star_def]
  try ring

theorem killing_cartanConjugation_ne_zero (hy : y ∈ D.X) (x : Vec2 D.n ℂ) (hx : x ≠ 0) : x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ cartanConjugation D y x ≠ 0 := by
  obtain ⟨-, hpd⟩ : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  set P := -(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) with hP
  have e : x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ cartanConjugation D y x = x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x := by
    unfold cartanConjugation
    rw [cartanInvolutionMatrix_eq_map, killingMatrix_complex_eq_map, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, hP, Matrix.map_neg _ (map_neg Complex.ofRealHom),
      Matrix.neg_mulVec]
  rw [e]
  intro h0
  have hRe := congrArg Complex.re h0
  rw [re_quadratic_form_real_matrix, Complex.zero_re] at hRe
  have q : ∀ v : Vec2 D.n ℝ, 0 ≤ v ⬝ᵥ P *ᵥ v := by
    intro v
    by_cases hWitness : v = 0
    · simp [hWitness]
    · have := hpd.dotProduct_mulVec_pos hWitness
      rw [star_trivial] at this
      exact this.le
  have hab : (fun i => (x i).re) ≠ 0 ∨ (fun i => (x i).im) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    exact Complex.ext (by simpa using congrFun hc.1 i) (by simpa using congrFun hc.2 i)
  rcases hab with ha | hb
  · have := hpd.dotProduct_mulVec_pos ha
    rw [star_trivial] at this
    linarith [q (fun i => (x i).im)]
  · have := hpd.dotProduct_mulVec_pos hb
    rw [star_trivial] at this
    linarith [q (fun i => (x i).re)]

theorem ad_complexify_mulVec2 (x : Vec2 D.n ℝ) : ad D.L ℂ (permutationTags y) *ᵥ permutationTags x = permutationTags (ad D.L ℝ y *ᵥ x) := by
  ext k
  simp [permutationTags, Matrix.mulVec, dotProduct, ad_apply5]

theorem complexify_mem_of_mem_realify (V : RationalSubspace D.n) : ∀ x ∈ project2 V, permutationTags x ∈ degreeBlock V := by
  intro x hx
  unfold project2 at hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨v, hWitness, rfl⟩ := hw; exact Submodule.subset_span ⟨v, hWitness, rfl⟩
  | zero => rw [show permutationTags (0 : Vec2 D.n ℝ) = 0 by ext; simp [permutationTags]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [show permutationTags (a + b) = permutationTags a + permutationTags b by ext; simp [permutationTags]]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [show permutationTags (r • a) = (r : ℂ) • permutationTags a by ext; simp [permutationTags]]; exact Submodule.smul_mem _ _ ha

theorem cartanConjugation_mem (hy : y ∈ D.X) (V : RationalSubspace D.n) (hV : ∀ x ∈ project2 V, ad D.L ℝ y *ᵥ x ∈ project2 V) :
    ∀ w ∈ degreeBlock V, cartanConjugation D y w ∈ degreeBlock V := by
  have hA : ∀ w ∈ degreeBlock V, ad D.L ℂ (permutationTags y) *ᵥ w ∈ degreeBlock V := by
    intro w hw
    unfold degreeBlock at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hWitness, rfl⟩ := hw
      rw [ad_complexify_mulVec2]
      exact complexify_mem_of_mem_realify D V _ (hV _ (Submodule.subset_span ⟨v, hWitness, rfl⟩))
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
  have hs : ∀ w ∈ degreeBlock V, star w ∈ degreeBlock V := by
    intro w hw
    unfold degreeBlock at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hWitness, rfl⟩ := hw
      rw [show star (permutationTags (countable_algebraicClosure_rat v)) = permutationTags (countable_algebraicClosure_rat v) by ext; simp [permutationTags, countable_algebraicClosure_rat, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]]
      exact Submodule.subset_span ⟨v, hWitness, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  intro w hw
  unfold cartanConjugation
  rw [cartanInvolutionMatrix_mulVec]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (hs w hw) (Submodule.smul_mem _ _ (hA _ (hA _ (hs w hw)))))

theorem le_span_brackets_of_le_derived (V : RationalSubspace D.n) (hp : V ≤ D.shiftDerivation V) :
    degreeBlock V ≤ Submodule.span ℂ {z | ∃ b ∈ degreeBlock V, ∃ b' ∈ degreeBlock V, z = ad D.L ℂ b *ᵥ b'} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hWitness, rfl⟩
  have h := hp hWitness
  clear hWitness
  unfold Datum2.shiftDerivation at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, _, Submodule.subset_span ⟨x', hx', rfl⟩,
      (ad_complex_cast_mulVec D.L x x').symm⟩
  | zero =>
    show permutationTags (countable_algebraicClosure_rat (0 : Vec2 D.n ℚ)) ∈ _
    rw [show permutationTags (countable_algebraicClosure_rat (0 : Vec2 D.n ℚ)) = 0 by ext; simp [permutationTags, countable_algebraicClosure_rat]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    show permutationTags (countable_algebraicClosure_rat (a + b)) ∈ _
    rw [show permutationTags (countable_algebraicClosure_rat (a + b)) = permutationTags (countable_algebraicClosure_rat a) + permutationTags (countable_algebraicClosure_rat b) by ext; simp [permutationTags, countable_algebraicClosure_rat]]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    show permutationTags (countable_algebraicClosure_rat (q • a)) ∈ _
    rw [show permutationTags (countable_algebraicClosure_rat (q • a)) = (q : ℂ) • permutationTags (countable_algebraicClosure_rat a) by ext; simp [permutationTags, countable_algebraicClosure_rat]]; exact Submodule.smul_mem _ _ ha
end

theorem no_abelian_ideals_of_stable_sub : StableSubNoAbelianIdeals := by
  intro D y hy V hsub hst hVProp _ I hI hIProp hab
  have z0 : ad D.L ℂ (0 : Vec2 D.n ℂ) = 0 := by simp [ad]
  have hOpenSub := cartanConjugation_mem D y hy V hst
  have hAdInvariant : ∀ c ∈ degreeBlock V, ∀ b ∈ I, ad D.L ℂ c *ᵥ b ∈ I := fun c hc b hb => hIProp c hc b hb
  have hAdKill : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0 := fun a ha b hb => hab a ha b hb
  have pos : ∀ x, x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ cartanConjugation D y x = 0 → x = 0 := fun x h => by
    by_contra hx
    exact killing_cartanConjugation_ne_zero D y hy x hx h
  have comm : ∀ a b : Vec2 D.n ℂ, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a := by
    intro a b h
    have := congrArg (ad D.L ℂ) h
    rw [ad_bracket, z0] at this
    exact sub_eq_zero.mp this
  have s1 : ∀ a ∈ I, ad D.L ℂ a *ᵥ cartanConjugation D y a = 0 := by
    intro a ha
    have hz : ad D.L ℂ a *ᵥ cartanConjugation D y a ∈ I := by
      rw [ad_mulVec_antisymm3]
      exact I.neg_mem (hAdInvariant _ (hOpenSub a (hI ha)) a ha)
    have hFixed : cartanConjugation D y (ad D.L ℂ a *ᵥ cartanConjugation D y a) = ad D.L ℂ a *ᵥ cartanConjugation D y a := by
      rw [cartanConjugation_bracket D y hy, cartanConjugation_involutive D y hy]
    apply pos
    rw [hFixed, killing_invariant2, hAdKill _ hz a ha]
    simp
  have s2 : ∀ a ∈ I, ∀ b ∈ degreeBlock V, ad D.L ℂ b *ᵥ a = 0 := by
    intro a ha b hb
    have hu : ad D.L ℂ b *ᵥ a ∈ I := hAdInvariant b hb a ha
    generalize hu' : ad D.L ℂ b *ᵥ a = u at hu
    have hW : ad D.L ℂ a *ᵥ cartanConjugation D y u = 0 := by
      apply pos
      rw [cartanConjugation_bracket D y hy a (cartanConjugation D y u), cartanConjugation_involutive D y hy u, killing_eq_trace_ad, ad_bracket, ad_bracket]
      exact trace_commutator_product_eq_zero _ _ _ _ (comm _ _ (hAdKill a ha _ hu)) (comm _ _ (s1 a ha)) (comm _ _ (s1 _ hu))
    apply pos
    rw [← hu', ← killing_invariant2, hu', hW]
    simp
  have hIZero : ∀ a ∈ I, a = 0 := by
    intro a ha
    have hc : ∀ b' ∈ degreeBlock V, ad D.L ℂ b' *ᵥ cartanConjugation D y a = 0 := by
      intro b' hb'
      have h1 : cartanConjugation D y (ad D.L ℂ b' *ᵥ cartanConjugation D y a) = 0 := by
        rw [cartanConjugation_bracket D y hy, cartanConjugation_involutive D y hy, ad_mulVec_antisymm3, s2 a ha _ (hOpenSub b' hb'), neg_zero]
      have := congrArg (cartanConjugation D y) h1
      rwa [cartanConjugation_involutive D y hy, show cartanConjugation D y 0 = 0 by simp [cartanConjugation]] at this
    have key : ∀ w ∈ Submodule.span ℂ {z | ∃ b ∈ degreeBlock V, ∃ b' ∈ degreeBlock V, z = ad D.L ℂ b *ᵥ b'},
        w ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ cartanConjugation D y a = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, b', hb', rfl⟩ := hw
        rw [← killing_invariant2, hc b' hb']
        simp
      | zero => simp
      | add u v _ _ hu hWitness => rw [add_dotProduct, hu, hWitness, add_zero]
      | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
    exact pos a (key a (le_span_brackets_of_le_derived D V hVProp (hI ha)))
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℂ).mpr (hIZero a ha)

theorem structure_bounds_of_center_and_existence (hz : CenterSpannedByIntegralEigen) (he : AdmissibleDecompositionExists) : poincareSeriesConvergence := structure_bounds_of_stable_sub hz he no_abelian_ideals_of_stable_sub

end PureShimura2.BinaryPolynomial2
