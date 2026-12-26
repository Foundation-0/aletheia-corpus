/- Reading edition
Builds a Lie algebra from integer structure constants, proves the Killing form is
nondegenerate when periods exist, and uses Lagrange eigenprojectors with coroot
combinations to show ideals admit regular spanning sets.
-/

import Mathlib
import P.PureShimura.S.StructuralHypothesesForZilberPink

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex NumberField PureShimura2.GeometricPointStabilizers
open Transfer4 (RulePiece queryKey)
open E (ComplexSubfield UniformResiduesBelowDepth toPadicSquareMatrix)
open PureShimura2.Lie (isAutomorphismMatrix monoElt)
open Polynomial

section LieWeights
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K]

theorem ad_add10 (x y : Vec2 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_smul9 (c : K) (x : Vec2 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_zero5 : ad L K (0 : Vec2 n K) = 0 := by simp [ad]

theorem structConst_commutator2 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem bracket_apply2 (x y : Vec2 n K) (k : Fin n) :
    monoElt L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [monoElt, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_mul_ad (x y : Vec2 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem smul_mulVec_assoc3 (c : K) (M : SquareMatrix n K) (v : Vec2 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem ad_bracket2 (x y : Vec2 n K) :
    ad L K (monoElt L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (monoElt L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, bracket_apply2, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := ad_mul_ad L x y
  have hAdMulExpand : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [ad_mul_ad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, hAdMulExpand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, structConst_commutator2]

theorem ad_mulVec_bracket (x y v : Vec2 n K) :
    ad L K x *ᵥ monoElt L K y v = monoElt L K (ad L K x *ᵥ y) v + monoElt L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (ad_bracket2 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [monoElt] at h ⊢
  rw [h]; abel

theorem ad_bracket_eigen_add2 (x y v : Vec2 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (hWitness : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ monoElt L K y v = (a + b) • monoElt L K y v := by
  rw [ad_mulVec_bracket, hy, hWitness]
  simp only [monoElt, ad_smul9, smul_mulVec_assoc3, Matrix.mulVec_smul, add_smul]

theorem bracket_add_left2 (y y' v : Vec2 n K) : monoElt L K (y + y') v = monoElt L K y v + monoElt L K y' v := by
  simp [monoElt, ad_add10, Matrix.add_mulVec]

theorem bracket_add_right2 (y v v' : Vec2 n K) : monoElt L K y (v + v') = monoElt L K y v + monoElt L K y v' := by
  simp [monoElt, Matrix.mulVec_add]

theorem bracket_smul_left2 (c : K) (y v : Vec2 n K) : monoElt L K (c • y) v = c • monoElt L K y v := by
  simp [monoElt, ad_smul9, smul_mulVec_assoc3]

theorem bracket_smul_right2 (c : K) (y v : Vec2 n K) : monoElt L K y (c • v) = c • monoElt L K y v := by
  simp [monoElt, Matrix.mulVec_smul]

theorem bracket_zero_left2 (v : Vec2 n K) : monoElt L K 0 v = 0 := by simp [monoElt, ad_zero5]
theorem bracket_zero_right2 (v : Vec2 n K) : monoElt L K v 0 = 0 := by simp [monoElt]

theorem bracket_sub_left (y y' v : Vec2 n K) : monoElt L K (y - y') v = monoElt L K y v - monoElt L K y' v := by
  have := bracket_add_left2 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem bracket_sub_right (y v v' : Vec2 n K) : monoElt L K y (v - v') = monoElt L K y v - monoElt L K y v' := by
  simp [monoElt, Matrix.mulVec_sub]

theorem bracket_jacobi (c c' b : Vec2 n K) :
    monoElt L K (monoElt L K c c') b = monoElt L K c (monoElt L K c' b) - monoElt L K c' (monoElt L K c b) := by
  have h := ad_bracket2 L c c'
  simp only [monoElt] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end LieWeights


theorem bracket_self2 {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (x : Vec2 n K) : monoElt L K x x = 0 := by
  ext k
  rw [bracket_apply2, Pi.zero_apply]
  have h : ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt i j k]; push_cast; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def StructLie {n : ℕ} (_L : LieLattice2 n) (K : Type) : Type := Fin n → K

section StructLie
variable {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K]

instance StructLie.instLieRing : LieRing (StructLie L K) :=
  { (inferInstance : AddCommGroup (Fin n → K)) with
    bracket := fun x y => monoElt L K x y
    add_lie := fun x y z => bracket_add_left2 L x y z
    lie_add := fun x y z => bracket_add_right2 L x y z
    lie_self := fun x => bracket_self2 L x
    leibniz_lie := fun x y z => ad_mulVec_bracket L x y z }

instance StructLie.instLieAlgebra : LieAlgebra K (StructLie L K) :=
  { (inferInstance : Module K (Fin n → K)) with
    lie_smul := fun c x y => bracket_smul_right2 L c x y }

instance StructLie.instFiniteDimensional3 : FiniteDimensional K (StructLie L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

theorem lie_eq_bracket (x y : StructLie L K) : ⁅x, y⁆ = (monoElt L K x y : StructLie L K) := rfl

theorem trace_mulVecLin (M : SquareMatrix n K) : LinearMap.trace K (Fin n → K) M.mulVecLin = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem killingForm_eq_trace3 (x y : StructLie L K) :
    killingForm K (StructLie L K) x y = (ad L K x * ad L K y).trace := by
  rw [killingForm_apply_apply, ← trace_mulVecLin, Matrix.mulVecLin_mul]
  rfl

theorem trace_structConst_mul (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast).trace = (((L.c i * L.c j).trace : ℤ) : K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem killingMatrix_det_ne_zero5 (hp : (periodPoints2 L).Nonempty) : (killingMatrix2 L K).det ≠ 0 := by
  obtain ⟨J, hJSpec⟩ := hp
  let traceGram : SquareMatrix n ℤ := Matrix.of fun i j => (L.c i * L.c j).trace
  have hk : ∀ (R : Type) [CommRing R], killingMatrix2 L R = (Int.castRingHom R).mapMatrix traceGram := by
    intro R _; ext i j; simp [killingMatrix2, traceGram]
  have h1 := hJSpec.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul, hk ℝ, ← RingHom.map_det] at h1
  have hGramDetNe : traceGram.det ≠ 0 := by
    intro h0; apply h1; simp [h0]
  rw [hk K, ← RingHom.map_det, eq_intCast]
  exact_mod_cast hGramDetNe

theorem isKilling_of_periods (hp : (periodPoints2 L).Nonempty) : LieAlgebra.IsKilling K (StructLie L K) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_⟩
  rw [LieIdeal.mem_killingCompl] at hx
  have hWitness : killingMatrix2 L K *ᵥ x = 0 := by
    ext i
    have := hx (show StructLie L K from Pi.single i 1) (LieSubmodule.mem_top _)
    erw [killingForm_eq_trace3, ad_mul_ad, Matrix.trace_sum] at this
    simp only [Matrix.trace_sum, Matrix.trace_smul, trace_structConst_mul, Pi.single_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, killingMatrix2, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp [ite_mul, Finset.sum_ite_eq', mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (killingMatrix_det_ne_zero5 L K hp) hWitness
end StructLie

def toVec3 {n : ℕ} {L : LieLattice2 n} {K : Type} (y : StructLie L K) : Vec2 n K := y

def toVecLinear {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K] : StructLie L K →ₗ[K] Vec2 n K where
  toFun := toVec3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toVec_zero {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] : toVec3 (0 : StructLie L K) = 0 := rfl
section PrimePowers
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_apply_of_eigen {f : Module.End K V} {μ : K} {v : V} (hWitness : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hWitness, h0⟩)

theorem eigenvalue_mem_minpoly_roots [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (hWitness : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hWitness, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem eigen_induction {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (hAdd2 : ∀ a b, P a → P b → P (a + b)) (hEigen5 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) hEigen5 h0 hAdd2
end PrimePowers


section LieIdeals
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def eigenvalueSet (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def lagrangeProjector (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (eigenvalueSet f) id μ

theorem lagrangeProjector_eval_self (f : Module.End K V) {μ : K} (hμ : μ ∈ eigenvalueSet f) : (lagrangeProjector f μ).eval μ = 1 := by
  show (Lagrange.basis (eigenvalueSet f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := eigenvalueSet f) (Set.injOn_id _) hμ

theorem lagrangeProjector_eval_other (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ eigenvalueSet f) :
    (lagrangeProjector f μ).eval ν = 0 := by
  show (Lagrange.basis (eigenvalueSet f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := eigenvalueSet f) h hν

theorem sum_lagrangeProjector {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ eigenvalueSet f, aeval f (lagrangeProjector f μ) v := by
  refine eigen_induction hD (P := fun v => v = ∑ μ ∈ eigenvalueSet f, aeval f (lagrangeProjector f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_apply_of_eigen hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ eigenvalueSet f := eigenvalue_mem_minpoly_roots hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [lagrangeProjector_eval_other f hμ hν, zero_smul])
      (fun h => absurd hν h), lagrangeProjector_eval_self f hν, one_smul]

theorem lagrangeProjector_mem_eigenspace {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (lagrangeProjector f μ) v ∈ f.eigenspace μ := by
  refine eigen_induction hD (P := fun v => aeval f (lagrangeProjector f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_apply_of_eigen hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [lagrangeProjector_eval_other f hμν (eigenvalue_mem_minpoly_roots hw h0), zero_smul]; exact zero_mem _

theorem aeval_mem_of_invariant {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem exists_nonintegral_eigen_component {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ eigenvalueSet f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (lagrangeProjector f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [sum_lagrangeProjector hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (lagrangeProjector_mem_eigenspace hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end LieIdeals


section RootSpaces2
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (StructLie L K)] (H : LieSubalgebra K (StructLie L K)) [H.IsCartanSubalgebra]

theorem ad_rootSpace_eq_smul (z : H) {χ : H → K} {y : StructLie L K} (hy : y ∈ rootSpace H χ) :
    ad L K (toVec3 (z : StructLie L K)) *ᵥ toVec3 y = χ z • toVec3 y := by
  have := lie_eq_smul_of_mem_rootSpace hy z
  rw [LieSubalgebra.coe_bracket_of_module] at this
  exact congrArg toVec3 this

theorem iSup_rootSpace_eq_top : ⨆ χ : Weight K H (StructLie L K), (rootSpace H χ).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]

theorem rootSpace_induction {P : StructLie L K → Prop} (h0 : P 0) (hAdd2 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (StructLie L K)), ∀ y ∈ rootSpace H χ, P y) (v : StructLie L K) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [iSup_rootSpace_eq_top H]; exact Submodule.mem_top)
    (fun χ y hy => hm χ y hy) h0 hAdd2

theorem rootSpace_induction_vec {P : Vec2 n K → Prop} (h0 : P 0) (hAdd2 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (StructLie L K)), ∀ y ∈ rootSpace H χ, P (toVec3 y)) (v : Vec2 n K) : P v :=
  rootSpace_induction H (P := fun y => P (toVec3 y)) h0 hAdd2 hm v

theorem integral_weights_full_eigenspan (z : H) (hz : ∀ χ : Weight K H (StructLie L K), ∃ k : ℤ, χ z = k) :
    integerAdjointEigenspaceSum L (toVec3 (z : StructLie L K)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine rootSpace_induction_vec H (P := fun v => v ∈ integerAdjointEigenspaceSum L (toVec3 (z : StructLie L K))) (zero_mem _)
    (fun a b ha hb => add_mem ha hb) ?_ v
  intro χ y hy
  obtain ⟨k, hk⟩ := hz χ
  have : toVec3 y ∈ wt L (toVec3 (z : StructLie L K)) k := by
    show toVec3 y ∈ Module.End.eigenspace (ad L K (toVec3 (z : StructLie L K))).mulVecLin (k : K)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ad_rootSpace_eq_smul H z hy, hk]
  exact (le_iSup (fun i : ℤ => wt L (toVec3 (z : StructLie L K)) i) k) this

variable {H} in
theorem rootSpace_mem_ideal {I : centralizerSet n K} (hI : lieNormalizer L I = ⊤) {χ : Weight K H (StructLie L K)} {a : H}
    (ha : toVec3 (a : StructLie L K) ∈ I) (hχ : χ a ≠ 0) : ∀ y ∈ rootSpace H χ, toVec3 y ∈ I := by
  intro y hy
  have hy' : ad L K (toVec3 (a : StructLie L K)) *ᵥ toVec3 y ∈ I := by
    have hyMemTop : toVec3 y ∈ lieNormalizer L I := by rw [hI]; exact Submodule.mem_top
    simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hyMemTop
    exact hyMemTop _ ha
  rw [ad_rootSpace_eq_smul H a hy] at hy'
  have := I.smul_mem (χ a)⁻¹ hy'
  rwa [smul_smul, inv_mul_cancel₀ hχ, one_smul] at this

def idealRoots (I : centralizerSet n K) : Finset (Weight K H (StructLie L K)) :=
  Finset.univ.filter fun α => α.IsNonZero ∧ ∀ y ∈ rootSpace H α, toVec3 y ∈ I

variable {H} in
theorem coroot_mem_ideal {I : centralizerSet n K} (hI : lieNormalizer L I = ⊤) {α : Weight K H (StructLie L K)} (hα : α ∈ idealRoots H I) :
    toVec3 ((coroot α : H) : StructLie L K) ∈ I := by
  have hm := (mem_corootSpace (α : H → K) (x := coroot α)).mp (coroot_mem_corootSpace α)
  have := (Submodule.span_le (p := I.comap (toVecLinear L K))).mpr ?_ hm
  · exact this
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyI := (Finset.mem_filter.mp hα).2.2 y hy
  have hzMemTop : toVec3 z ∈ lieNormalizer L I := by rw [hI]; exact Submodule.mem_top
  simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hzMemTop
  exact hzMemTop _ hyI

def rootIndex3 (α : Weight K H (StructLie L K)) : ℕ := (Fintype.equivFin (Weight K H (StructLie L K)) α : ℕ)

theorem rootIndex_injective : Function.Injective (rootIndex3 H) := fun a b h =>
  (Fintype.equivFin _).injective (Fin.ext h)

def chainCoeff (α χ : Weight K H (StructLie L K)) : ℤ := chainBotCoeff α χ - chainTopCoeff α χ

theorem apply_coroot_eq_chainCoeff (α χ : Weight K H (StructLie L K)) : χ (coroot α) = (chainCoeff H α χ : K) := by
  rw [apply_coroot_eq_cast, chainCoeff]

def rootTestPoly (I : centralizerSet n K) (χ : Weight K H (StructLie L K)) : ℤ[X] :=
  ∑ α ∈ idealRoots H I, Polynomial.C (chainCoeff H α χ) * Polynomial.X ^ rootIndex3 H α

variable {H} in
theorem rootTestPoly_ne_zero {I : centralizerSet n K} {χ : Weight K H (StructLie L K)} (hχ : χ ∈ idealRoots H I) : rootTestPoly H I χ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => p.coeff (rootIndex3 H χ)) h0
  simp only [rootTestPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single χ (fun α _ hα => if_neg (fun h => hα (rootIndex_injective H h).symm))
    (fun h => absurd hχ h), if_pos rfl] at hc
  have h2 : χ (coroot χ) = 2 := root_apply_coroot (Finset.mem_filter.mp hχ).2.1
  rw [apply_coroot_eq_chainCoeff, hc] at h2
  norm_num at h2

theorem exists_regular_parameter (I : centralizerSet n K) : ∃ t : ℕ, ∀ χ ∈ idealRoots H I, (rootTestPoly H I χ).eval (t : ℤ) ≠ 0 := by
  have hQ : (∏ χ ∈ idealRoots H I, rootTestPoly H I χ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ hχ => rootTestPoly_ne_zero hχ
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : ℤ)) Nat.cast_injective fun t => ?_
  obtain ⟨χ, hχ, h0⟩ := h t
  show Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hχ h0

def corootCombo (I : centralizerSet n K) (t : ℕ) : H := ∑ α ∈ idealRoots H I, ((t : K) ^ rootIndex3 H α) • coroot α

theorem weight_corootCombo (I : centralizerSet n K) (t : ℕ) (χ : Weight K H (StructLie L K)) :
    χ (corootCombo H I t) = (((rootTestPoly H I χ).eval (t : ℤ) : ℤ) : K) := by
  rw [← Weight.toLinear_apply, corootCombo, map_sum]
  simp only [map_smul, Weight.toLinear_apply, apply_coroot_eq_chainCoeff, smul_eq_mul, rootTestPoly, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by ring

variable {H} in
theorem corootCombo_mem_ideal {I : centralizerSet n K} (hI : lieNormalizer L I = ⊤) (t : ℕ) : toVec3 ((corootCombo H I t : H) : StructLie L K) ∈ I := by
  have : ((corootCombo H I t : H) : StructLie L K) =
      ∑ α ∈ idealRoots H I, ((t : K) ^ rootIndex3 H α) • ((coroot α : H) : StructLie L K) := by
    simp [corootCombo]
  show ((corootCombo H I t : H) : StructLie L K) ∈ I.comap (toVecLinear L K)
  rw [this]
  exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (coroot_mem_ideal hI hα)
end RootSpaces2

section CartanDecomposition
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (StructLie L K)] {H : LieSubalgebra K (StructLie L K)} [H.IsCartanSubalgebra]

def corootComboAd (H : LieSubalgebra K (StructLie L K)) [H.IsCartanSubalgebra] (I : centralizerSet n K) (t : ℕ) : Module.End K (Vec2 n K) :=
  (ad L K (toVec3 ((corootCombo H I t : H) : StructLie L K))).mulVecLin

theorem weight_coroot_outside_eq_zero {I : centralizerSet n K} (hI : lieNormalizer L I = ⊤) {χ β : Weight K H (StructLie L K)} (hχ : χ ∈ idealRoots H I)
    (hβ : β.IsNonZero) (hBetaNotMem2 : β ∉ idealRoots H I) : χ (coroot β) = 0 := by
  have h1 : β (coroot χ) = 0 := by
    by_contra h
    exact hBetaNotMem2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, rootSpace_mem_ideal hI (coroot_mem_ideal hI hχ) h⟩)
  have h2 := LieModule.traceForm_comm K H (StructLie L K) (coroot χ) (coroot β)
  rw [traceForm_coroot, traceForm_coroot, h1] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero] at h2
  have hInvNe := inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.mp hχ).2.1)
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (mul_eq_zero.mp h).resolve_left hInvNe

theorem zero_weight_apply {χ : Weight K H (StructLie L K)} (h : ¬ χ.IsNonZero) (a : H) : χ a = 0 := by
  have h' : χ.IsZero := by simpa [Weight.IsNonZero] using h
  exact congrFun h' a

theorem cartan_mem_ideal_span_coroots {I : centralizerSet n K} (hI : lieNormalizer L I = ⊤) (y : H) (hy : toVec3 (y : StructLie L K) ∈ I) :
    toVec3 (y : StructLie L K) ∈ Submodule.span K
      (((idealRoots H I).image fun α => toVec3 ((coroot α : H) : StructLie L K)) : Set (Vec2 n K)) := by
  let ι : H →ₗ[K] Vec2 n K := (toVecLinear L K).comp (H.incl : H →ₗ[K] StructLie L K)
  have hι : ∀ z : H, ι z = toVec3 (z : StructLie L K) := fun _ => rfl
  have htop : ⨆ α : Weight K H (StructLie L K), ⨆ (_ : α.IsNonZero), (K ∙ coroot α) = (⊤ : Submodule K H) := by
    have := congrArg LieSubmodule.toSubmodule (biSup_corootSpace_eq_top (K := K) (H := H) (L := StructLie L K))
    simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule,
      coe_corootSpace_eq_span_singleton] using this
  let corootSpanIn : Submodule K H := Submodule.span K ((fun α => coroot α) '' ((idealRoots H I : Finset _) : Set (Weight K H (StructLie L K))))
  let corootSpanOut : Submodule K H := Submodule.span K ((fun α => coroot α) '' {β : Weight K H (StructLie L K) | β.IsNonZero ∧ β ∉ idealRoots H I})
  have hle : (⊤ : Submodule K H) ≤ corootSpanIn ⊔ corootSpanOut := by
    rw [← htop]
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases hAlphaMem12 : α ∈ idealRoots H I
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, hAlphaMem12, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, ⟨hα, hAlphaMem12⟩, rfl⟩)
  obtain ⟨y1, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top : y ∈ ⊤))
  have hSpanLeComap : corootSpanIn ≤ I.comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact coroot_mem_ideal hI (Finset.mem_coe.mp hα)
  have hYTwoMem : ι y2 ∈ I := by
    have : y2 = y - y1 := by rw [← hsum]; abel
    rw [this, map_sub]
    exact sub_mem hy (hSpanLeComap hy1)
  have hz : ∀ χ : Weight K H (StructLie L K), χ y2 = 0 := by
    intro χ
    by_cases hChiNonZero : χ.IsNonZero
    · by_cases hChiMem2 : χ ∈ idealRoots H I
      · have hSpanLeKer : corootSpanOut ≤ LinearMap.ker (Weight.toLinear K H (StructLie L K) χ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨β, ⟨hβ, hBetaNotMem2⟩, rfl⟩
          show Weight.toLinear K H (StructLie L K) χ (coroot β) = 0
          rw [Weight.toLinear_apply]
          exact weight_coroot_outside_eq_zero hI hChiMem2 hβ hBetaNotMem2
        have := hSpanLeKer hy2
        rwa [LinearMap.mem_ker, Weight.toLinear_apply] at this
      · by_contra h
        exact hChiMem2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hChiNonZero, rootSpace_mem_ideal hI hYTwoMem h⟩)
    · exact zero_weight_apply hChiNonZero y2
  have hy2Zero : y2 = 0 := by
    have hm : y2 ∈ ⨅ χ : Weight K H (StructLie L K), χ.ker := by
      refine Submodule.mem_iInf _ |>.mpr fun χ => ?_
      simp only [Weight.ker, LinearMap.mem_ker, Weight.toLinear_apply]
      exact hz χ
    rw [iInf_ker_weight_eq_bot] at hm
    exact (Submodule.mem_bot K).mp hm
  have hyEq : y = y1 := by rw [← hsum, hy2Zero, add_zero]
  have hSpanLeImage : corootSpanIn ≤ (Submodule.span K
      (((idealRoots H I).image fun α => toVec3 ((coroot α : H) : StructLie L K)) : Set (Vec2 n K))).comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hα)))
  rw [← hι, hyEq]
  exact hSpanLeImage hy1

theorem coroot_ad_kernel_projection {I : centralizerSet n K} (hI : lieNormalizer L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ idealRoots H I, χ (corootCombo H I t) ≠ 0)
    {α : Weight K H (StructLie L K)} (hα : α ∈ idealRoots H I) (v : Vec2 n K) :
    ad L K (toVec3 ((coroot α : H) : StructLie L K)) *ᵥ aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) v = 0 := by
  refine rootSpace_induction_vec H (P := fun v => ad L K (toVec3 ((coroot α : H) : StructLie L K)) *ᵥ
      aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) v = 0) (by simp)
    (fun a b ha hb => by rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]) ?_ v
  intro χ y hy
  have hEigenMem : toVec3 y ∈ (corootComboAd H I t).eigenspace (χ (corootCombo H I t)) := by
    rw [Module.End.mem_eigenspace_iff, corootComboAd, Matrix.mulVecLin_apply, ad_rootSpace_eq_smul H _ hy]
  show ad L K (toVec3 ((coroot α : H) : StructLie L K)) *ᵥ aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) (toVec3 y) = 0
  rw [aeval_apply_of_eigen hEigenMem]
  by_cases hy0 : toVec3 y = 0
  · rw [hy0, smul_zero, Matrix.mulVec_zero]
  have hS := eigenvalue_mem_minpoly_roots hEigenMem hy0
  by_cases hChiZero : χ (corootCombo H I t) = 0
  · have hChiCoroot : χ (coroot α) = 0 := by
      by_cases hChiNonZero : χ.IsNonZero
      · by_contra h
        exact hreg χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hChiNonZero, rootSpace_mem_ideal hI (coroot_mem_ideal hI hα) h⟩) hChiZero
      · exact zero_weight_apply hChiNonZero _
    rw [Matrix.mulVec_smul, ad_rootSpace_eq_smul H _ hy, hChiCoroot, zero_smul, smul_zero]
  · rw [lagrangeProjector_eval_other _ (Ne.symm hChiZero) hS, zero_smul, Matrix.mulVec_zero]

theorem kernel_projection_mem_coroot_span {I : centralizerSet n K} (hI : lieNormalizer L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ idealRoots H I, χ (corootCombo H I t) ≠ 0)
    (v : Vec2 n K) (hWitness : v ∈ I) :
    aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) v ∈ Submodule.span K
      (((idealRoots H I).image fun α => toVec3 ((coroot α : H) : StructLie L K)) : Set (Vec2 n K)) := by
  set S := Submodule.span K
      (((idealRoots H I).image fun α => toVec3 ((coroot α : H) : StructLie L K)) : Set (Vec2 n K)) with hS4
  have hnorm : ∀ m x : StructLie L K, toVec3 m ∈ I → toVec3 ⁅m, x⁆ ∈ I := by
    intro m x hm
    have hxn : toVec3 x ∈ lieNormalizer L I := by rw [hI]; exact Submodule.mem_top
    simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hxn
    exact hxn _ hm
  let I' : LieIdeal K (StructLie L K) :=
    { toSubmodule := I.comap (toVecLinear L K)
      lie_mem := fun {x m} hm => by
        show toVec3 ⁅x, m⁆ ∈ I
        rw [← lie_skew]
        exact I.neg_mem (hnorm m x hm) }
  have hLieIdealDecomp := lieIdeal_eq_inf_cartan_sup_biSup_rootSpace (H := H) I'
  have hv' : (show StructLie L K from v) ∈ (I'.restr H).toSubmodule := hWitness
  rw [hLieIdealDecomp, LieSubmodule.sup_toSubmodule] at hv'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
  rw [LieSubmodule.inf_toSubmodule] at hy
  have hVSum : v = toVec3 (y + z) := hyz.symm
  change v = toVec3 y + toVec3 z at hVSum
  rw [hVSum, map_add]
  refine add_mem ?_ ?_
  ·
    have hyI : toVec3 y ∈ I := (Submodule.mem_inf.mp hy).1
    have hyMemH : y ∈ H := (Submodule.mem_inf.mp hy).2
    have hApplyZero2 : corootComboAd H I t (toVec3 y) = 0 := by
      have h0 : ⁅(corootCombo H I t : H), (⟨y, hyMemH⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have := congrArg (fun w : H => toVec3 (w : StructLie L K)) h0
      simp only [LieSubalgebra.coe_bracket] at this
      exact this
    have hEigenMem : toVec3 y ∈ (corootComboAd H I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hApplyZero2
    rw [aeval_apply_of_eigen hEigenMem]
    by_cases hy0 : toVec3 y = 0
    · rw [hy0, smul_zero]; exact zero_mem _
    rw [lagrangeProjector_eval_self _ (eigenvalue_mem_minpoly_roots hEigenMem hy0), one_smul]
    exact cartan_mem_ideal_span_coroots hI ⟨y, hyMemH⟩ hyI
  ·
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) (toVec3 z) ∈ S)
      hz (fun α z hz => ?_) (by rw [toVec_zero, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) (toVec3 a + toVec3 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) (toVec3 z) ∈ S)
      hz (fun hle z hz => ?_) (by rw [toVec_zero, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (corootComboAd H I t) (lagrangeProjector (corootComboAd H I t) 0) (toVec3 a + toVec3 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    have hRootMem3 : α.val ∈ idealRoots H I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, LieSubalgebra.isNonZero_coe_root α, fun y hy => hle hy⟩
    have hEigenMem : toVec3 z ∈ (corootComboAd H I t).eigenspace (α.val (corootCombo H I t)) := by
      rw [Module.End.mem_eigenspace_iff, corootComboAd, Matrix.mulVecLin_apply, ad_rootSpace_eq_smul H _ hz]
    rw [aeval_apply_of_eigen hEigenMem]
    by_cases hProjZero3 : toVec3 z = 0
    · rw [hProjZero3, smul_zero]; exact zero_mem _
    rw [lagrangeProjector_eval_other _ (Ne.symm (hreg _ hRootMem3)) (eigenvalue_mem_minpoly_roots hEigenMem hProjZero3), zero_smul]
    exact zero_mem _
theorem ideals_have_regular_spanning_set : IdealsHaveRegularSpanningSet := by
  intro n L K _ _ _ I instLie hI
  haveI := isKilling_of_periods L K instLie
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := StructLie L K)
  haveI : (LieSubalgebra.engel K x0).IsCartanSubalgebra := hx0
  have hCombinedTop : lieNormalizer L I = ⊤ := hI.1.2
  obtain ⟨t, ht⟩ := exists_regular_parameter (LieSubalgebra.engel K x0) I
  have hreg : ∀ χ ∈ idealRoots (LieSubalgebra.engel K x0) I, χ (corootCombo (LieSubalgebra.engel K x0) I t) ≠ 0 :=
    fun χ hχ => by rw [weight_corootCombo]; exact_mod_cast ht χ hχ
  have hEngelAux := integral_weights_full_eigenspan (LieSubalgebra.engel K x0) _ fun χ => ⟨_, weight_corootCombo (LieSubalgebra.engel K x0) I t χ⟩
  have hP0 : ∀ b, monoElt L K (toVec3 ((corootCombo (LieSubalgebra.engel K x0) I t : LieSubalgebra.engel K x0) : StructLie L K)) b = 0 →
      aeval (corootComboAd (LieSubalgebra.engel K x0) I t) (lagrangeProjector (corootComboAd (LieSubalgebra.engel K x0) I t) 0) b = b := by
    intro b hb
    have hbe : b ∈ (corootComboAd (LieSubalgebra.engel K x0) I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hb
    rw [aeval_apply_of_eigen hbe]
    by_cases h0 : b = 0
    · simp [h0]
    rw [lagrangeProjector_eval_self _ (eigenvalue_mem_minpoly_roots hbe h0), one_smul]
  refine ⟨_, corootCombo_mem_ideal hCombinedTop t, hEngelAux, (idealRoots (LieSubalgebra.engel K x0) I).image fun α =>
    toVec3 ((LieAlgebra.IsKilling.coroot α : LieSubalgebra.engel K x0) : StructLie L K), ?_, ?_⟩
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨coroot_mem_ideal hCombinedTop hα, integral_weights_full_eigenspan _ _ fun χ => ⟨_, apply_coroot_eq_chainCoeff _ α χ⟩, fun b hb => ?_⟩
    rw [← hP0 b hb]
    exact coroot_ad_kernel_projection hCombinedTop t hreg hα b
  · intro b hb hApplyZero2
    rw [← hP0 b hApplyZero2]
    exact kernel_projection_mem_coroot_span hCombinedTop t hreg b hb
end CartanDecomposition

end PureShimura2.E7
