/- Reading edition
Repeats structure-constant bracket identities and Lagrange eigenprojector tools, adds
rational functional and root-of-unity lemmas, and proves that ideals with suitable
separable elements admit finite-order automorphism twists fixing kernels.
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

theorem ad_map_add (x y : Vec2 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_map_smul (c : K) (x : Vec2 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_map_zero : ad L K (0 : Vec2 n K) = 0 := by simp [ad]

theorem structConst_comm_eq (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem bracket_coord (x y : Vec2 n K) (k : Fin n) :
    monoElt L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [monoElt, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_mul_ad_expand2 (x y : Vec2 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem smul_matrix_mulVec (c : K) (M : SquareMatrix n K) (v : Vec2 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem ad_of_bracket (x y : Vec2 n K) :
    ad L K (monoElt L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (monoElt L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, bracket_coord, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := ad_mul_ad_expand2 L x y
  have hAdMulExpand : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [ad_mul_ad_expand2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, hAdMulExpand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, structConst_comm_eq]

theorem ad_derivation_bracket (x y v : Vec2 n K) :
    ad L K x *ᵥ monoElt L K y v = monoElt L K (ad L K x *ᵥ y) v + monoElt L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (ad_of_bracket L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [monoElt] at h ⊢
  rw [h]; abel

theorem bracket_eigen_add (x y v : Vec2 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (hWitness : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ monoElt L K y v = (a + b) • monoElt L K y v := by
  rw [ad_derivation_bracket, hy, hWitness]
  simp only [monoElt, ad_map_smul, smul_matrix_mulVec, Matrix.mulVec_smul, add_smul]

theorem bracket_add_l (y y' v : Vec2 n K) : monoElt L K (y + y') v = monoElt L K y v + monoElt L K y' v := by
  simp [monoElt, ad_map_add, Matrix.add_mulVec]

theorem bracket_add_r (y v v' : Vec2 n K) : monoElt L K y (v + v') = monoElt L K y v + monoElt L K y v' := by
  simp [monoElt, Matrix.mulVec_add]

theorem bracket_smul_l (c : K) (y v : Vec2 n K) : monoElt L K (c • y) v = c • monoElt L K y v := by
  simp [monoElt, ad_map_smul, smul_matrix_mulVec]

theorem bracket_smul_r (c : K) (y v : Vec2 n K) : monoElt L K y (c • v) = c • monoElt L K y v := by
  simp [monoElt, Matrix.mulVec_smul]

theorem bracket_zero_l (v : Vec2 n K) : monoElt L K 0 v = 0 := by simp [monoElt, ad_map_zero]
theorem bracket_zero_r (v : Vec2 n K) : monoElt L K v 0 = 0 := by simp [monoElt]

theorem bracket_sub_l (y y' v : Vec2 n K) : monoElt L K (y - y') v = monoElt L K y v - monoElt L K y' v := by
  have := bracket_add_l L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem bracket_sub_r (y v v' : Vec2 n K) : monoElt L K y (v - v') = monoElt L K y v - monoElt L K y v' := by
  simp [monoElt, Matrix.mulVec_sub]

theorem bracket_jacobi_left (c c' b : Vec2 n K) :
    monoElt L K (monoElt L K c c') b = monoElt L K c (monoElt L K c' b) - monoElt L K c' (monoElt L K c b) := by
  have h := ad_of_bracket L c c'
  simp only [monoElt] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end LieWeights

section Internal
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_eigen_apply {f : Module.End K V} {μ : K} {v : V} (hWitness : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hWitness, h0⟩)

theorem eigen_mem_minpoly_roots [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (hWitness : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hWitness, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem eigenspace_induction {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (hAdd2 : ∀ a b, P a → P b → P (a + b)) (hEigen5 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) hEigen5 h0 hAdd2
end Internal

theorem aeval_matrix_mulVec {n : ℕ} {K : Type} [Field K] (M : SquareMatrix n K) (p : K[X]) (v : Vec2 n K) :
    aeval M p *ᵥ v = aeval M.mulVecLin p v := by
  have h : (Matrix.toLinAlgEquiv' M : Module.End K (Vec2 n K)) = M.mulVecLin :=
    LinearMap.ext fun w => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← h, Polynomial.aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]


section Lemmas4
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def minpolyRoots (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def eigenProjectorPoly (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (minpolyRoots f) id μ

theorem eigenProjectorPoly_eval_self (f : Module.End K V) {μ : K} (hμ : μ ∈ minpolyRoots f) : (eigenProjectorPoly f μ).eval μ = 1 := by
  show (Lagrange.basis (minpolyRoots f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := minpolyRoots f) (Set.injOn_id _) hμ

theorem eigenProjectorPoly_eval_ne (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ minpolyRoots f) :
    (eigenProjectorPoly f μ).eval ν = 0 := by
  show (Lagrange.basis (minpolyRoots f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := minpolyRoots f) h hν

theorem eq_sum_eigenProjectors {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ minpolyRoots f, aeval f (eigenProjectorPoly f μ) v := by
  refine eigenspace_induction hD (P := fun v => v = ∑ μ ∈ minpolyRoots f, aeval f (eigenProjectorPoly f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_eigen_apply hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ minpolyRoots f := eigen_mem_minpoly_roots hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [eigenProjectorPoly_eval_ne f hμ hν, zero_smul])
      (fun h => absurd hν h), eigenProjectorPoly_eval_self f hν, one_smul]

theorem eigenProjector_mem {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (eigenProjectorPoly f μ) v ∈ f.eigenspace μ := by
  refine eigenspace_induction hD (P := fun v => aeval f (eigenProjectorPoly f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_eigen_apply hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [eigenProjectorPoly_eval_ne f hμν (eigen_mem_minpoly_roots hw h0), zero_smul]; exact zero_mem _

theorem aeval_preserves_invariant {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem exists_nonintegral_projection {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ minpolyRoots f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (eigenProjectorPoly f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [eq_sum_eigenProjectors hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (eigenProjector_mem hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end Lemmas4

theorem half_ne_int (i : ℤ) : (1 / 2 : ℚ) ≠ i := by
  intro h
  have h2 : ((1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem exists_rat_functional_nonint {K : Type} [Field K] [CharZero K] (μ : K) (hμ : ∀ i : ℤ, μ ≠ i) :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ i : ℤ, φ μ ≠ i := by
  obtain ⟨dualFun, hDualOne⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  by_cases hq : ∃ q : ℚ, (q : K) = μ
  · obtain ⟨q, rfl⟩ := hq
    refine ⟨dualFun, hDualOne, fun i hi => ?_⟩
    have hDualRat : dualFun (q : K) = q := by
      rw [← Rat.smul_one_eq_cast, map_smul, hDualOne, smul_eq_mul, mul_one]
    rw [hDualRat] at hi
    exact hμ i (by rw [hi]; push_cast; rfl)
  · have hMuNotMem : μ ∉ Submodule.span ℚ {(1 : K)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact hq ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨ψ, hPsi7, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hMuNotMem inferInstance
    have hPsiOne : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : K)}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hψ] at this; exact (Submodule.mem_bot ℚ).mp this
    refine ⟨dualFun + ((1 / 2 - dualFun μ) / ψ μ) • ψ, ?_, fun i => ?_⟩
    · simp [hDualOne, hPsiOne]
    · have : (dualFun + ((1 / 2 - dualFun μ) / ψ μ) • ψ) μ = 1 / 2 := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]; exact half_ne_int i

theorem exists_primitive_root {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ} (hN : 0 < N) :
    ∃ ζ : K, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic N K) (degree_cyclotomic_pos N K hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem clear_denominators_functional {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (S : Finset K) :
    0 < ∏ μ ∈ S, (φ μ).den ∧ ∀ μ ∈ S, ((⌊((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ⌋ : ℤ) : ℚ) =
      ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ := by
  refine ⟨Finset.prod_pos fun μ _ => (φ μ).den_pos, fun μ hμ => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun ν => (φ ν).den) hμ
  have : ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ = ((m * (φ μ).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((φ μ).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((φ μ).den : ℚ), Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

section IdealLattice
attribute [local instance] Classical.propDecidable

theorem mem_eigenspace_mulVecLin_iff {n : ℕ} {K : Type} [Field K] (M : SquareMatrix n K) (μ : K) (v : Vec2 n K) :
    v ∈ Module.End.eigenspace M.mulVecLin μ ↔ M *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem matrix_eq_of_mulVec {n : ℕ} {K : Type} [Field K] {A B : SquareMatrix n K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h _

theorem ideals_have_finite_order_twist : IdealsHaveFiniteOrderTwist := by
  intro n L K _ _ _ I hIdeal6 hI A x hxI hsep hadj hnot
  set M := ad L K x with hM
  set f : Module.End K (Vec2 n K) := M.mulVecLin with hf
  have hsA : Module.End.IsSemisimple (A.mulVecLin : Module.End K (Vec2 n K)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      (LinearMap.ext fun v => by rw [← aeval_matrix_mulVec, minpoly.aeval]; simp)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj
  obtain ⟨q, hqEval⟩ := hadj
  have hq : aeval A q = M := hqEval
  have hfq : f = aeval A.mulVecLin q :=
    LinearMap.ext fun v => by rw [← aeval_matrix_mulVec, hq, hf, Matrix.mulVecLin_apply]
  have hD : ⨆ μ, f.eigenspace μ = ⊤ := by
    rw [hfq]; exact (hsA.aeval q).iSup_eigenspace_eq_top
  have hIf : ∀ w ∈ I, f w ∈ I := by
    intro w hw
    have hw' : w ∈ lieNormalizer L I := by rw [hI.1.2]; exact Submodule.mem_top
    simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap] at hw'
    exact hw' x hxI
  obtain ⟨w, hwI, hNotMemSup⟩ := SetLike.not_le_iff_exists.mp hnot
  have hNotEigen : w ∉ ⨆ i : ℤ, f.eigenspace (i : K) := hNotMemSup
  obtain ⟨eigenVal, hEigenProp, hEigenAux, hw0⟩ := exists_nonintegral_projection hD hNotEigen
  set projVec := aeval f (eigenProjectorPoly f eigenVal) w with hBaseEq5
  have hMemI : projVec ∈ I := aeval_preserves_invariant I hIf _ w hwI
  have hInEigen : projVec ∈ f.eigenspace eigenVal := eigenProjector_mem hD eigenVal w
  obtain ⟨φ, hφ1, hPhiSpec8⟩ := exists_rat_functional_nonint eigenVal hEigenAux
  obtain ⟨nonzeroElt, hNe⟩ := clear_denominators_functional φ (minpolyRoots f)
  set N := ∏ μ ∈ minpolyRoots f, (φ μ).den with hN
  obtain ⟨ζ, hζ⟩ := exists_primitive_root (K := K) nonzeroElt
  have hZetaNeZero : ζ ≠ 0 := hζ.ne_zero nonzeroElt.ne'
  let e : K → ℤ := fun μ => ⌊(N : ℚ) * φ μ⌋
  let c : K → K := fun μ => ζ ^ (e μ)
  have he : ∀ μ ∈ minpolyRoots f, ((e μ : ℤ) : ℚ) = N * φ μ := hNe
  have int_shift_mem_domain : ∀ μ ν, μ ∈ minpolyRoots f → ν ∈ minpolyRoots f → μ + ν ∈ minpolyRoots f → c (μ + ν) = c μ * c ν := by
    intro μ ν hμ hν hμν
    have : e (μ + ν) = e μ + e ν := by
      have h1 := he _ hμν; have h2 := he _ hμ; have h3 := he _ hν
      rw [map_add, mul_add, ← h2, ← h3] at h1
      exact_mod_cast h1
    simp only [c, this, zpow_add₀ hZetaNeZero]
  have hPowOne2 : ∀ μ ∈ minpolyRoots f, c μ ^ N = 1 := by
    intro μ _
    simp only [c]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have hIntOne2 : ∀ i : ℤ, ((i : K)) ∈ minpolyRoots f → c i = 1 := by
    intro i hi
    have hPhiInt : φ (i : K) = i := by
      have : (i : K) = (i : ℚ) • (1 : K) := by rw [Rat.smul_one_eq_cast, Rat.cast_intCast]
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    have : e i = N * i := by
      have h1 := he _ hi
      rw [hPhiInt] at h1
      exact_mod_cast h1
    simp only [c, this]
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have hcNeOne : c eigenVal ≠ 1 := by
    intro h1
    rw [hζ.zpow_eq_one_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    apply hPhiSpec8 k
    have h2 := he _ hEigenProp
    rw [hk] at h2
    push_cast at h2
    have hNNeZero : (N : ℚ) ≠ 0 := by exact_mod_cast nonzeroElt.ne'
    exact (mul_left_cancel₀ hNNeZero h2).symm
  let p : K[X] := ∑ μ ∈ minpolyRoots f, Polynomial.C (c μ) * eigenProjectorPoly f μ
  have hp : ∀ μ ∈ minpolyRoots f, p.eval μ = c μ := by
    intro μ hμ
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [eigenProjectorPoly_eval_ne f hν hμ, mul_zero])
      (fun h => absurd hμ h), eigenProjectorPoly_eval_self f hμ, mul_one]
  set T : SquareMatrix n K := aeval M p with hT
  have hTEigen : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = p.eval μ • v := by
    intro μ v hWitness
    rw [hT, aeval_matrix_mulVec]; exact aeval_eigen_apply hWitness p
  have hTPowN : T ^ N = 1 := by
    refine matrix_eq_of_mulVec fun v => ?_
    rw [Matrix.one_mulVec]
    refine eigenspace_induction hD (P := fun v => T ^ N *ᵥ v = v) (by simp) (fun a b ha hb => by
      rw [Matrix.mulVec_add, ha, hb]) (fun μ v hWitness => ?_) v
    rw [hT, ← map_pow, aeval_matrix_mulVec, aeval_eigen_apply hWitness, Polynomial.eval_pow]
    by_cases h0 : v = 0
    · simp [h0]
    rw [hp μ (eigen_mem_minpoly_roots hWitness h0), hPowOne2 μ (eigen_mem_minpoly_roots hWitness h0), one_smul]
  have hMulVec5 : ∀ y v, T *ᵥ monoElt L K y v = monoElt L K (T *ᵥ y) (T *ᵥ v) := by
    intro y
    refine eigenspace_induction hD (P := fun y => ∀ v, T *ᵥ monoElt L K y v = monoElt L K (T *ᵥ y) (T *ᵥ v))
      (fun v => by simp [bracket_zero_l]) (fun a b ha hb v => by
        rw [bracket_add_l, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, bracket_add_l]) ?_ y
    intro μ y hy v
    refine eigenspace_induction hD (P := fun v => T *ᵥ monoElt L K y v = monoElt L K (T *ᵥ y) (T *ᵥ v))
      (by simp [bracket_zero_r]) (fun a b ha hb => by
        rw [bracket_add_r, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, bracket_add_r]) ?_ v
    intro ν v hWitness
    have hMulEigen : monoElt L K y v ∈ f.eigenspace (μ + ν) := by
      rw [mem_eigenspace_mulVecLin_iff] at hy hWitness ⊢
      exact bracket_eigen_add L x y v μ ν hy hWitness
    rw [hTEigen _ _ hMulEigen, hTEigen _ _ hy, hTEigen _ _ hWitness, bracket_smul_l, bracket_smul_r, smul_smul]
    by_cases hNonneg6 : monoElt L K y v = 0
    · simp [hNonneg6]
    have hy0 : y ≠ 0 := fun h => hNonneg6 (by rw [h, bracket_zero_l])
    have hvNeZero : v ≠ 0 := fun h => hNonneg6 (by rw [h, bracket_zero_r])
    have hμ := eigen_mem_minpoly_roots hy hy0
    have hν := eigen_mem_minpoly_roots hWitness hvNeZero
    have hμν := eigen_mem_minpoly_roots hMulEigen hNonneg6
    rw [hp _ hμ, hp _ hν, hp _ hμν, int_shift_mem_domain μ ν hμ hν hμν, mul_comm]
  have hTUnit : IsUnit T := IsUnit.of_pow_eq_one hTPowN nonzeroElt.ne'
  have hTAut : isAutomorphismMatrix L T := by
    refine ⟨hTUnit, fun y => matrix_eq_of_mulVec fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hMulVec5 y v
  have hsplit : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = v ∨ ∃ u, v = T *ᵥ u - u := by
    intro μ v hWitness
    by_cases h1 : p.eval μ = 1
    · left; rw [hTEigen _ _ hWitness, h1, one_smul]
    · right
      refine ⟨(p.eval μ - 1)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, hTEigen _ _ hWitness, smul_smul, ← sub_smul]
      have : p.eval μ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [show (p.eval μ - 1)⁻¹ * p.eval μ - (p.eval μ - 1)⁻¹ = (p.eval μ - 1)⁻¹ * (p.eval μ - 1) by ring,
        inv_mul_cancel₀ this, one_smul]
  refine ⟨T, Polynomial.aeval_mem_adjoin_singleton K M, hTAut, isOfFinOrder_iff_pow_eq_one.mpr ⟨N, nonzeroElt, hTPowN⟩, ?_, ?_⟩
  · intro v hWitness
    refine Submodule.iSup_induction _ (motive := fun v => T *ᵥ v = v) hWitness (fun i v hWitness => ?_) (by simp)
      (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb])
    have hv' : v ∈ f.eigenspace (i : K) := hWitness
    rw [hTEigen _ _ hv']
    by_cases h0 : v = 0
    · simp [h0]
    have hi := eigen_mem_minpoly_roots hv' h0
    rw [hp _ hi, hIntOne2 i hi, one_smul]
  · intro 𝔫 hsub hm
    let J : centralizerSet n K := sInf {V : centralizerSet n K | Lie.Sub L V ∧ ∀ v, T *ᵥ v - v ∈ V}
    have hJLe : J ≤ 𝔫 := sInf_le ⟨hsub, hm⟩
    have hSubMemJ : ∀ v, T *ᵥ v - v ∈ J := fun v => Submodule.mem_sInf.mpr fun V hV => hV.2 v
    have hJLieSub : Lie.Sub L J := by
      intro a ha b hb
      exact Submodule.mem_sInf.mpr fun V hV => hV.1 a (Submodule.mem_sInf.mp ha V hV) b (Submodule.mem_sInf.mp hb V hV)
    have hfix : ∀ b, T *ᵥ b = b → ∀ c' ∈ J, monoElt L K c' b ∈ J := by
      intro b hb
      let rightMul : Vec2 n K →ₗ[K] Vec2 n K :=
        { toFun := fun c' => monoElt L K c' b
          map_add' := fun _ _ => bracket_add_l L _ _ _
          map_smul' := fun _ _ => bracket_smul_l L _ _ _ }
      let stableSub : centralizerSet n K := J ⊓ J.comap rightMul
      have hJLeStable : J ≤ stableSub := by
        refine sInf_le ⟨?_, fun v => ⟨hSubMemJ v, ?_⟩⟩
        · rintro a ⟨haJ, haComap⟩ a' ⟨haPrimeJ, haPrimeLe⟩
          refine ⟨hJLieSub a haJ a' haPrimeJ, ?_⟩
          show monoElt L K (monoElt L K a a') b ∈ J
          rw [bracket_jacobi_left]
          exact sub_mem (hJLieSub a haJ _ haPrimeLe) (hJLieSub a' haPrimeJ _ haComap)
        · show monoElt L K (T *ᵥ v - v) b ∈ J
          rw [bracket_sub_l, ← hb, ← hMulVec5, hb]
          exact hSubMemJ _
      exact fun c' hc' => (hJLeStable hc').2
    have hJIdeal : ∀ z c', c' ∈ J → monoElt L K c' z ∈ J := by
      intro z
      refine eigenspace_induction hD (P := fun z => ∀ c', c' ∈ J → monoElt L K c' z ∈ J)
        (fun c' _ => by rw [bracket_zero_r]; exact zero_mem _)
        (fun a b ha hb c' hc' => by rw [bracket_add_r]; exact add_mem (ha c' hc') (hb c' hc')) ?_ z
      intro μ z hz c' hc'
      rcases hsplit μ z hz with h | ⟨u, rfl⟩
      · exact hfix z h c' hc'
      · exact hJLieSub c' hc' _ (hSubMemJ u)
    have hInfTop : lieNormalizer L (J ⊓ I) = ⊤ := by
      refine eq_top_iff.mpr fun z _ => ?_
      simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro c' hc'
      refine ⟨hJIdeal z c' hc'.1, ?_⟩
      have hz : z ∈ lieNormalizer L I := by rw [hI.1.2]; exact Submodule.mem_top
      simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hz
      exact hz c' hc'.2
    have hInfNeBot : J ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨projVec, ⟨?_, hMemI⟩, hw0⟩
      rcases hsplit eigenVal projVec hInEigen with h | ⟨u, hu⟩
      · exfalso
        rw [hTEigen _ _ hInEigen, hp _ hEigenProp] at h
        have : (c eigenVal - 1) • projVec = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact hw0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hcNeOne))
      · rw [hu]; exact hSubMemJ u
    exact le_trans (hI.2 ⟨hInfNeBot, hInfTop⟩ inf_le_right) (le_trans inf_le_left hJLe)
end IdealLattice

end PureShimura2.E7
