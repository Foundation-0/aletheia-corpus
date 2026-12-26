/- Reading edition
Defines the point reached by a group element, proves its analytic dependence, and bounds
the point map along unipotent cusp shifts polynomially and below by the Gram factor.
-/

import P.PureShimura.P.PeriodicAnalyticDescentToPolydisc
import P.PureShimura.P.ProjectorLiftDeterminantCocycle
import P.PureShimura.A.AnalyticMatricesAndEigenprojections
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.Y
open Matrix Complex Filter Topology Metric
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra mul_mem12 isAutomorphismMatrix_inv)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain complexAdjoint_mul_projector integral_automorph_props)
variable {D : Datum2} {x y : Vec2 D.n ℝ} {g : SquareMatrix D.n ℂ}

theorem coeff_monomial_sum_of_not_mem : D.co x x = 0 := by
  rw [Datum2.co, show D.pm x *ᵥ permutationTags x = 0 from N.ComplexStructureProjections.minusProj_mulVec_of_mulVec_zero (N.ComplexStructureProjections.ad_mulVec_self _), mulVec_zero, smul_zero]
theorem e2_zero3 : D.e2 0 = 1 := by rw [Datum2.e2, L.ad_zero]; simp
theorem matrixPointMap_eq_det_lift (g : SquareMatrix D.n ℂ) (x : Vec2 D.n ℝ) : D.idx5 g x = D.idx5 (g * D.e2 (D.co D.y₀ x)) D.y₀ := by
  rw [Datum2.idx5, Datum2.idx5, coeff_monomial_sum_of_not_mem, e2_zero3, mul_one, mul_assoc _ g]
theorem matrixPointMap_mem_subalgebra {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → SquareMatrix D.n ℂ} (h : BoundedEntries 𝓡 A) (x : Vec2 D.n ℝ) :
    (fun p => D.idx5 (A p) x) ∈ 𝓡 := by
  have k := ((((BoundedEntries.const (D.bracket2 D.y₀)).mul h).mul (BoundedEntries.const (D.e2 (D.co D.y₀ x)))).mul (BoundedEntries.const (D.bracket2 D.y₀))).add
    (BoundedEntries.const (1 - D.bracket2 D.y₀))
  convert sum_mem fun (σ : Equiv.Perm (Fin D.n)) (_ : σ ∈ Finset.univ) => 𝓡.smul_mem
    (prod_mem fun i (_ : i ∈ Finset.univ) => k (σ i) i) ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  ext p
  simp only [Datum2.idx5, det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
def chosenPoint (x : Vec2 D.n ℝ) (g : SquareMatrix D.n ℂ) : Vec2 D.n ℝ := Classical.epsilon (movesTo D g x)
theorem movesTo_movedPoint (h : ∃ y, movesTo D g x y) : movesTo D g x (chosenPoint x g) := Classical.epsilon_spec h
theorem realMatrix_mulVec_ofReal (g : SquareMatrix D.n ℝ) (w : Vec2 D.n ℝ) : g.map ofReal *ᵥ permutationTags w = permutationTags (g *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec ofRealHom g w i).symm
theorem eq_mulVec_of_movesTo_real {g : SquareMatrix D.n ℝ} (t : movesTo D (g.map ofReal) x y) : y = g *ᵥ x := by
  have e := t.2
  rw [realMatrix_mulVec_ofReal, show permutationTags y - permutationTags (g *ᵥ x) = permutationTags (y - g *ᵥ x) from funext fun i => (ofReal_sub _ _).symm] at e
  have := congrArg (D.complexAdjoint y *ᵥ ·) e
  beta_reduce at this
  rw [mulVec_mulVec, complexAdjoint_mul_projector t.1, smul_mulVec, e, N.ComplexStructureProjections.ad_ofReal_eq_map, realMatrix_mulVec_ofReal] at this
  exact sub_eq_zero.1 (funext fun i => by simpa [permutationTags] using congrArg im (congrFun this i))
theorem ad_intCast3 (R : Type) [CommRing R] (v : Vec2 D.n ℤ) :
    ad D.L R (fun i => (v i : R)) = (Int.castRingHom R).mapMatrix (ad D.L ℤ v) := by
  ext i j; simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
theorem mono (p : Polynomial ℂ) (h : ∀ ζ : ℂ, 0 ≤ ζ.im → p.eval ζ ≠ 0) : ‖p.eval 0‖ ≤ ‖p.eval I‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im < 0) → ‖(s.map (0 - ·)).prod‖ ≤ ‖(s.map (I - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      refine mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (ih fun a m => h a (Multiset.mem_cons_of_mem m))
        (norm_nonneg _) (norm_nonneg _)
      have := h r (Multiset.mem_cons_self _ _)
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, zero_re, zero_im, I_re, I_im]
      linarith
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (k _ fun r m => not_le.1 fun c => h r c (Polynomial.isRoot_of_mem_roots m)) (norm_nonneg _)
theorem doubleCoverPoly (a : D.NilpotentConeData) (g : SquareMatrix D.n ℂ) (c : Fin a.m → ℂ) (x : Vec2 D.n ℝ) :
    ∃ p : Polynomial ℂ, ∀ ζ, p.eval ζ = D.idx5 (g * D.e2 (a.coordVal (ζ • c))) x := by
  have k : HasPolynomialCoordinates (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range fun ζ : ℂ => ζ • c := fun j =>
    (AlgHom.mem_range _).2 ⟨Polynomial.X * Polynomial.C (c j), by rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (matrixPointMap_mem_subalgebra ((BoundedEntries.const g).mul (HasPolynomialCoordinates.e2 (D := D) (k.padded_tensor_map_iff fun j i => (a.N j i : ℂ)))) x)
  exact ⟨p, fun ζ => Eq.trans (by simp [Polynomial.aeval_fn_apply]) (congrFun hp ζ)⟩
def grw {X : Type} (ν : X → ℝ) (h : ∀ x, 1 ≤ ν x) : Subalgebra ℂ (X → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ν x ^ c}
  mul_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C * C', c + c', mul_nonneg p p', fun x => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a x) (b x) (norm_nonneg _) ((norm_nonneg _).trans (a x))⟩
  add_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C + C', c + c', add_nonneg p p', fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p')))⟩
  algebraMap_mem' r := ⟨‖r‖, 0, norm_nonneg _, fun x => by simp⟩
theorem analyticAt_comp_holomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Vec2 D.n ℝ → ℂ}
    (h : D.IsHolomorphicAtIdentity f) {c : E → Vec2 D.n ℝ} {p : E} (m : ∀ᶠ q in 𝓝 p, c q ∈ D.X)
    (a : AnalyticAt ℂ (fun q => D.co D.y₀ (c q)) p) : AnalyticAt ℂ (fun q => f (c q)) p := by
  obtain ⟨φ, d, e⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (m.and a.eventually_analyticAt)
  have k := d.comp (fun q hq => (h1 q hq).2.differentiableAt.differentiableWithinAt) fun q (hq : q ∈ U) =>
    ⟨_, (h1 q hq).1, rfl⟩
  exact (analyticity_and_normal_sums h2 k.continuousOn (fun q hq v => DifferentiableAt.comp (f := fun t : ℂ => q + t • v) 0
    (k.differentiableAt (h2.mem_nhds (by simpa using hq))) (by fun_prop)) p h3).congr (m.mono fun q hq => (e _ hq).symm)

variable (idealUnit : domainAutomorphismProperties)
include idealUnit
theorem chosenPoint_eq (hx : x ∈ D.X) (a : isAutomorphismMatrix D g) (t : movesTo D g x y) : chosenPoint x g = y :=
  (((idealUnit D).2.2 x hx).2.2.2 g y a t).1 _ (movesTo_movedPoint ⟨y, t⟩)
theorem rational_action_mul (hx : x ∈ D.X) (a : isAutomorphismMatrix D g) (t : movesTo D g x y) {g' y'} (a' : isAutomorphismMatrix D g') :
    movesTo D g' y y' ↔ movesTo D (g' * g) x y' := (((idealUnit D).2.2 x hx).2.2.2 g y a t).2.1 g' y' a'
theorem sigma_equivariant (hbMem : N.AdaptedValuationEstimates) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → SquareMatrix D.n ℂ} {p : E} (hx : x ∈ D.X)
    (hAnalytic2 : BoundedEntries (analyticAtSubalgebra p) G) (ga : ∀ q, isAutomorphismMatrix D (G q)) (t : movesTo D (G p) x y) : (∀ᶠ q in 𝓝 p, movesTo D (G q) x (chosenPoint x (G q))) ∧
      Tendsto (fun q => chosenPoint x (G q)) (𝓝 p) (𝓝[D.X] y) ∧ AnalyticAt ℂ (fun q => D.co D.y₀ (chosenPoint x (G q))) p := by
  obtain ⟨Φ, hPhiSpec, -, h⟩ := hbMem D _ base_point_mem_domain y t.1
  have u := mul_nonsing_inv _ (ga p).1
  have a1 := BoundedEntries.hAnalytic2 (A := fun q => (G q * (G p)⁻¹ : SquareMatrix D.n ℂ)) (hAnalytic2.mul (BoundedEntries.const _))
  have t1 : Tendsto (fun q => G q * (G p)⁻¹) (𝓝 p) (𝓝 1) := by rw [← u]; exact a1.continuousAt.tendsto
  have k : ∀ O ∈ 𝓝[D.X] y, ∀ᶠ q in 𝓝 p, chosenPoint x (G q) ∈ O ∧ movesTo D (G q) x (chosenPoint x (G q)) ∧
      Φ (G q * (G p)⁻¹ : SquareMatrix D.n ℂ) = D.co D.y₀ (chosenPoint x (G q)) := fun O hO => (t1.eventually (h O hO)).mono fun q hq => by
    have a2 := mul_mem12 (ga q) (isAutomorphismMatrix_inv (ga p) u)
    obtain ⟨y', b1, b2, hYPrimeSpec⟩ := hq a2
    rw [rational_action_mul idealUnit hx (ga p) t a2, nonsing_inv_mul_cancel_right _ _ (ga p).1] at b2
    rw [chosenPoint_eq idealUnit hx (ga q) b2]; exact ⟨b1, b2, hYPrimeSpec.symm⟩
  exact ⟨(k _ univ_mem).mono fun q h => h.2.1, fun O hO => (k O hO).mono fun q h => h.1,
    (hPhiSpec.comp_of_eq a1 u).congr ((k _ univ_mem).mono fun q h => h.2.2)⟩
variable (a : D.NilpotentConeData)
theorem isAutomorphism_e2_shift (z : Fin a.m → ℂ) : isAutomorphismMatrix D (D.e2 (a.coordVal z)) := (idealUnit D).1 _ (by
  simp only [Datum2.NilpotentConeData.coordVal, L.ad_sum, L.ad_smul, ad_intCast3, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul, (a.stabilizer_proj_eq_of_cond_indep _ _ _).2, map_zero, smul_zero, Finset.sum_const_zero])
theorem e2_neg_mul_self {z z' : Fin a.m → ℂ} (h : z + z' = 0) : D.e2 (a.coordVal z) * D.e2 (a.coordVal z') = 1 := by
  rw [← (idealUnit D).2.1, h, show a.coordVal 0 = 0 by simp [Datum2.NilpotentConeData.coordVal], e2_zero3]
theorem indicatorWeight (M : ℕ) (n : Fin a.m → ℤ) :
    ∃ γ ∈ D.level2 M, IsAut2 D.L D.y₀ γ ∧ domainActionMatrix D γ = D.e2 (a.coordVal fun j => 2 * M * n j) := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin a.m → ℤ) → SquareMatrix D.n ℤ, ∀ n, B n = 1 + (M : ℤ) • ((2 : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) +
    (2 * M : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) ^ 2) := ⟨_, fun _ => rfl⟩
  have e : ∀ n, (Int.castRingHom ℂ).mapMatrix (B n) = D.e2 (a.coordVal fun j => 2 * M * n j) := fun n => by
    rw [show (a.coordVal fun j => 2 * M * n j) = (2 * M : ℂ) • fun i => ((∑ j, n j • a.N j) i : ℂ) by
      ext i; simp [Datum2.NilpotentConeData.coordVal, Finset.mul_sum, mul_assoc], Datum2.e2, L.ad_smul, ad_intCast3, hB, map_add, map_one, map_zsmul,
      map_add, map_zsmul, map_zsmul, map_pow, smul_pow]
    module
  have inj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℂ) :=
    Matrix.map_injective Int.cast_injective
  have i : ∀ n n', n + n' = 0 → B n * B n' = 1 := fun n n' h => inj (by
    rw [map_mul, e, e, map_one]
    exact e2_neg_mul_self idealUnit a (funext fun j => by
      rw [Pi.add_apply, ← mul_add, ← Int.cast_add, show n j + n' j = 0 from congrFun h j]; simp))
  have m : ∀ n, ∀ x ∈ D.X, (B n).map (Int.cast : ℤ → ℝ) *ᵥ x ∈ D.X := fun n x hx => by
    obtain ⟨y, t⟩ := a.pos (fun j => 2 * M * n j) (fun j => by simp) x hx
    have t' : movesTo D (((B n).map (Int.cast : ℤ → ℝ)).map ofReal) x y := by
      rw [show ((B n).map (Int.cast : ℤ → ℝ)).map ofReal = _ from e n]; exact t
    exact eq_mulVec_of_movesTo_real t' ▸ t.1
  have ia : IsAut2 D.L D.y₀ ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩ := ⟨fun x => inj (by
    rw [map_mul, map_mul, ← ad_intCast3, ← ad_intCast3, e, (isAutomorphism_e2_shift idealUnit a _).2, ← e]
    congr 2; exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) (B n) x i).symm),
    Set.Subset.antisymm (Set.image_subset_iff.2 (m n)) fun x hx => ⟨_, m (-n) x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (L.cast_integral_matrix_inv_products (R := ℝ) ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩).1).trans (one_mulVec x))⟩⟩
  exact ⟨_, Subgroup.subset_closure ⟨ia, fun i j => by
    simp only [hB, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, ia, e n⟩
variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem blockMinGram_mul_norm_sq_eq {z : Fin a.m → ℂ} (hx : x ∈ D.X) (t : D.IsAdjointDomainShift (a.coordVal z) x y) :
    blockMinGram D y * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ^ 2 = ‖D.idx5 (tensor2 D x * D.e2 (a.coordVal (-star z + z))) x‖ := by
  have e : (D.e2 (a.coordVal z)).map star = D.e2 (a.coordVal (star z)) := by
    have e1 : (starRingEnd ℂ).mapMatrix (ad D.L ℂ (a.coordVal z)) = ad D.L ℂ (a.coordVal (star z)) := by
      ext i j; simp [ad, Datum2.NilpotentConeData.coordVal, Matrix.sum_apply]
    change (starRingEnd ℂ).mapMatrix _ = _
    rw [Datum2.e2, Datum2.e2, map_add, map_add, map_one, ← e1, ← map_pow]
    congr 1; ext i j; simp [map_ofNat]
  rw [((cn D).1 _ (isAutomorphism_e2_shift idealUnit a z) x hx y t).2.2, e, inv_eq_right_inv (e2_neg_mul_self idealUnit a (add_neg_cancel _)), (idealUnit D).2.1, mul_assoc]
theorem low {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) (hx : x ∈ D.X) (t : D.IsAdjointDomainShift (a.coordVal z) x y) :
    blockMinGram D x ≤ blockMinGram D y * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := doubleCoverPoly a (tensor2 D x) (fun j => (2 * (z j).im : ℝ)) x
  obtain ⟨c1, -, -, c2, C, c, finiteness_branch_of_auxiliary_results, -⟩ := cn D
  have := mono p fun ζ h => by
    obtain ⟨y, t⟩ := a.pos (ζ • fun j => ((2 * (z j).im : ℝ) : ℂ)) (fun j => by
      rw [Pi.smul_apply, smul_eq_mul, im_mul_ofReal]; exact mul_nonneg h (mul_nonneg zero_le_two (hz j))) x hx
    obtain ⟨b1, b2, -⟩ := c1 _ (isAutomorphism_e2_shift idealUnit a _) x hx y t
    rw [hp, b2]
    refine mul_ne_zero (fun c => ?_) b1
    by_cases e : x = y
    · subst e; exact (finiteness_branch_of_auxiliary_results x hx).1.ne' (by rw [blockMinGram, c, norm_zero])
    · exact (mul_pos (finiteness_branch_of_auxiliary_results x hx).1 (finiteness_branch_of_auxiliary_results y t.1).1).not_gt (by simpa [c] using c2 x hx y t.1 e)
  rwa [hp, hp, zero_smul, show a.coordVal 0 = 0 by simp [Datum2.NilpotentConeData.coordVal], e2_zero3, mul_one,
    show (I • fun j => ((2 * (z j).im : ℝ) : ℂ)) = -star z + z by
      ext j; apply Complex.ext <;> simp [two_mul], ← blockMinGram_mul_norm_sq_eq idealUnit a cn hx t] at this
omit idealUnit in
theorem exists_polynomial_bound_e2 : ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ z, ∀ x ∈ D.X, ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ≤ B * (1 + ‖z‖) ^ b := by
  obtain ⟨C, c, finiteness_branch_of_auxiliary_results, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (finiteness_branch_of_auxiliary_results _ base_point_mem_domain).2.2.2.2
  have k : HasPolynomialCoordinates (grw (fun p : (Fin a.m → ℂ) × D.X => 1 + ‖p.1‖) fun p => by simp) Prod.fst := fun j =>
    ⟨1, 1, zero_le_one, fun p => by linarith [norm_le_pi_norm p.1 j]⟩
  obtain ⟨B, b, hBNonneg, hB⟩ := matrixPointMap_mem_subalgebra ((HasPolynomialCoordinates.e2 (D := D) (k.padded_tensor_map_iff fun j i => (a.N j i : ℂ))).mul
    (HasPolynomialCoordinates.e2 (v := fun p => D.co D.y₀ p.2.1) fun j => ⟨C, 0, C0, fun p => by
      linarith [norm_le_pi_norm (D.co D.y₀ p.2.1) j, (finiteness_branch_of_auxiliary_results _ p.2.2).2.2.2.2]⟩)) D.y₀
  exact ⟨B, b, hBNonneg, fun z x hx => by rw [matrixPointMap_eq_det_lift]; exact hB (z, ⟨x, hx⟩)⟩
theorem tagCoordMap {f : Vec2 D.n ℝ → ℂ} (hf : f ∈ D.polynomialGrowthFunctions) (k : ℕ) (R : ℝ) : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x ∈ D.X, ‖x‖ ≤ R →
    ∀ z y, (∀ j, 0 ≤ (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y → ‖f y / D.idx5 (D.e2 (a.coordVal z)) x ^ k‖ ≤ C * (1 + ‖z‖) ^ c := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, c, finiteness_branch_of_auxiliary_results, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (finiteness_branch_of_auxiliary_results _ base_point_mem_domain).2.2.2.2
  obtain ⟨B, b, hBNonneg, hB⟩ := exists_polynomial_bound_e2 a cn
  obtain ⟨T, hT⟩ : ∃ T, T = C * (1 + |R|) ^ c := ⟨_, rfl⟩
  have hTNonneg : 0 ≤ T := by rw [hT]; positivity
  refine ⟨|A| * (1 + T * C * B ^ 2) ^ e * T ^ k, b * 2 * e, by positivity, fun x hx hR z y hz t => ?_⟩
  have h1 := low idealUnit a cn hz hx t
  have h2 := hB z x hx
  obtain ⟨x1, hXAux, -, hXLower, -⟩ := finiteness_branch_of_auxiliary_results x hx
  obtain ⟨hOneLeY, y2, hYAux, -⟩ := finiteness_branch_of_auxiliary_results y t.1
  have h3 : 1 ≤ T * blockMinGram D x := hXLower.trans (by rw [hT]; gcongr; exact hR.trans (le_abs_self R))
  have h0 := hA y t.1
  have hNormNonneg := norm_nonneg (D.idx5 (D.e2 (a.coordVal z)) x)
  rw [norm_div, norm_pow]
  generalize ‖D.idx5 (D.e2 (a.coordVal z)) x‖ = j at h1 h2 hNormNonneg
  have h4 : 1 ≤ T * (blockMinGram D y * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left h1 hTNonneg)
  have T1 : 1 ≤ T := h3.trans (mul_le_of_le_one_right hTNonneg hXAux)
  have h5 : 1 ≤ T * j := by
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg j) y2) hTNonneg
    nlinarith [mul_le_mul_of_nonneg_right T1 (mul_nonneg hTNonneg (sq_nonneg j))]
  have v1 : 1 ≤ (1 + ‖z‖) ^ (b * 2) := one_le_pow₀ (by simp)
  have hOneAddNormYLe : 1 + ‖y‖ ≤ (1 + T * C * B ^ 2) * (1 + ‖z‖) ^ (b * 2) := by
    have s1 := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
    have s2 := mul_le_mul_of_nonneg_left hYAux (mul_nonneg hTNonneg (sq_nonneg j))
    have hScaledSqLe := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNormNonneg h2 2) (mul_nonneg hTNonneg C0)
    rw [mul_pow, ← pow_mul] at hScaledSqLe
    linarith
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h0.trans ((mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) hOneAddNormYLe e) (by positivity) (abs_nonneg A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k) h5)).trans_eq ?_)))
  rw [mul_pow, mul_pow, ← pow_mul]; ring

end PureShimura2.EntrywiseAnalyticAt.Y
