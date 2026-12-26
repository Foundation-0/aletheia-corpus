/- Reading edition
Develops height-bounded projective representations of modular forms, slash invariance,
trace to larger groups, theta index lifts across levels, and a chain of polynomial
exponent bounds for assembling constants.
-/

import P.PureShimura.H.HeightBoundedPolynomialArithmetic
import P.PureShimura.T.ThetaAlgebraicityStatements
import P.PureShimura.G.GeneratingSectionsAndDimension
import P.PureShimura.D.DenominatorBoundCalculus
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.IsFreeSeparatingTheta
open MvPolynomial Matrix W W.Closure4 ModelValuationsAndHeights.A SubdataAndModularForms.FieldPredicate2
open PureShimura2.EntrywiseAnalyticAt.P PureShimura2.L Siegel2.FrobeniusProjectiveFiltration Filter Topology
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance certificateBoxes automorphicFormsClosure)
variable {D : Datum2} {Γ Γ' : Subgroup (IntGL D.n)} {γ : IntGL D.n} {y : Vec2 D.n ℝ} {k p n : ℕ} {f 𝒥 : Vec2 D.n ℝ → ℂ} {κ : Type}
  {z : Vec2 D.n ℝ → κ → ℂ}
theorem mem_coefficientSpace_iff2 : coefficientSpace D Γ 1 k f ↔ f ∈ D.polynomialGrowthFunctions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y := by
  exact J.mem_coefficientSpace_iff2
theorem isAut_unipotent_real (h : γ ∈ D.level2 3) : IsAut2 D.L D.y₀ γ := by
  exact (((canonical_heights_holds3 D 3).1 γ).1 h).1
theorem subFamily_arithmeticAction (h : γ ∈ D.level2 3) (m : SubFamily D k y) : SubFamily D k (act2 γ y) := by
  have e : reindexRat (queryKey γ) y = act2 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have i : queryKey γ * queryKey γ⁻¹ = 1 := (cast_integral_matrix_inv_products γ).1
  simpa only [one_pow, mul_one, e] using ModularFunctionBounds.GaloisTransferData.subFamily_transport (α := queryKey γ) ((canonical_heights_holds3 D 3).2 γ (isAut_unipotent_real h)) (ModularFunctionBounds.GaloisTransferData.denomBound_intCast _)
    ((congrArg (hasBoundedDenominator 1) (inv_eq_right_inv i)).mpr (ModularFunctionBounds.GaloisTransferData.denomBound_intCast γ⁻¹.1)) m

theorem denominator_mul_inv_height_pow_le {ι : Type} {g h : ι → Vec2 D.n ℝ → ℂ} (hg : ∀ j, D.IsHolomorphicAtIdentity (g j)) (hh : ∀ j, D.IsHolomorphicAtIdentity (h j)) (n0 : ∀ y ∈ D.X, ∃ j, g j y ≠ 0)
    (e : ∀ i j, ∀ y ∈ D.X, h i y * g j y = h j y * g i y) : ∃ φ, D.IsHolomorphicAtIdentity φ ∧ ∀ j, ∀ y ∈ D.X, h j y = φ y * g j y := by
  choose G g1 g2 using hg
  choose H h1 h2 using hh
  have : Nonempty ι := (n0 _ base_point_mem_domain).nonempty
  choose! j hj using show ∀ v ∈ D.co D.y₀ '' D.X, ∃ j, G j v ≠ 0 by
    rintro _ ⟨y, m, rfl⟩
    exact (n0 y m).imp fun j a => g2 j y m ▸ a
  have e2 : ∀ i, ∀ v ∈ D.co D.y₀ '' D.X, H i v = H (j v) v * (G (j v) v)⁻¹ * G i v := by
    rintro i _ ⟨y, m, rfl⟩
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ (hj _ ⟨y, m, rfl⟩), ← g2 _ y m, ← g2 _ y m, ← h2 _ y m, ← h2 _ y m, e _ _ y m]
  refine ⟨_, ⟨fun v => H (j v) v * (G (j v) v)⁻¹, fun v m => ?_, fun _ _ => rfl⟩, fun i y m => by
    rw [h2 i y m, g2 i y m]; exact e2 i _ ⟨y, m, rfl⟩⟩
  refine ((h1 (j v) v m).mul ((g1 (j v) v m).inv (hj v m))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [(g1 (j v) v m).continuousWithinAt.tendsto.eventually_ne (hj v m), self_mem_nhdsWithin] with w a b
  exact (eq_mul_inv_iff_mul_eq₀ a).2 (e2 _ w b).symm

variable (D Γ p n 𝒥 z) in
structure depth4 : Prop where
  n0 : 0 < n
  hJCastNonneg : ∀ y ∈ D.X, 𝒥 y ≠ 0
  z0 : ∀ y ∈ D.X, z y ≠ 0
  ir : D.IsAnalyticallyIrreducible D.X
  hFinMod : ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous n → (fun y => 𝒥 y * eval (z y) P) ∈ D.polynomialGrowthFunctions
  law : ∀ γ ∈ Γ, ∀ y ∈ D.X, ∃ σ : ℂ, z (act2 γ y) = σ • z y ∧ 𝒥 (act2 γ y) * σ ^ n = D.idx5 (domainActionMatrix D γ) y ^ p * 𝒥 y
section
variable (h : depth4 D Γ p n 𝒥 z) {j : ℕ} {P : MvPolynomial κ ℂ}
include h
theorem depth4.filteredWindow (hP : P.IsHomogeneous (n * j)) : coefficientSpace D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P := by
  refine mem_coefficientSpace_iff2.2 ⟨?_, fun γ a y m => ?_⟩
  · replace hP : P ∈ homogeneousSubmodule κ ℂ n ^ j := by
      rwa [← homogeneousSubmodule_one_pow, ← pow_mul, homogeneousSubmodule_one_pow]
    induction j generalizing P with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (pow_zero (homogeneousSubmodule κ ℂ n) ▸ hP)
      exact mem_polynomialGrowth_of_eqOn ((relMatrix D).algebraMap_mem c) fun y _ => by simp
    | succ j ih =>
      refine Submodule.mul_induction_on (C := fun P => (fun y => 𝒥 y ^ (j + 1) * eval (z y) P) ∈ D.polynomialGrowthFunctions)
        (pow_succ (homogeneousSubmodule κ ℂ n) j ▸ hP) (fun a ha b hb => ?_) fun a b ha hb => ?_
      · exact mem_polynomialGrowth_of_eqOn ((relMatrix D).mul_mem (ih ha) (h.hFinMod b hb)) fun y _ => by simp only [map_mul, Pi.mul_apply]; ring
      · exact mem_polynomialGrowth_of_eqOn ((relMatrix D).add_mem ha hb) fun y _ => by simp only [map_add, Pi.add_apply]; ring
  · obtain ⟨σ, e1, e2⟩ := h.law γ a y m
    rw [e1, eval_smul_of_isHomogeneous11 hP, pow_mul, pow_mul, ← mul_assoc, ← mul_pow, e2, mul_pow, mul_assoc]
theorem depth4.scale2 (hP : P.IsHomogeneous j) : coefficientSpace D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P ^ n := by
  have := h.filteredWindow (P := P ^ n) (mul_comm j n ▸ hP.pow n)
  simpa only [_root_.map_pow] using this
theorem depth4.nz (m : y ∈ D.X) {c : ℂ} (e : 𝒥 y ^ j * c ^ n = 0) : c = 0 := by
  exact pow_eq_zero_iff h.n0.ne' |>.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (h.hJCastNonneg y m)))
theorem depth4.eq_zero_or_eval_eq_zero (hf : D.IsHolomorphicAtIdentity f) (hP : P.IsHomogeneous j) (e : ∀ y ∈ D.X, eval (z y) P ≠ 0 → f y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, eval (z y) P = 0 := by
  refine (h.ir _ _ hf (mem_coefficientSpace_iff2.1 (h.scale2 hP)).1.1 fun y m => ?_).imp_right fun a y m => h.nz m (a y m)
  by_cases c : eval (z y) P = 0
  · rw [c, zero_pow h.n0.ne', mul_zero, mul_zero]
  · rw [e y m c, zero_mul]
theorem depth4.isAnalyticallyIrreducible : IsAnalyticallyIrreducible D.X 1 z := by
  intro j j' P P' a b e
  refine (h.eq_zero_or_eval_eq_zero (mem_coefficientSpace_iff2.1 (h.scale2 a)).1.1 b fun y m c => ?_).imp_left fun a y m => h.nz m (a y m)
  rw [(mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e y m))).resolve_right c, zero_pow h.n0.ne', mul_zero]
theorem depth4.scaleChain {e Δ Q : ℕ} {B : ℝ} (hDim10 : ∀ j N (f : Fin N → Vec2 D.n ℝ → ℂ), (∀ i, coefficientSpace D Γ 1 (p * j) (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → N ≤ Δ * (j + 1) ^ e) {S : Set _} (s1 : ∀ y ∈ S, y ∈ D.X ∧ HasBoundedRepresentative B (z y))
    (s2 : ∀ j ≤ Q, ∀ f, coefficientSpace D Γ 1 (p * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) : Condition D.X 1 z e Δ Q B := by
  refine ⟨h.isAnalyticallyIrreducible, fun j N P a b => ?_, S, fun y m => (s1 y m).1, fun y m => by simpa using (s1 y m).2.2, fun j l P a b y m =>
    h.nz m (s2 j l _ (h.scale2 a) (fun y m => by rw [b y m, zero_pow h.n0.ne', mul_zero]) y m)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.z0 _ base_point_mem_domain)
  have x := isHomogeneous_X_pow (R := ℂ) i (n * j - j)
  refine hDim10 j N _ (fun t => h.filteredWindow (P := P t * X i ^ (n * j - j)) ?_) (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa only [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j h.n0)] using IsHomogeneous.mul (a t) x
  refine Fintype.linearIndependent_iff.1 b c (funext fun y => ?_)
  rcases h.isAnalyticallyIrreducible _ _ (∑ t, c t • P t) _ ((homogeneousSubmodule κ ℂ j).sum_mem fun t _ => Submodule.smul_mem _ _ (a t)) x
    fun y m => mul_left_cancel₀ (pow_ne_zero j (h.hJCastNonneg y m)) (by
      simpa [Finset.sum_mul, Finset.mul_sum, smul_eval, mul_assoc, mul_left_comm] using congrFun hc ⟨y, m⟩) with q | q
  · simpa [smul_eval] using q y y.2
  · exact absurd (by simpa using q _ base_point_mem_domain) (not_and_of_not_left _ hi)

theorem depth4.gen [Fintype κ] {e Δ Q m ρ δ : ℕ} {B β β' : ℝ} (scaleChain : Condition D.X 1 z e Δ Q B) (hBNonneg : 0 ≤ B) (exists_injective_family_of_distinct_fibers : 0 ≤ β)
    (hQ : n * (k + δ) + n * δ ≤ Q) {𝒟 : Fin m → MvPolynomial κ ℂ} (d1 : ∀ j, BoundedAlgebraicHomogeneous β δ (𝒟 j)) (d0 : ∀ y ∈ D.X, ∃ j, eval (z y) (𝒟 j) ≠ 0)
    (hρ : (m + 1) * (Δ * (n * (k + δ) + 1) ^ e) ≤ ρ) (b1 : n * β ≤ β') (b2 : ρ + ρ * (2 + (n * β + Q * B) + ρ) ≤ β')
    (hDivStep : ∀ f g φ, coefficientSpace D Γ 1 (p * k + p * δ) f → coefficientSpace D Γ 1 (p * δ) g → (∃ y ∈ D.X, g y ≠ 0) → D.IsHolomorphicAtIdentity φ →
      (∀ y ∈ D.X, f y = φ y * g y) → coefficientSpace D Γ 1 (p * k) φ) :
    ∃ N ≤ ρ, ∃ ψ : Vec2 D.n ℝ → Fin N → ℂ, (∀ t, coefficientSpace D Γ 1 (p * k) (ψ · t)) ∧ (∀ f ∈ D.polynomialGrowthFunctions, ∀ i (Q : MvPolynomial κ ℂ),
      Q.IsHomogeneous i → (∃ y ∈ D.X, eval (z y) Q ≠ 0) → (∀ j, ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + n * k) ∧ ∀ y ∈ D.X,
        eval (z y) Q ≠ 0 → f y / 𝒥 y ^ k * eval (z y) (𝒟 j) = eval (z y) R) → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) ∧
      ∀ y ∈ D.X, ∀ b, HasBoundedRepresentative b (z y) → HasBoundedRepresentative (β' + n * (k + δ) * b) (Sum.elim (fun i => (𝒥 y * z y i ^ n) ^ k) (ψ y)) := by
  have e1 := fun j => (d1 j).pow n
  obtain ⟨N, n1, R, r1, r2, hPowLe45⟩ := exists_common_evaluation_basis2 scaleChain hBNonneg (by positivity) hQ e1 hρ
  have hExistsNonzeroEval : ∀ y ∈ D.X, ∃ j, 𝒥 y ^ δ * eval (z y) (𝒟 j ^ n) ≠ 0 := fun y m => (d0 y m).imp fun j a c =>
    a (h.nz m (by rwa [_root_.map_pow] at c))
  choose ψ p1 p2 using fun t => denominator_mul_inv_height_pow_le (fun j => (mem_coefficientSpace_iff2.1 (h.filteredWindow (e1 j).1)).1.1) (fun j => (mem_coefficientSpace_iff2.1 (h.filteredWindow (r1 t j).1)).1.1) hExistsNonzeroEval
    fun i j y m => by
      have := r2 t i j y m
      rw [map_sub, map_mul, map_mul] at this
      linear_combination 𝒥 y ^ (k + δ) * 𝒥 y ^ δ * this
  refine ⟨N, n1, fun y t => ψ t y, fun t => (hExistsNonzeroEval _ base_point_mem_domain).elim fun j a => hDivStep _ _ _ (mul_add p k δ ▸ h.filteredWindow (r1 t j).1) (h.filteredWindow (e1 j).1)
    ⟨_, base_point_mem_domain, a⟩ (p1 t) (p2 t j), fun f hF i Q hQ2 ⟨y₀, hBasePointMem, theta_structure_properties⟩ hEvalCondition => ?_, fun y m b ⟨z0, l, hLevelSpec, l1⟩ => ?_⟩
  · choose R' t1 t2 using hEvalCondition
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.n0.ne'
    have hProductHomogeneous : ∀ j, (R' j * 𝒟 j ^ n).IsHomogeneous ((n + 1) * (k + δ)) := fun j => by
      convert (t1 j).mul ((d1 j).1.pow n) using 1
      rw [Nat.succ_eq_add_one]; ring
    have hEvalDiffZero : ∀ j, ∀ y ∈ D.X, f y * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ (n + 1))) - 𝒥 y ^ (k + δ) * eval (z y) (R' j * 𝒟 j ^ n) = 0 := fun j =>
      (h.eq_zero_or_eval_eq_zero ((relMatrix D).sub_mem ((relMatrix D).mul_mem hF (mem_coefficientSpace_iff2.1 (h.filteredWindow (e1 j).1)).1) (mem_coefficientSpace_iff2.1 (h.filteredWindow (hProductHomogeneous j))).1).1 hQ2 fun y m c => by
        have := pow_ne_zero k (h.hJCastNonneg y m)
        simp only [Pi.sub_apply, Pi.mul_apply, map_mul, _root_.map_pow, ← t2 j y m c, Nat.succ_eq_add_one]
        field_simp
        ring).resolve_right fun a => theta_structure_properties (a _ hBasePointMem)
    obtain ⟨c, hc⟩ := hPowLe45 _ hProductHomogeneous fun i j y m => mul_left_cancel₀ (pow_ne_zero (k + δ) (h.hJCastNonneg y m)) (by
      rw [map_sub, map_mul _ _ (_ ^ n.succ), map_mul _ _ (_ ^ n.succ)]
      linear_combination eval (z y) (𝒟 i ^ (n + 1)) * hEvalDiffZero j y m - eval (z y) (𝒟 j ^ (n + 1)) * hEvalDiffZero i y m)
    refine ⟨c, fun y m => (hExistsNonzeroEval y m).elim fun j a => mul_right_cancel₀ a ((sub_eq_zero.1 (hEvalDiffZero j y m)).trans ?_)⟩
    rw [hc j y m, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, p2 t j y m, mul_assoc]
  · obtain ⟨j, a⟩ := hExistsNonzeroEval y m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have hJCastNonneg := h.hJCastNonneg y m
    refine ⟨fun c => pow_ne_zero k (mul_ne_zero hJCastNonneg (pow_ne_zero n hi)) (congrFun c (.inl i)),
      l ^ (n * (k + δ)) * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ n)) / 𝒥 y ^ (k + δ), div_ne_zero (mul_ne_zero (pow_ne_zero _ hLevelSpec) a)
      (pow_ne_zero _ hJCastNonneg), ?_⟩
    rintro (i | t)
    · refine CramerKernelSpan.mono (B := n * β + (n * δ : ℕ) * b + (n * k : ℕ) * b) ?_ (by push_cast; linarith)
      convert CramerKernelSpan.mul ((e1 j).2 b (l • z y) l1) (CramerKernelSpan.pow (l1 i) (n * k)) using 1
      rw [eval_smul_of_isHomogeneous11 (e1 j).1, Sum.elim_inl]
      field_simp
      ring
    · refine CramerKernelSpan.mono ?_ (show β' + (n * (k + δ) : ℕ) * b ≤ _ by push_cast; rfl)
      convert ((r1 t j).mono b2).2 b (l • z y) l1 using 1
      rw [eval_smul_of_isHomogeneous11 (r1 t j).1, Sum.elim_inr, div_mul_eq_mul_div, mul_assoc, mul_comm _ (ψ t y), ← p2 t j y m]
      field_simp
end

theorem certificateBoxes_arithmeticAction (cn : ProjectiveThetaImageInvariance) (δ : IntGL D.n) (h : γ ∈ D.level2 3) (m : y ∈ D.X) :
    certificateBoxes D δ k f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * certificateBoxes D (δ * γ) k f y := by
  rw [certificateBoxes, certificateBoxes, action_mul6, (finite_coord_valuations_below_one cn (isAut_unipotent_real h) m).2.1, EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, mul_pow, mul_div_assoc', mul_comm (_ ^ k) (_ ^ k),
    mul_div_mul_left _ _ (pow_ne_zero k (finite_coord_valuations_below_one cn (isAut_unipotent_real h) m).1)]
theorem slash_eq_self_of_mem (cn : ProjectiveThetaImageInvariance) (L : Γ ≤ D.level2 3) (hf : coefficientSpace D Γ 1 k f) (h : γ ∈ Γ) (m : y ∈ D.X) : certificateBoxes D γ k f y = f y := by
  rw [certificateBoxes, (mem_coefficientSpace_iff2.1 hf).2 γ h y m, mul_div_cancel_left₀ _ (pow_ne_zero k (finite_coord_valuations_below_one cn (isAut_unipotent_real (L h)) m).1)]
theorem trace (cn : ProjectiveThetaImageInvariance) (hEntrywiseAnalytic : automorphicFormsClosure) (L : Γ ≤ D.level2 3) (L' : Γ' ≤ D.level2 3) [Fintype (Γ ⧸ Γ'.subgroupOf Γ)] (hf : coefficientSpace D Γ' 1 k f) :
    coefficientSpace D Γ 1 k fun y => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, certificateBoxes D (q.out⁻¹ : Γ) k f y := by
  refine mem_coefficientSpace_iff2.2 ⟨adjustedPlaceLogSum _ fun q => ((hEntrywiseAnalytic D).2.2 _ k f (isAut_unipotent_real (L (q.out⁻¹).2))).1 (mem_coefficientSpace_iff2.1 hf).1, fun γ a y m => ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) ((⟨γ, a⟩⁻¹ : Γ) • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [certificateBoxes_arithmeticAction cn _ (L a) m, MulAction.toPerm_apply, e, smul_eq_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  congr 1
  have l := L (q.out⁻¹ * ⟨γ, a⟩).2
  have := (slash_eq_self_of_mem cn L' hf (h⁻¹).2 (arithmeticAction_mem_of_terms (isAut_unipotent_real l) m)).symm.trans (certificateBoxes_arithmeticAction cn _ l m)
  exact (div_eq_iff (pow_ne_zero k (finite_coord_valuations_below_one cn (isAut_unipotent_real l) m).1)).2 (this.trans (mul_comm _ _))

theorem frobeniusData_and {P Q : ℕ → Prop} (a : Siegel2.EventuallyOnPositiveMultiples P) (b : Siegel2.EventuallyOnPositiveMultiples Q) : Siegel2.EventuallyOnPositiveMultiples fun M => P M ∧ Q M := by
  obtain ⟨⟨m, m0, a⟩, m', m1, b⟩ := And.intro a b
  exact ⟨_, Nat.mul_pos m0 m1, fun M M0 d => ⟨a M M0 (dvd_of_mul_right_dvd d), b M M0 (dvd_of_mul_left_dvd d)⟩⟩
theorem exists_index_lift_mul_level {g M N : ℕ} (n0 : 0 < N) : ∃ ι : Siegel2.LayeredIndex g M → Siegel2.LayeredIndex g (M * N), ∀ τ i, Siegel2.thetaConstantAtLevel (M * N) τ (ι i) = Siegel2.thetaConstantAtLevel M τ i := by
  refine ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 n0⟩, fun τ i => congrArg (Siegel2.exceptionRateNNReal τ) (funext fun a => ?_)⟩
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n0.ne')
theorem boundedProjective_mono {x : κ → ℂ} {β β' : ℝ} (h : HasBoundedRepresentative β x) (l : β ≤ β') : HasBoundedRepresentative β' x := by
  exact ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => CramerKernelSpan.mono (a.2 i) l⟩⟩
theorem exists_exponents (M p b n G c₁ expo4 cd cr cs height_bound_of_offdiag : ℕ) : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a : ℕ, ∀ W, 2 ≤ W →
    W * (W + 6 * (M * (3 * W)) ^ 2) ^ expo4 ≤ W ^ a₁ ∧ W ^ cd * W ^ a₁ * p ^ n ≤ W ^ a₂ ∧ (W ^ a₂ + 2) ^ cr ≤ W ^ a₃ ∧
    W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) ≤ W ^ a₄ ∧ (W + W ^ a₁ + p * W ^ a₄) ^ cs ≤ W ^ a₅ ∧
    ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ height_bound_of_offdiag ≤ W ^ a₆ ∧ (M * (3 * W)) ^ G ≤ W ^ a₇ ∧
    W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr ≤ W ^ a₈ ∧ (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) ≤ W ^ a₉ ∧
    b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) ≤ W ^ a₀ ∧
    W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ height_bound_of_offdiag + W * W ^ c₁)) ≤ W ^ a := by
  obtain ⟨a₁, p1⟩ : encodedChartWitness fun W => W * (W + 6 * (M * (3 * W)) ^ 2) ^ expo4 := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₂, p2⟩ : encodedChartWitness fun W => W ^ cd * W ^ a₁ * p ^ n := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₃, hStep16⟩ : encodedChartWitness fun W => (W ^ a₂ + 2) ^ cr := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₄, hPowFour2⟩ : encodedChartWitness fun W => W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₅, hPowFive2⟩ : encodedChartWitness fun W => (W + W ^ a₁ + p * W ^ a₄) ^ cs := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₆, hPowSix⟩ : encodedChartWitness fun W => ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ height_bound_of_offdiag := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₇, hPowSeven4⟩ : encodedChartWitness fun W => (M * (3 * W)) ^ G := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₈, hPowEight4⟩ : encodedChartWitness fun W => W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₉, hPowNine5⟩ : encodedChartWitness fun W => (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a₀, p0⟩ : encodedChartWitness fun W => b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a, p⟩ : encodedChartWitness fun W => W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ height_bound_of_offdiag + W * W ^ c₁)) := by
    repeat' with_reducible first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, fun W h => ⟨p1 W h, p2 W h, hStep16 W h, hPowFour2 W h, hPowFive2 W h, hPowSix W h, hPowSeven4 W h, hPowEight4 W h, hPowNine5 W h, p0 W h, p W h⟩⟩

theorem exists_bounded_basis_degree_of_modular (cn : ProjectiveThetaImageInvariance) (hEntrywiseAnalytic : automorphicFormsClosure) {Y N : ℕ} (L : Γ ≤ D.level2 3) (L' : GradingRep D Γ' Y) {ψ : Vec2 D.n ℝ → Fin N → ℂ}
    (h1 : ∀ t, coefficientSpace D Γ' 1 (p * k) (ψ · t)) (h2 : ∀ f, coefficientSpace D Γ 1 (p * k) f → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) :
    ∃ φ : Vec2 D.n ℝ → Fin N → ℂ, Span D D.X (coefficientSpace D Γ 1 (p * k)) φ ∧ ∀ y ∈ D.X, ∀ β β' : ℝ, 0 ≤ β + k * β' → z y ≠ 0 →
      (∀ γ ∈ Γ, z (act2 γ y) ≠ 0 ∧ HasBoundedRepresentative β (Sum.elim (fun i => z (act2 γ y) i ^ k) (ψ (act2 γ y))) ∧
        HasBoundedRepresentative β' (Sum.elim (z (act2 γ y)) (D.idx5 (domainActionMatrix D γ) y ^ p • z y))) → HasBoundedRepresentative (Y + Y * (β + k * β')) (Sum.elim (fun i => z y i ^ k) (φ y)) := by
  have _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right L) L'.2.1.ne')
  have c1 : (Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℝ) ≤ Y := Nat.cast_le.2 (Nat.card_eq_fintype_card.ge.trans
    ((Subgroup.relIndex_le_of_le_right L L'.2.1.ne').trans L'.2.2))
  refine ⟨fun y t => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, certificateBoxes D (q.out⁻¹ : Γ) (p * k) (ψ · t) y, ⟨fun t => trace cn hEntrywiseAnalytic L L'.1 (h1 t),
    fun f hf => ?_⟩, fun y m β β' exists_injective_family_of_distinct_fibers z0 h => ?_⟩
  · obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨(Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℂ)⁻¹ • c, fun y m => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← slash_eq_self_of_mem cn L hf (q.out⁻¹).2 m, certificateBoxes, hc _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (L (q.out⁻¹).2)) m), dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have := boundedProjective_sum_elim (fun e => pow_ne_zero k hi (congrFun e i)) fun q : Γ ⧸ Γ'.subgroupOf Γ => boundedProjective_pow_div z0 (h _ (q.out⁻¹).2).1
      (pow_ne_zero p (finite_coord_valuations_below_one cn (isAut_unipotent_real (L (q.out⁻¹).2)) m).1) k (h _ (q.out⁻¹).2).2.1 (h _ (q.out⁻¹).2).2.2
    refine boundedProjective_mono ?_ (add_le_add c1 (mul_le_mul_of_nonneg_right c1 exists_injective_family_of_distinct_fibers))
    simpa only [Finset.sum_fn, certificateBoxes, pow_mul] using this

theorem transportModel (lv : Siegel2.FrobeniusGradingExists) (a2 : Siegel2.SecondAuxIndex) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : ProjectiveThetaImageInvariance) (hEntrywiseAnalytic : automorphicFormsClosure) (mu : SubdataAndModularForms.FrobeniusChoiceStatement) (exceptionRateNNReal : SubdataAndModularForms.boundedCoordinateWitness) (up : SubdataAndModularForms.CongruenceLiftOfLevel) (hBoundedPoly : SubdataAndModularForms.BoundedPolynomialForIntegrality)
    (saturation_eq_orbitSet : U.thetaAlgebraicityStatement) (hDim10 : SubdataAndModularForms.coordinateDependenceTransfer) (hDivStep : SubdataAndModularForms.holomorphicQuotientIsModular) (growthBound_scale : SubdataAndModularForms.vanishingAtSmallPointsCriterion) : U.uniformDegreeBoundStatement := by
  intro g
  obtain ⟨M₀, m0, H⟩ := frobeniusData_and (frobeniusData_and (lv g) (mu g)) (frobeniusData_and (exceptionRateNNReal g) (frobeniusData_and (hBoundedPoly g) (saturation_eq_orbitSet g)))
  refine ⟨M₀, m0, fun M M0 coordWeight D₀ n q p b c₁ s₀ g₀ exists_injective_family_of_distinct_fibers p0 hPrimeData => ?_⟩
  obtain ⟨⟨-, -, mu⟩, ⟨height_bound_of_offdiag, exceptionRateNNReal⟩, hBoundedPoly, saturation_eq_orbitSet⟩ := H M M0 coordWeight
  choose constOf hExists16 using degree_bound_statement_holds2
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => constOf e).bddAbove
  obtain ⟨⟨expo4, up⟩, ⟨cd, hDim10⟩, cs, growthBound_scale⟩ := And.intro (up n g q) (And.intro (hDim10 D₀ s₀ n) (growthBound_scale n))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a, pb⟩ := exists_exponents M p (2 * b) n (Fintype.card (Siegel2.SymplecticIndex g)) c₁ expo4 cd cr cs height_bound_of_offdiag
  refine ⟨a, fun D ι r τ B 𝒥 Γ d k s hn hQuarterMin hIntCastMulVec t L hLData sp fr => ?_⟩
  have d0 : 0 < 3 * d := by have := sp.1; omega
  obtain ⟨⟨⟨𝒯, lv⟩, -, mu'⟩, -⟩ := H (M * (3 * d)) (Nat.mul_pos M0 d0) (coordWeight.mul_right _)
  obtain ⟨saturation_eq_orbitSet, so'⟩ := saturation_eq_orbitSet D r τ B q p b 𝒥 Γ B d exists_injective_family_of_distinct_fibers p0 s hIntCastMulVec t hPrimeData L sp
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s hQuarterMin.2.2.2.2.1 hIntCastMulVec rfl (6 * (M * (3 * d)) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := exists_index_lift_mul_level (g := g) (M := M) d0
  obtain ⟨_, _, -, -, sg⟩ := hIntCastMulVec.lieCenter
  obtain ⟨C, C0, hCSpec⟩ := t.norm2
  have eq := t.eqv
  rw [J.trivialOn_one_eq] at sg hCSpec eq
  have h : depth4 D (Γ ⊓ Γ₁) p (2 * b) 𝒥 fun y => Siegel2.thetaConstantAtLevel (M * (3 * d)) (τ y) := ⟨by omega, fun y m e =>
      (mul_pos C0 (pow_pos (sg y m).1.2.det_pos b)).ne (by rw [← hCSpec y m, e]; simp), fun y m => (saturation_eq_orbitSet y m).elim fun _ a => a.2.2.1,
    (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_realSpan_top : D.subspaceSlice ⊤ D.y₀ = D.X) ▸
      (overflow_le_bucket_capacity D ⊤ _ ⟨base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩).2.2.2.2.2.2.2.1,
    (hBoundedPoly D r τ B q p b 𝒥 s hIntCastMulVec t).1 _ d0, fun γ a y m => by
      obtain ⟨δ, d1, d2⟩ := u γ a.2
      have cg : ∀ N c : ℕ, 6 * (M * (3 * d)) ^ 2 = N * c → Siegel2.CongruentMod N δ.1 1 := fun N c e i j =>
        (Int.natCast_dvd_natCast.2 ⟨c, e⟩).trans (d1 i j)
      obtain ⟨σ, -, e⟩ := ((a2 _ _ _ lv).1 δ).1 (mu' δ (cg _ 3 (by ring))) _ (sg y m).1
      refine ⟨σ, by rw [d2 y m, e], ?_⟩
      rw [hPrimeData δ σ _ (sg y m).1 (mu δ (cg _ (27 * d ^ 2) (by ring))) (funext fun i => by
        rw [← hj, e, Pi.smul_apply, hj, Pi.smul_apply])]
      exact eq γ (L.1 a.1) δ (cg _ (2 * (M * (3 * d)) ^ 2) (by ring)) (by simp) d2 y m⟩
  have hz : ∀ T y, SubFamily D T y → totalVariationDistance D τ M b 𝒥 y ≠ 0 ∧ HasBoundedRepresentative ((((B + T + 2) ^ c₁ + 3 * d + 2) ^ height_bound_of_offdiag : ℕ)) (Siegel2.thetaConstantAtLevel (M * (3 * d)) (τ y)) :=
    fun T y x => by
    obtain ⟨n0, w, w0, hWidthBound⟩ := fr 1 (one_mem _) T y x
    rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at n0 hWidthBound
    have n1 : totalVariationDistance D τ M b 𝒥 y ≠ 0 := fun z => n0 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)
    obtain ⟨v, hVPow⟩ := IsAlgClosed.exists_pow_nat_eq (w * 𝒥 y) h.n0
    refine ⟨n1, ?_⟩
    have := (exceptionRateNNReal _ (sg y x.1.1).1 _ (3 * d) (by positivity) d0 ⟨fun z => n1 (funext fun i => by simp [totalVariationDistance, z, exists_injective_family_of_distinct_fibers.ne']), v,
      fun z => mul_ne_zero w0 (h.hJCastNonneg y x.1.1) (by rw [← hVPow, z, zero_pow h.n0.ne']), fun i => isBoundedAlgebraic_of_pow2 (β := (B + T + 2) ^ c₁)
        (by rw [mul_pow, hVPow, mul_assoc]; exact hWidthBound (.inl i)) h.n0 (by positivity)⟩).1
    exact_mod_cast this
  have hWeightEq : ∀ y i, totalVariationDistance D τ M b 𝒥 y i = 𝒥 y * Siegel2.thetaConstantAtLevel (M * (3 * d)) (τ y) (j i) ^ (2 * b) := fun y i => by rw [hj, totalVariationDistance]
  have hCardLayer : Fintype.card (Siegel2.LayeredIndex g (M * (3 * d))) = (M * (3 * d)) ^ Fintype.card (Siegel2.SymplecticIndex g) := by rw [Fintype.card_fun, Fintype.card_fin]
  unfold TransformationBound at fr
  unfold IntegralBasisChange
  rw [J.trivialOn_one_eq]
  generalize totalVariationDistance D τ M b 𝒥 = θ at hz hWeightEq fr ⊢
  obtain ⟨z, e⟩ : ∃ z : Vec2 D.n ℝ → _, ∀ y, Siegel2.thetaConstantAtLevel (M * (3 * d)) (τ y) = z y := ⟨_, fun _ => rfl⟩
  simp only [e] at h hz hWeightEq saturation_eq_orbitSet so'
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  obtain ⟨p1, p2, hStep16, hPowFour2, hPowFive2, hPowSix, hPowSeven4, hPowEight4, hPowNine5, hPbBound, p11⟩ := pb W (by omega)
  have en : domainComplexDimension D ≤ n := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans hn
  have hc : constOf (domainComplexDimension D) ≤ cr := hr ⟨⟨_, Nat.lt_succ_of_le en⟩, rfl⟩
  have hDLeW : d ≤ W := by omega
  have L₂ : GradingRep D (Γ ⊓ Γ₁) (W ^ a₁) := ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L₁.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_trans (Nat.mul_le_mul (L.2.2.trans (by omega)) (L₁.2.2.trans (Nat.pow_le_pow_left (by
      have : 6 * (M * (3 * d)) ^ 2 ≤ 6 * (M * (3 * W)) ^ 2 := by gcongr
      omega) _))) p1)⟩
  have scaleChain : ∀ Q ≤ W ^ a₄, Condition D.X 1 z (domainComplexDimension D) (W ^ a₂) Q (W ^ a₆ : ℕ) := fun Q hQ => h.scaleChain (S := {y | SubFamily D (W ^ a₅) y})
    (fun j N f f1 f2 => (hDim10 D ι B _ _ _ N f s hn hQuarterMin L₂ f1 f2).trans (le_trans (by
      rw [mul_assoc _ (p ^ n)]
      refine Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left (show _ ≤ p * (j + 1) by rw [mul_add]; omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p0 en)) (Nat.mul_le_mul_right _ p2)))
    (fun y x => ⟨x.1.1, boundedProjective_mono (hz _ y x).2 (Nat.cast_le.2 (le_trans (by
      have : B + W ^ a₅ + 2 ≤ W + W ^ a₅ := by omega
      gcongr) hPowSix))⟩)
    fun j l f f1 f2 => growthBound_scale D B hn s hQuarterMin.2.2.2.2.1 _ _ _ f L₂ f1 fun y x => f2 y (ModularFunctionBounds.GaloisTransferData.mono27 x (le_trans
      (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left p (l.trans hQ); omega) _) hPowFive2))
  have theta_structure_properties := (Nat.pow_le_pow_right (by omega) hc).trans hStep16
  obtain ⟨δ, m, 𝒟, e1, e2, hDeltaSpec⟩ := hExists16 (domainComplexDimension D) _ _ D.X z _ _ (Nat.cast_nonneg _) (scaleChain _ (by omega)) saturation_eq_orbitSet
  have hDeltaLe : δ ≤ W ^ a₃ := by omega
  have hKLeW : k ≤ W := by omega
  have hCardLe : Fintype.card (Siegel2.LayeredIndex g (M * (3 * d))) ≤ W ^ a₇ := hCardLayer ▸ le_trans (by gcongr) hPowSeven4
  obtain ⟨N, n1, ψ, r1, r2, hPowLe45⟩ := h.gen (k := k) (ρ := W ^ a₉) (β := (W ^ a₈ : ℕ)) (β' := (W ^ a₀ : ℕ)) (scaleChain _ le_rfl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (le_trans (by gcongr) ((Nat.le_add_left _ _).trans hPowFour2)) (fun j => (boundedPoly_of_coeff_bounds (hDeltaSpec j).1 (hDeltaSpec j).2.1).mono (by
      have := le_trans (Nat.add_le_add (Nat.mul_le_mul hCardLe hDeltaLe) ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left hCardLe _) _) _) _).trans (Nat.pow_le_pow_right (by omega) hc))) hPowEight4
      exact_mod_cast this)) e2
    (le_trans (by gcongr <;> omega) hPowNine5) (by exact_mod_cast (Nat.le_add_right _ _).trans hPbBound)
    (by exact_mod_cast (Nat.le_add_left _ _).trans hPbBound) fun f g φ => hDivStep D _ _ _ _ f g φ s (J.hundred_le_lam g₀ hQuarterMin) L₂
  obtain ⟨φ, f1, f2⟩ := exists_bounded_basis_degree_of_modular (z := θ) cn hEntrywiseAnalytic L.1 L₂ r1 fun f hf => by
    obtain ⟨degreeIndex, i, P, Q, hPSpec, hQSpec, hEvalSpec, hRepresentation⟩ := so' k f hf
    exact r2 f (mem_coefficientSpace_iff2.1 hf).1 i Q hQSpec hEvalSpec fun j => (hDeltaSpec j).2.2 _ _ i P Q degreeIndex hPSpec hQSpec hEvalSpec hRepresentation
  refine ⟨N, hW ▸ n1.trans ((Nat.le_add_right _ _).trans p11), φ, f1, fun T y _ x => boundedProjective_mono (f2 y x.1.1 _ _ (by positivity)
    (hz T y x).1 fun γ a => ⟨(hz T _ (subFamily_arithmeticAction (L.1 a) x)).1, ?_, fr γ a T y x⟩) (show ((W ^ a₁ : ℕ) + (W ^ a₁ : ℕ) * ((W ^ a₀ : ℕ) +
      (2 * b : ℕ) * (k + δ) * (((B + T + 2) ^ c₁ + 3 * d + 2) ^ height_bound_of_offdiag : ℕ) + k * (B + T + 2) ^ c₁) : ℝ) ≤ _ from ?_)⟩
  · have x' := subFamily_arithmeticAction (L.1 a) x
    obtain ⟨-, w, w0, hWidthBound⟩ := hPowLe45 _ x'.1.1 _ (hz T _ x').2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hz T _ x').1
    refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), w, w0, ?_⟩
    rintro (i | i)
    exacts [by rw [Sum.elim_inl, hWeightEq]; exact hWidthBound (.inl (j i)), hWidthBound (.inr i)]
  · have hWLeSum : W ≤ B + T + k + 2 := by omega
    have hSumLe : B + T + 2 ≤ B + T + k + 2 := by omega
    have hFirstLe := hDLeW.trans hWLeSum
    have hKLeHalf := hKLeW.trans hWLeSum
    have hPowLeHalf := hDeltaLe.trans (Nat.pow_le_pow_left hWLeSum a₃)
    exact_mod_cast le_trans (by gcongr)     ((Nat.le_add_left _ _).trans (pb (B + T + k + 2) (by omega)).2.2.2.2.2.2.2.2.2.2)

end PureShimura2.SubdataAndModularForms.IsFreeSeparatingTheta
