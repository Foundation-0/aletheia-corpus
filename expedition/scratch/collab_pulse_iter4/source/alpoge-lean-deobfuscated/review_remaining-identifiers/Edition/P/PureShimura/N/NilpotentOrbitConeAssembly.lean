/- Reading edition
Combines adapted bases, bounded imaginary orbit estimates, and rational eigenprojections
to produce cone data along an ultrafilter for nilpotent orbits in a matrix Lie algebra
setting.
-/

import P.PureShimura.D.DegenerationStatementAssembly
import P.PureShimura.S.SplitGadgetEigenvalueNodes

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
def withinBounds (𝔮 : Submodule ℝ G) (w : G) : Prop := w ∈ 𝔮 ∧ (∀ z ∈ 𝔮, IsAdInvariant z (ev w 2)) ∧
  ∀ v, (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0
omit [TopologicalSpace G] [FiniteDimensional ℝ G] in
theorem quintic_ad_annihilates {w : G} (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) (v : G) :
    (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0 :=
  f (LinearMap.ker _) (fun c x a b => by
    simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, lie_smul, lie_sub, lie_add, b]
    linear_combination (norm := module) a • x) trivial
namespace IsLimitData
variable (M : IsLimitData κ θ ex X p T)
include M
variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, IsAdInvariant u S) (left_combined_of_linear_input : IsAdInvariant z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * cartanInnerProduct κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ cartanInnerProduct κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → cartanInnerProduct κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → cartanInnerProduct κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub left_combined_of_linear_input red

variable [T2Space G]
theorem main' {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : firstRadius ρ φ₁) (hRespectsZero : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      IsSplitGadget (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∃ a, withinBounds (weightFiltration6 bs a 0) w ∧ ∀ k, IsInvariantSubmodule ρ (U k) ∧ ∃ w', U k = ev w' 2 ∧ withinBounds (weightFiltration6 bs a 0) w') ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ ArithmeticComputability κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ ArithmeticComputability κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ cartanInnerProduct κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, hProp, hBinaryEquiv, hSupportedSubalg⟩ := M.uniform_genus_bound_of_auxiliaries bs 𝒰 c0 h0 sub left_combined_of_linear_input red
  have P := M.cartanDecompositionPoint x₀ m0
  obtain ⟨r, e, b, hRProp, O, E, hBProp, hb, e0, id⟩ := M.eventual_base_mem R F D (fun b φ v m => mem_weightSubmodule_iff.2 fun i n =>
    mem_weightSubmodule_iff.1 m i fun k => n (hRespectsZero φ v i k)) m0
  obtain ⟨l1, hEventually⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (hBinaryEquiv.mono fun _ => And.left)
  have hXZeroProp := hSupportedSubalg x₀ m0 z0 r b e hBProp (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have degree_blockSum_ge := fun k => O.degree_blockSum_ge P E (σ k)
  have normExponent : Monotone fun k => ev (Frame2.corootSum e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have hEvMem : ∀ k i, e i ∈ ev (Frame2.corootSum e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [mem_realSpan_adjoin, O.lie_corootSum_e, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (Frame2.corootSum e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨mem_realSpan_adjoin.2 (degree_blockSum_ge k).top, sum_mem fun i _ => hXZeroProp i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  have ok : ∀ k, withinBounds (weightFiltration6 bs a 0) (Frame2.corootSum e (θ x₀ ∘ e) (σ k)) := fun k => ⟨sum_mem fun i _ => smul_mem _ _
    (add_neg_cancel (b i) ▸ F.monoElt _ _ _ (hb i).2.2.1 _ (hb i).2.2.2), (id k).1, quintic_ad_annihilates fun _ => E.top_le_of_eigen_mem _⟩
  obtain ⟨B, hB⟩ := M.curve_point_gives_solution m0 (degree_blockSum_ge r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (Frame2.corootSum e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, degree_blockSum_ge r, fun P => E.top_le_of_eigen_mem _, normExponent, ?_, rfl, ⟨a, ok r, fun k => ⟨(id k).2, _, rfl, ok k⟩⟩, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      eventually_mem_cone_zero P two_pos ((degree_blockSum_ge (k + 1)).scaleParameter P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [mem_realSpan_adjoin, Frame2.corootSum, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, hEvMem] at n
    exact n.false
  · simpa [t0.ne'] using cone_sum_nonneg (N := fun _ : Unit => t • N) (fun _ => (degree_blockSum_ge (k + 1)).up P (degree_blockSum_ge r) (normExponent h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, hEstimate13⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ weightFiltration6 bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ weightFiltration6 bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, hYProp2⟩ := ((lim.eventually ((M.lt _ fun y h => exists_decomp4 (M.cartanDecompositionPoint y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨hYProp2, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have hBRange : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨grade_mem_range_of_ne_zero P.toIsZeroWeightSupported F D _ _ (hb i).2.2 (hb i).2.1,
    grade_mem_range_of_ne_zero P.toIsZeroWeightSupported F D _ _ (theta_mem_gradedPiece_neg P.toIsZeroWeightSupported (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have hEventuallyMem : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (Frame2.corootSum e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [hEstimate13, t1.eventually hBinaryEquiv] with q h1 h2 k i n
    refine ⟨M.degree_closure_realization _ _ ((id k).1 _ h1.1) _ ((hEvMem k i).2 n), hSupportedSubalg _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) hBProp
      (fun i => ⟨(hb i).1, M.exp_mem_graded (F.degree_closure_realization h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.theta_exp_equivariant] using M.exp_mem_graded (F.degree_closure_realization h1.1) e0
  have hLeadAll := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (hProp _ (hBRange _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (hProp _ (hBRange _).1 _ (hBRange i).1 (hBProp h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => hEventuallyMem.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.exp_zero_apply, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [hEstimate13, hEventuallyMem, hLeadAll, t1.eventually hBinaryEquiv, t1.eventually (l1.eventually hO), t1.eventually hEventually]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 h6
  have k := M.sigma_equivariant q.2 _ _ _ (M.algebraic_of_fiber_relation x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) hRProp fun i => Real.exp_pos _)
  refine ⟨_, h5, h6, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.exp_mem_graded (F.degree_closure_realization h1.1) e0)
  have u1 := fun i => g2 _ _ (M.exp_mem_graded (F.degree_closure_realization h1.1) (hb i).2.2)
  have hEach6 := fun i => g2 _ _ (M.exp_mem_graded (F.degree_closure_realization h1.1) (theta_mem_gradedPiece_neg P.toIsZeroWeightSupported (hb i).2.2))
  have hPsiNeg : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (hBRange i).1 _ (hBRange i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, hEach6, hPsiNeg, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end IsLimitData
end PureShimura2.N.A
namespace PureShimura2.N.NilpotentOrbitDegeneration
open Matrix Complex Filter Topology PureShimura2.L
open NormedSpace (exp)
def TaggedIndex (D : Datum2) (B : ℝ) (Y : Vec2 D.n ℝ) : Prop := ∀ x ∈ D.X, ∃ y, D.IsAdjointDomainShift (I • permutationTags Y) x y ∧ (y + (2 : ℝ)⁻¹ • Y) ⬝ᵥ D.twistedKillingForm x *ᵥ (y + (2 : ℝ)⁻¹ • Y) ≤ B
variable {D : Datum2} {m : ℕ} {N : Fin m → Vec2 D.n ℤ}
theorem exists_adapted_basis4 (s2 : Siegel2.WeightedMaximum) (P : IntGL D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (Vec2 D.n ℝ))
    (χ : Vec2 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ x i, bs.repr x i = (hgZero2 ℝ P⁻¹ *ᵥ x) i) ∧ (∀ φ x i, bs.repr x i = 0 → bs.repr (rho2 D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.IntegralChangeOfBasis P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.cartanInnerProduct (killingBilin D) (twistTerm D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.cartanInnerProduct (killingBilin D) (twistTerm D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.cartanInnerProduct (killingBilin D) (twistTerm D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.cartanInnerProduct (killingBilin D) (twistTerm D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, b1, hBasisSpec⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (Vec2 D.n ℝ), (∀ x i, bs.repr x i = (hgZero2 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = hgZero2 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (cast_integral_matrix_inv_products P).1 (cast_integral_matrix_inv_products P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.IntegralChangeOfBasis P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, b1, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : hgZero2 ℝ P⁻¹ = realMatrix (hgZero2 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [b1, e] at h ⊢
    refine (congrFun ((realMatrix_mulVec_cast _ _).trans (congrArg countable_algebraicClosure_rat (functional_comp_realMatrix_mulVec φ _ x).symm)) i).trans ?_
    rw [countable_algebraicClosure_rat, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.cartanInnerProduct (killingBilin D) (twistTerm D y) (hgZero2 ℝ P *ᵥ a) v = a ⬝ᵥ ((hgZero2 ℝ P)ᵀ * D.twistedKillingForm y * hgZero2 ℝ P) *ᵥ hgZero2 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [mk_eq_of_eventuallyEq, mulVec_mulVec, mul_assoc, (cast_integral_matrix_inv_products P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have hMulVec := fun v => k (hgZero2 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (hgZero2 ℝ P), (cast_integral_matrix_inv_products P).1, one_mulVec] at hMulVec
  simp only [b1, hBasisSpec]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (hMulVec x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((hMulVec v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (hgZero2 ℝ P⁻¹), (cast_integral_matrix_inv_products P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (hgZero2 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

theorem auxHeight_holds : auxHeight2 D := complexDimension2 level_three_special_set_spec_holds integral_grading_basis scaled_integrality_transitivity_holds MatrixExponential.exp_properties
  (LocalExponentialSurjectivity.main_reduction2 bounded_frobenius_prime_holds domain_automorphism_properties3 (HolomorphicSliceChart.relfinrank_bounds_of_orbit_card bounded_frobenius_prime_holds domain_automorphism_properties3) MatrixExponential.exp_properties)
section
variable {x₀ E w : Vec2 D.n ℝ} (M : auxHeight2 D) (m0 : x₀ ∈ D.X) (T : A.IsSplitGadget (twistTerm D x₀) x₀ E w)
include M m0 T
variable (hN : ∀ j, countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ A.ev w 2)
include hN
theorem nilpotent_triple_products_vanish (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.exists_fourth_roots (hN i) (hN j)
  have b := (hEstimate13 M m0 T (hN i) (hN j) (hN k)).1
  rw [ad_cast_eq_map, ad_cast_eq_map, ad_cast_eq_map, ← map_mul, ← map_mul] at b
  rw [ad_cast_eq_map, show countable_algebraicClosure_rat (matrixCentralizer (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (hRelation3 : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → TaggedIndex D B (∑ j, t j • countable_algebraicClosure_rat (matrixCentralizer (N j))))
include hRelation3
theorem pos' (ev : MatrixExpFacts) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.IsAdjointDomainShift (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j)
  have b : ∑ j, (z j).im • countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ A.ev w 2 ∧ _ := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), hRelation3 _ h⟩
  rw [complex_combination_decomp]
  generalize ∑ j, (z j).re • countable_algebraicClosure_rat (matrixCentralizer (N j)) = S at a
  generalize ∑ j, (z j).im • countable_algebraicClosure_rat (matrixCentralizer (N j)) = Y at b
  obtain ⟨y, k, -⟩ := b.2 x hx
  have c : ad D.L ℂ (permutationTags S) *ᵥ permutationTags Y = 0 := (complexAdjoint_complexify S Y).trans ((congrArg permutationTags (T.exists_fourth_roots a b.1)).trans (map_zero (complexifyLinear _)))
  have e : D.e2 (permutationTags S + I • permutationTags Y) = D.e2 (permutationTags S) * D.e2 (I • permutationTags Y) := (congrArg quadraticExp (ad_add _ _)).trans (truncExp_add_of_commute
    (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, mulVec_smul, c, smul_zero, ad_zero]))
    (by simp only [ad_smul, Matrix.mul_smul, Matrix.smul_mul, (hEstimate13 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [ad_smul, Matrix.mul_smul, (hEstimate13 M m0 T a a b.1).2, smul_zero]))
  have := transport6 (g := D.e2 (I • permutationTags Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (hEstimate13 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem hFactorCond (idealUnit : domainAutomorphismProperties) (hFinite37 : AlgebraicDerivativeBounds) {K : Set (Vec2 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.IsAdjointDomainShift (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := hFinite37 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b : ∑ j, t j • countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ A.ev w 2 ∧ True := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), trivial⟩
  obtain ⟨y', k', q⟩ := hRelation3 t h x (cp.2 hx)
  rw [isAutomorphism_of_congruence] at k
  obtain rfl := (((idealUnit D).2.2 x (cp.2 hx)).2.2.2 _ y ((idealUnit D).1 _ (by
    rw [ad_smul, smul_pow, pow_three' (ad D.L ℂ _), (hEstimate13 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • countable_algebraicClosure_rat (matrixCentralizer (N j)) from
    funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

end
def WeightControlled (D : Datum2) (w : Vec2 D.n ℝ) : Prop := ∃ x₀ ∈ D.X, EntrywiseAnalyticAt.G.IsSplitGadget D.L x₀ ((2 : ℝ)⁻¹ • w) ∧ ∃ E, A.IsSplitGadget (twistTerm D x₀) x₀ E w
theorem exists_ultrafilter_cone_data (P : IntGL D.n) {c : ℝ} (c0 : 0 < c) (𝒰 : Ultrafilter (Vec2 D.n ℝ)) (h : ∀ᶠ y in (𝒰 : Filter _), D.IntegralChangeOfBasis P c y) :
    ∃ (J : Set (Fin D.n)) (𝔮 : Submodule ℝ (Vec2 D.n ℝ)) (m : ℕ) (w : Option (Fin m) → Vec2 D.n ℝ) (S : Fin m → Vec2 D.n ℝ)
      (C : Set (Vec2 D.n ℝ)) (B : ℝ), (∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (hgZero2 ℝ P⁻¹ *ᵥ x) i = 0) ∧ m ≤ D.n ∧ WeightControlled D (w none) ∧
      (∀ o, A.withinBounds 𝔮 (w o) ∧ A.ev (w o) 2 ≤ A.ev (w none) 2 ∧ ∃ V, project2 V = A.ev (w o) 2) ∧
      (∀ j, S j ∈ A.ev (w (some j)) 2 ∧ ∀ᶠ Y in 𝓝 (S j), Y ∈ A.ev (w (some j)) 2 → Y ∈ C) ∧
      (∀ (κ : Type) [Fintype κ] (Y : κ → Vec2 D.n ℝ) (t : κ → ℝ), (∀ k, Y k ∈ C) → (∀ k, 0 ≤ t k) → TaggedIndex D B (∑ k, t k • Y k)) ∧
      ∀ᶠ y in (𝒰 : Filter _), ∃ x ∈ D.X, ‖x‖ ≤ B ∧ ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j) ∧ D.IsAdjointDomainShift (I • permutationTags (∑ j, t j • S j)) x y := by
  have M : auxHeight2 D := auxHeight_holds
  obtain ⟨φ, R⟩ := mem_roots_map_of_eval_eq_zero (D := D)
  obtain ⟨bs, χ, C, b1, hRespectsZero, h0, hBsProp⟩ := exists_adapted_basis4 Siegel2.weighted_maximum_estimate P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, -, T, hTProp, normExponent, v0, vr, ⟨a, ok, hAProp⟩, hs, hRelation3, fin⟩ := M.main' bs 𝒰 c0 h0 (S := ⊤) (z := 0)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (h.mono fun y k => ⟨k.1, trivial, hBsProp y k⟩) R hRespectsZero
  obtain ⟨p1, p2, -, hPSpec⟩ := T.half_ad_spec (M.cartanDecompositionPoint x₀ m0) rfl hTProp
  choose hAProp u u1 hEach6 using hAProp
  have e := fun k => rationalPart_eq_of_defined (hAProp k)
  obtain ⟨m, N, k, c, a1, a2, a3⟩ := RationalApproximation2.cone2 _ r (fun k => hbStep (V k)) s (fun k => interior (O k)) (fun _ _ u _ v => normExponent u v)
    (le_bot_iff.1 (realSpan_le_realSpan_iff.1 ((e 0).le.trans (v0.le.trans bot_le)))) fun i u =>
      ⟨(e _).ge (hs i u).1.1, fun n => (hs i u).2.1 ((e _).le n), interior_mem_nhds.2 (hs i u).2.2.1⟩
  refine ⟨{i | a (some i) < 0}, A.weightFiltration6 bs a 0, m, fun o => o.elim w fun j => u (k j + 1), fun j => countable_algebraicClosure_rat (matrixCentralizer (N j)), A.ArithmeticComputability (killingBilin D) (twistTerm D x₀) x₀ w 0,
    max B (‖x₀‖ + 1), fun x => A.mem_weightSubmodule_iff.trans (forall_congr' fun i => by rw [b1, ← not_lt]; exact not_imp_not), by
      simpa using a1.fintype_card_le_finrank, ⟨x₀, m0, ⟨mem_periods_of_mem_domain m0, p1, ?_, mulVec_injective (funext fun v => ?_)⟩, E, T⟩,
    fun o => o.rec ⟨ok, le_rfl, _, (e r).trans vr⟩ fun j => ⟨hEach6 _, (u1 _).ge.trans ((normExponent (a2 j).1).trans vr.le), _, (e _).trans (u1 _)⟩,
    fun j => ⟨(u1 _).le (a2 j).2.1, ?_⟩, fun κ _ Y t hY ht x hx => (hRelation3 x hx _ (A.cone_sum_nonneg hY ht)).imp fun y q =>
      ⟨q.1, ((mk_eq_of_eventuallyEq _ _ _).ge.trans q.2).trans (le_max_left _ _)⟩, (fin _ k c (fun j => ⟨(a2 j).1, (a2 j).2.2.2.1,
        fun v u => (a2 j).2.2.2.2 v ((e _).ge u.1)⟩) 0 _ (Metric.closedBall_mem_nhds x₀ one_pos)).mono
      fun y ⟨x, u1, hEach6, _, Y, u4, hYMem, hYProp⟩ => ⟨x, hEach6, (norm_le_of_mem_closedBall u1).trans (le_max_right _ _), _, hYMem,
        a3 Y ((e _).ge u4.1) ▸ hYProp⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact hPSpec v
  · obtain ⟨t, t0, q⟩ := (a2 j).2.2.1
    exact ((continuous_const_smul t).continuousAt.eventually (mem_interior_iff_mem_nhds.1 q)).mono fun Y a b =>
      (hs _ (a2 j).1).2.2.2 Y ((u1 _).ge b) t t0 a
end PureShimura2.N.NilpotentOrbitDegeneration
namespace PureShimura2.EntrywiseAnalyticAt.G
open Matrix Filter Topology PureShimura2.L NormedSpace
theorem exists_rational_eigenprojections {D : Datum2} {x h : Vec2 D.n ℝ} (t : IsSplitGadget D.L x h) {X : Vec2 D.n ℚ} (hX : countable_algebraicClosure_rat X ∈ traceOrthogonalCenter D.L h)
    (e : ∀ u ∈ LaurentPoly D.L h 1, ad D.L ℝ (countable_algebraicClosure_rat X) *ᵥ u = u) : ∃ π : Fin 5 → SquareMatrix D.n ℚ,
    (∀ E : Fin 5 → SquareMatrix D.n ℝ, (∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (countable_algebraicClosure_rat X) * E i = (auxNode i : ℝ) • E i) ↔ E = fun i => realMatrix (π i)) ∧
    (∀ u, countable_algebraicClosure_rat u ∈ LaurentPoly D.L h 1 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.EquivariantBasisChanges D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  have hx := t.mem
  obtain ⟨g, g', hg, eg, hGProp⟩ := t.exists_conjugate_eq hX e
  have hReverseMulOne := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hg.periodPoints2 eg hx).2 (ad_transpose_twisted_killing (h := countable_algebraicClosure_rat X) (hg.periodPoints2 eg hx) (by
    rw [hGProp, hg.twistMatrix eg, mulVec_mulVec, mul_assoc, hReverseMulOne, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = auxNode i := fun s m => by
    obtain ⟨v, v0, hVProp⟩ := c.norm_charpoly_root_le s m
    have h2 := (hg.inv2 eg).monoElt (countable_algebraicClosure_rat X) v
    rw [hVProp, mulVec_smul, hGProp, mulVec_mulVec h, hReverseMulOne, one_mulVec] at h2
    exact t.exists_eq_weight_of_mem_eigenspace (mem_eigenspace_iff3.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (auxNode i) • c.E (auxNode i) := fun f =>
    (c.ext f (∑ i, f (auxNode i) • fun x : ℝ => if x = auxNode i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [auxNode_injective.eq_iff]).trans (by simp only [map_sum, map_smul, RestIndex.E])
  let ι : SquareMatrix D.n ℚ →+* SquareMatrix D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have hMapRatSmul : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (auxNode i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((auxNode i - auxNode j)⁻¹ : ℚ) : ℝ) • (id - (auxNode j : ℝ) • 1)) fun j _ =>
        ⟨(auxNode i - auxNode j)⁻¹ • (ad D.L ℚ X - auxNode j • 1), by
          show _ = c.F _
          rw [hMapRatSmul, map_sub, hMapRatSmul, map_one, map_smul, map_sub, map_smul, map_one, c.id, ad_rat_cast_real]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (auxNode i : ℝ) - auxNode j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (auxNode_injective.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (auxNode_injective.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun E => ⟨fun ⟨a, b⟩ => funext fun i => mulVec_injective (funext fun v => ?_), ?_⟩, fun u ha => ?_, inj ?_,
    fun i j => inj ?_, fun s s0 => ?_⟩
  · have k : ∀ j, ad D.L ℝ (countable_algebraicClosure_rat X) *ᵥ E j *ᵥ v = (auxNode j : ℝ) • E j *ᵥ v := fun j => by rw [mulVec_mulVec, b, smul_mulVec]
    have := congrArg (c.E (auxNode i) *ᵥ · *ᵥ v) a
    simp only [sum_mulVec, mulVec_sum, one_mulVec] at this
    rw [show realMatrix (π i) = _ from hπ i, ← this, Finset.sum_eq_single i (fun j _ n =>
      c.projector_mulVec_eq_zero_of_ne (k j) (Rat.cast_injective.ne (auxNode_injective.ne n))) (by simp), c.proj_mulVec_of_eigen (k i)]
  · rintro rfl
    refine ⟨?_, fun i => mulVec_injective (funext fun v => ?_)⟩
    · rw [← map_one c.F, hF]
      exact Finset.sum_congr rfl fun i _ => (hπ i).trans (one_smul _ _).symm
    · beta_reduce
      rw [← mulVec_mulVec, smul_mulVec, show realMatrix (π i) = _ from hπ i, c.mulVec_proj_eigen]
  · have := c.proj_mulVec_of_eigen (a := auxNode 4) ((e _ ha).trans (by rw [show auxNode 4 = 1 by norm_num [auxNode], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from realMatrix_mulVec_cast _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, RestIndex.E, RestIndex.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, auxNode_injective.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_ad_preserves_domain D ((-2 * Real.log s) • countable_algebraicClosure_rat X)
  rw [ad_smul, show (-2 * Real.log s) • ad D.L ℝ (countable_algebraicClosure_rat X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMapRatSmul, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [auxNode, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (countable_algebraicClosure_rat z)
    rw [show ι α *ᵥ _ = _ from realMatrix_mulVec_cast _ _, ad_rat_cast_real, ad_rat_cast_real] at this
    rw [map_mul, map_mul]
    exact this

end PureShimura2.EntrywiseAnalyticAt.G
