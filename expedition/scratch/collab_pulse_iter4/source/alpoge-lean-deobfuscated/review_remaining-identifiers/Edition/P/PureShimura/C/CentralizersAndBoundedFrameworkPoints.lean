/- Reading edition
Studies centralizers of rational subspaces under adjoint actions, scales denominator data,
and combines boundedness assumptions to produce small integral vectors and points with
polynomially bounded Killing pairing.
-/

import P.PureShimura.C.CentralizersAndComplexifiedSubspaces
import P.PureShimura.G.GaloisFixingSubgroupsAndLevels
import P.PureShimura.P.PolynomialBoundArithmeticForDescent

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.E.Estimates31 Siegel2.FrobeniusProjectiveFiltration
open Top (CoordDual boundedSubspaceWithPrime)
variable {D D' D'' : Datum2} {U V W Z : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {N N' : ℕ} {t : Vec2 D.n ℤ}

theorem exists_uniform_bound_of_finite {ι : Type} {s : Set ι} (h : s.Finite) {P : ι → ℕ → Prop} (k : ∀ a ∈ s, ∃ c, P a c) : ∃ c, ∀ a ∈ s, ∃ c' ≤ c, P a c' := by
  choose! f hf using k
  exact (h.image f).bddAbove.imp fun c b a u => ⟨_, b ⟨a, u, rfl⟩, hf a u⟩
theorem castVec_nsmul (a : Vec2 D.n ℤ) : matrixCentralizer (N • a) = (N : ℚ) • matrixCentralizer a := funext fun i => by simp [matrixCentralizer]
theorem level_mul (h : D.PrimePowerOrbitLocalSpec U N) (p : 0 < N') : D.PrimePowerOrbitLocalSpec U (N' * N) := ⟨Nat.mul_pos p h.1, fun a => (h.2 a).elim fun b u =>
  ⟨N' • b, castVec_nsmul b ▸ U.smul_mem _ u.1, fun x v => by
    rw [castVec_nsmul, Nat.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, u.2 x v, smul_zero]⟩⟩
theorem level_sup (h : D.PrimePowerOrbitLocalSpec U N) (h' : D.PrimePowerOrbitLocalSpec V N) (d : D.shiftDerivation U = U) (c : V ≤ D.lieCenter U) : D.PrimePowerOrbitLocalSpec (U ⊔ V) N := ⟨h.1, fun a => by
  obtain ⟨b, b1, b2⟩ := h.2 a
  obtain ⟨b', c1, c2⟩ := h'.2 a
  have o : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v = 0 := fun u p v q => Rat.cast_eq_zero.1 ((PrimeFiltrationFamily.killing_pairing_rat_cast_real u v).symm.trans
    (DomainOrbitGeometry.killing_orth_centralizer d _ (cast_mem_realSpan p) _ (cast_mem_realSpan (c q))))
  have e : matrixCentralizer (b + b') = matrixCentralizer b + matrixCentralizer b' := funext fun _ => Int.cast_add _ _
  refine ⟨b + b', e ▸ Submodule.add_mem_sup b1 c1, fun x m => ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  have := killing_symm (L := D.L) u (matrixCentralizer b')
  simp only [e, sub_dotProduct, add_dotProduct, mulVec_add, dotProduct_add] at b2 c2 ⊢
  linarith [b2 u p, c2 v q, o _ b1 v q, o u p _ c1]⟩
theorem ad_mulVec_endo_eq_zero {ω : SquareMatrix D.n ℚ} (h : ω ∈ adCentralizer D.L ℚ) {a z : Vec2 D.n ℚ} (u : ad D.L ℚ a *ᵥ z = 0) : ad D.L ℚ a *ᵥ ω *ᵥ z = 0 := by
  rw [mulVec_mulVec, ← mem_centralizer_iff3.1 h, ← mulVec_mulVec, u, mulVec_zero]
theorem toFamily_le_centralizer (h : U ≤ D.lieCenter V) : toFamily2 D U ≤ D.lieCenter V := toFamily_le_iff.2 fun _ u _ v => mem_centralizer_iff2.2 fun b w => ad_mulVec_endo_eq_zero u (mem_centralizer_iff2.1 (h v) b w)
theorem centralizer_toFamily_eq : D.lieCenter (toFamily2 D U) = D.lieCenter U := le_antisymm (le_centralizer_comm (le_commutantSpan.trans (le_centralizer_comm le_rfl))) (le_centralizer_comm (toFamily_le_centralizer (le_centralizer_comm le_rfl)))
theorem commutatorPreimage_bot_eq_centralizer : commutatorPreimage D U ⊥ = D.lieCenter U := rfl
theorem le_toFamily_inf_of_ker_ad (f : CoordDual D W) (o : D.TorsionMatrixCompatibility W x) (o' : D.TorsionMatrixCompatibility Z x) {A : Set (Vec2 D.n ℚ)} (l : A ⊆ W)
    (z : ∀ v, v ∈ Z ↔ ∀ a ∈ A, ad D.L ℚ a *ᵥ v = 0) : Z ≤ toFamily2 D (Z ⊓ W) := fun v m => by
  have c : ∀ ω ∈ adCentralizer D.L ℚ, ∀ v ∈ Z, ω *ᵥ v ∈ Z := fun ω u v m => (z _).2 fun a k => ad_mulVec_endo_eq_zero u ((z v).1 m a k)
  obtain ⟨v', v1, v2⟩ := exists_killing_orthogonal_projection _ (fun _ => PrimeFiltrationFamily.trace_form_nondegenerate (commutantSpan_preserves_admissible (compatible_inf o' o))) v
  have v3 : v - v' ∈ Z := sub_mem m ((toFamily_le_iff (U := Z ⊓ W)).2 (fun ω u a k => c ω u a k.1) v1)
  refine sub_eq_zero.1 (PrimeFiltrationFamily.trace_form_nondegenerate (DomainOrbitGeometry.top_compatible o.1) trivial fun b k => (toBilin'_apply' _ _ _).symm.trans ((f.2.trans
    ((Submodule.span_le (p := LinearMap.ker (toBilin' (killingMatrix2 D.L ℚ) (v - v')))).2 ?_)) k)) ▸ v1
  rintro _ ⟨ω, u, b, k, rfl⟩
  replace u := mem_centralizer_iff3.2 u
  obtain ⟨r, r1, r2⟩ := exists_killing_orthogonal_projection W (fun _ => PrimeFiltrationFamily.trace_form_nondegenerate o) (ω *ᵥ (v - v'))
  simp only [sub_dotProduct _ r, sub_eq_zero] at r2
  obtain rfl : r = 0 := PrimeFiltrationFamily.trace_form_nondegenerate (compatible_inf o' o) ⟨(z r).2 fun a m => PrimeFiltrationFamily.trace_form_nondegenerate o (o.2.1 a (l m) r r1) fun d n => by
    rw [killing_ad_mulVec_left, ← r2 _ (o.2.1 a (l m) d n), ← killing_ad_mulVec_left, (z _).1 (c ω u _ v3) a m, zero_dotProduct], r1⟩ fun d n => by
      rw [← r2 d n.2, killingForm_centralizer_symm u, v2 _ (commutant_preserves_span u d (le_commutantSpan n))]
  exact (toBilin'_apply' _ _ _).trans ((killingForm_centralizer_symm u _ _).symm.trans ((r2 b k).trans (zero_dotProduct _)))
theorem le_partner_of_centralizer_point (d : D.shiftDerivation U = U) (l : U ≤ D.partner y) (hy : y ∈ D.X) (o : D.TorsionMatrixCompatibility (D.lieCenter U) x) (w : x - y ∈ project2 (D.lieCenter U))
    (p : LinearGroup.RationalSlTwoFrame D (D.lieCenter U) t x) (g : ∀ a ∈ hScaledBound D U t, ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) : U ≤ D.partner x := by
  have m := admissible_minimal_subspace o.1
  have n := fun a u => mem_commutatorPreimage_iff.1 (partner_le2 (commutatorPreimage_admissible o) (x := a) u)
  have k : ∀ u ∈ U, ∃ c ∈ hScaledBound D U t, u - c ∈ D.partner x := fun u v => by
    obtain ⟨a, a1, c, c1, rfl⟩ := Submodule.mem_sup.1 (partner_le2 (V := D.partner x ⊔ D.lieCenter U) ⟨hy, fun a u b w => by
      obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
      obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
      rw [ad_add, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_antisymm a' b, add_assoc]
      exact Submodule.add_mem_sup (m.2.1 a p b q) (add_mem (n a p b' q') (add_mem (neg_mem (n b q a' p')) (o.2.1 a' p' b' q'))),
      sub_sub_cancel x y ▸ realSpan_sup.ge (sub_mem (Submodule.mem_sup_left m.2.2) (Submodule.mem_sup_right w))⟩ (l v))
    refine ⟨c, ⟨c1, (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 ?_)⟩, by rwa [add_sub_cancel_right]⟩
    have := mem_centralizer_iff2.1 p.1 _ v
    rwa [ad_add, add_mulVec, mem_centralizer_iff2.1 ((CoordinateAgreement.mem_partner_subalgebra_iff o.1).2 (EffectiveHeightBounds4.ad_mulVec_centralizer_eq_zero p)) a a1, zero_add] at this
  refine d.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, u', v', rfl⟩
  obtain ⟨c, c1, c2⟩ := k u v
  obtain ⟨c', hCMem, hCSpec⟩ := k u' v'
  have := m.2.1 _ c2 _ hCSpec
  rwa [ad_sub, sub_mulVec, mulVec_sub, mulVec_sub, mem_centralizer_iff2.1 hCMem.1 u v, ad_mul_vec_antisymm c u', mem_centralizer_iff2.1 c1.1 u' v', g c c1 c' hCMem.2, neg_zero,
    sub_zero, sub_zero, sub_zero] at this
theorem exists_regular_integral_element (h : x ∈ D.X) {X : ℕ} (s : SpannedByBounded W X) (k : ∀ a ∈ W, IsKilledByAd D x a) : ∃ t : Vec2 D.n ℤ, (∀ i, |t i| ≤ (D.n * (D.n * X) : ℕ)) ∧
    matrixCentralizer t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ matrixCentralizer t = 0 → ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  obtain ⟨b, b1, b2, first_index_card_le_two_pow_T⟩ := exists_linearIndependent ℚ {x ∈ W | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}
  haveI := first_index_card_le_two_pow_T.finite
  haveI := Fintype.ofFinite b
  obtain ⟨c, c1, c2⟩ := gen h (s := ((↑) : b → _)) ((congrArg _ Subtype.range_coe).trans (b2.trans (le_antisymm
    (Submodule.span_le.2 fun _ => And.left) s))) k
  choose a a1 a2 using fun v : b => (b1 v.2).2
  refine ⟨∑ v, (c v : ℤ) • a v, fun i => ?_, c2 _ (funext fun i => by simp [a1, matrixCentralizer])⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * X : ℕ) : ℤ) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.2 (c1 v)) (a2 v i) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (first_index_card_le_two_pow_T.fintype_card_le_finrank.trans_eq (by simp))
theorem exists_bounded_framework_point (smul_of_isIntegral : QuadraticProjectionBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (scaleChain : BlockStatementFamily) (p0 : DominatingRationalVectorExists) (t1 : HeightSizeComparisons) (D : Datum2) (P : IntGL D.n) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ y U W (B : ℕ), 2 ≤ B → D.IntegralChangeOfBasis P c y → y ∈ project2 W → CoordDual D W → U ≤ W → IsMinimalFlat D U y → (∃ N ≤ B, D.PrimePowerOrbitLocalSpec (toFamily2 D U) N) →
      (∃ N ≤ B, D.PrimePowerOrbitLocalSpec W N) → ∃ t x, x ∈ D.subspaceSlice (D.lieCenter U) y ∧ x ∈ project2 W ∧ FrameworkConditions D x U t (B ^ k) ∧ |LinearGroup.bounded_generated_field_properties D t t| ≤ (B ^ k : ℕ) := by
  obtain ⟨C, hC⟩ := EffectiveHeightBounds4.exists_cell_projection_bound smul_of_isIntegral P hc
  obtain ⟨a, scaleChain⟩ := scaleChain D
  obtain ⟨t₀, p0⟩ := p0 D
  obtain ⟨K, hK⟩ := CoordinateAgreement.exists_quadratic_killing_bound D 1
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have s2 : ∀ {A V X}, SpannedByBounded A X → SpannedByBounded V X → SpannedByBounded (D.lieCenter A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((scaleChain _ _ (HeightBoundedSubspaces.mono
    ((scaleChain _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (HeightBoundedSubspaces.mono h' le_add_self)).1
  obtain ⟨c₁, b1⟩ : encodedChartWitness fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a := by pb
  obtain ⟨c₂, b2⟩ : encodedChartWitness fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁ := by pb
  obtain ⟨c₃, first_index_card_le_two_pow_T⟩ : encodedChartWitness fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a) := by pb
  obtain ⟨k, hKSpec⟩ : encodedChartWitness fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B := by pb
  refine ⟨k, fun y U W B b r m f l ex ⟨N, n1, hNSpec⟩ ⟨N', hNextMem, hNextSpec⟩ => ?_⟩
  have hSpan := compatible_of_admissible (U := W) ⟨r.1, f.1, m⟩
  have hOverflow := (overflow_le_bucket_capacity D U y ex.1.1).2.2.2.1
  have hCombined := compatible_inf hOverflow hSpan
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have hDimBound : SpannedByBounded (D.lieCenter U ⊓ W) (B ^ c₁) := HeightBoundedSubspaces.mono (centralizer_toFamily_eq (U := U) ▸ s2 (HeightBoundedSubspaces.mono (hC _ y N r (commutantSpan_preserves_admissible ex.1.1) hNSpec).1 (sq n1))
    (HeightBoundedSubspaces.mono (hC _ y N' r hSpan hNextSpec).1 (sq hNextMem))) (b1 B b)
  obtain ⟨M, m1, hMBound⟩ := (scaleChain _ _ hDimBound).1 y hCombined
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r hCombined hMBound
  obtain ⟨x, x1, hXSpec⟩ := t1 D t₀ _ y M v p0 hCombined v1
  have hSpanBound : SpannedByBounded (.span ℚ {matrixCentralizer (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (CoordinateAgreement.abs_dotProduct_le2 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (b2 B b)))⟩)
  have h1 : ∀ a ∈ D.lieCenter (.span ℚ {matrixCentralizer (v *ᵥ t₀)}) ⊓ (D.lieCenter U ⊓ W), IsKilledByAd D x a := fun a u => hXSpec.2 a u.2 (CoordinateAgreement.mem_centralizer_span_singleton_iff.1 u.1)
  obtain ⟨t, g1, g2, hTSpec⟩ := exists_regular_integral_element x1.1 (s2 hSpanBound (HeightBoundedSubspaces.mono hDimBound (le_add_self.trans (b2 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (first_index_card_le_two_pow_T B b))
  have hXMem : x ∈ D.subspaceSlice (D.lieCenter U) y := ⟨x1.1, (realSpan_inf.le x1.2).1⟩
  have hXInW : x ∈ project2 W := sub_add_cancel x y ▸ add_mem (realSpan_inf.le x1.2).2 m
  have hCentral := DomainOrbitGeometry.mem_real_kernel_of_operator (h1 _ g2)
  have al : ∀ {a b : Vec2 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 h)
  have hKerLe : hScaledBound D U t ≤ D.lieCenter (LinearMap.ker (ad D.L ℚ (matrixCentralizer t)).mulVecLin) := (le_toFamily_inf_of_ker_ad f (compatible_of_admissible ⟨x1.1, f.1, hXInW⟩)
    (compatible_inf (compatible_of_mem_slice hOverflow hXMem) (compatible_of_admissible ⟨x1.1, DomainOrbitGeometry.ker_ad_isSub _, hCentral⟩)) (A := insert (matrixCentralizer t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, mem_centralizer_iff2.1 u.1⟩, fun k => ⟨mem_centralizer_iff2.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (toFamily_le_centralizer fun a u => mem_centralizer_iff2.2 fun d w => al
        (hTSpec a ⟨CoordinateAgreement.mem_centralizer_span_singleton_iff.2 (al (hTSpec _ ⟨CoordinateAgreement.mem_centralizer_span_singleton_iff.2 (ad_mulVec_self _), hXSpec.1⟩ (al (CoordinateAgreement.mem_centralizer_span_singleton_iff.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have hCentralizer : LinearGroup.RationalSlTwoFrame D (D.lieCenter U) t x := ⟨g2.2.1, fun a u w => mem_realSpan_centralizer_iff.1 (cast_mem_realSpan (hKerLe ⟨u, al w⟩)) x hCentral⟩
  have hAdKernel : ∀ a ∈ hScaledBound D U t, ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (mem_centralizer_iff2.1 (hKerLe u) d w)
  have hCubicBound := (compatible_one_of_mem hXMem).map9 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at hCubicBound
  have hDiag := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at hDiag
  exact ⟨t, x, hXMem, hXInW, ⟨⟨hCubicBound (le_partner_of_centralizer_point ((minLie D U y).2 ex.1).2.1 ex.2.1 r.1 (compatible_of_mem_slice hOverflow hXMem) hXMem.2 hCentralizer hAdKernel), N, n1.trans
    (le_add_self.trans (hKSpec B b)), hNSpec⟩, hCentralizer, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (hKSpec B b))),
    hAdKernel⟩, hDiag.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (hKSpec B b)))⟩
theorem hom_comp3 {α : SymplecticGrowth D D'} {β : SymplecticGrowth D' D''} (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun a => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc], fun y u =>
    show realMatrix (β * α) *ᵥ y ∈ D''.X by rw [ratMatrixToReal_mul, ← mulVec_mulVec]; exact h'.2 _ (h.2 y u)⟩
theorem inv_mem3 (γ : IntGL D.n) (a : Vec2 D.n ℚ) : castMap2 γ⁻¹ *ᵥ castMap2 γ *ᵥ a = a :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (cast_integral_matrix_inv_products γ).2).trans (one_mulVec a))
theorem boundedSubspace_map_of_stabilizes {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) (s : boundedSubspaceWithPrime D W) (o : D.Sub (W.map (castMap2 γ).mulVecLin)) :
    boundedSubspaceWithPrime D (W.map (castMap2 γ).mulVecLin) := by
  refine ⟨⟨o, fun v _ => ?_⟩,
    (Submodule.equivMapOfInjective (castMap2 γ).mulVecLin (Function.LeftInverse.injective (g := (castMap2 γ⁻¹).mulVec) (inv_mem3 γ))
      W).finrank_eq ▸ s.2⟩
  rw [← inv_mem3 γ⁻¹ v, inv_inv, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (s.1.2 trivial)
  rintro _ ⟨ω, u, a, m, rfl⟩
  refine Submodule.subset_span ⟨hgZero2 ℚ γ * ω * hgZero2 ℚ γ⁻¹, fun z => ?_, _, ⟨a, m, rfl⟩, ?_⟩
  · rw [← inv_mem3 γ⁻¹ z, inv_inv, show ad D.L ℚ (castMap2 γ *ᵥ _) = _ from ad_mul_vec_eq_conjugate h _]
    have := u (castMap2 γ⁻¹ *ᵥ z)
    have e := (cast_integral_matrix_inv_products (R := ℚ) γ).2
    generalize ad D.L ℚ _ = A at this
    linear_combination (norm := noncomm_ring) hgZero2 ℚ γ * (ω * e * A - A * e * ω + this) * hgZero2 ℚ γ⁻¹
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (castMap2 γ *ᵥ ω *ᵥ ·) (inv_mem3 γ a).symm
theorem integralSize_smul_of_congruence {C : D.ThetaFamilyData} {k η} {γ : IntGL D.n} (g : γ ∈ D.level2 3) (u : y ∈ D.X) (v : act2 γ y ∈ D.X) (h : C.HasIntegralHeightBound k y η) :
    C.HasIntegralHeightBound k (act2 γ y) η := by
  obtain ⟨r, hRMem, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y u _ v).2 ⟨γ, g, rfl⟩
  obtain ⟨h0, s, s0, h⟩ := h
  exact ⟨h0, s / r, div_ne_zero s0 hRMem, fun i => by rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hRMem]; exact h i⟩

end PureShimura2.GeometricPointStabilizers.R
