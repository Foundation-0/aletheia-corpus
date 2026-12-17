/- Reading edition
Develops a modulo ℓ subspace-avoidance property for integer matrix sets, transporting it
through conjugation and implications, and characterizes real vectors annihilating
commutants by a rational subspace.
-/

import P.Shimura.U.UniformizingFamiliesAndAssemblyStatements
import P.PureShimura.T.TwoSidedOrbitCommutationReduction
import P.PureShimura.B.BadPrimeModulusAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.ExponentAssembly
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.H PureShimura2.FinitenessEstimates.Ab
open PureShimura2.PrimeFiltrationFamily (lie_image_span_mono)
open MixedShimura3 (DoubleBracketRelation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n l : ℕ} {D : Datum2} {G : Type} [Group G] {ρ : Bool → G →* D.level2 3} {𝒯 : Set (Bool → Vec2 D.n ℝ)} {Λ : Set (SquareMatrix D.n ℤ)}
  {U V W : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {v w : SquareMatrix D.n ℤ}

theorem exists_biadditive_polarization {E : Type} [AddCommGroup E] [Module ℚ E] (B : Vec2 n ℚ →ₗ[ℚ] Vec2 n ℚ →ₗ[ℚ] E) (a M : SquareMatrix n ℚ) :
    ∑ i, ∑ j, (a * M * aᵀ) i j • B (Pi.single i 1) (Pi.single j 1) = ∑ k, ∑ l, M k l • B (a *ᵥ Pi.single k 1) (a *ᵥ Pi.single l 1) := by
  have e : ∀ k, a *ᵥ Pi.single k 1 = ∑ i, a i k • (Pi.single i 1 : Vec2 n ℚ) := fun k => by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have s : ∀ f : Fin n → Fin n → Fin n → Fin n → E, ∑ i, ∑ j, ∑ l, ∑ k, f i j l k = ∑ k, ∑ l, ∑ j, ∑ i, f i j l k := fun f =>
    calc _ = ∑ p : (Fin n × Fin n) × Fin n × Fin n, f p.1.1 p.1.2 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by simp only [Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [s]
  simp only [mul_comm, mul_left_comm]
theorem relation_conj_action (α : D.level2 3) (h : DoubleBracketRelation D y v w) : DoubleBracketRelation D (act2 α.1 y) (α.1.1 * v * α.1⁻¹.1) (α.1.1 * w * α.1⁻¹.1) := by
  obtain ⟨V, N, p, q, t, pr, e⟩ := h
  have hChartAt := encodedChartWitness.isAut_unipotent_real α
  refine ⟨_, N, _, q, (encodedChartWitness.map_arithmeticAction2 α t.1).2.2 t, cellProjection_conj hChartAt pr, ?_⟩
  have m : ∀ u : SquareMatrix D.n ℤ, (α.1.1 * u * α.1⁻¹.1).map (Int.cast : ℤ → ℚ) = hgZero2 ℚ α.1 * u.map Int.cast * hgZero2 ℚ α.1⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℚ)))
  have i := (cast_integral_matrix_inv_products (R := ℚ) α.1).2
  have u := (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  have k : hgZero2 ℚ α.1⁻¹ * (killingMatrix2 D.L ℚ)⁻¹ = (killingMatrix2 D.L ℚ)⁻¹ * (hgZero2 ℚ α.1)ᵀ := by
    linear_combination (norm := noncomm_ring) -(killingMatrix2 D.L ℚ)⁻¹ * cast_matrix_preserves_killing (R := ℚ) hChartAt * hgZero2 ℚ α.1⁻¹ * (killingMatrix2 D.L ℚ)⁻¹ -
      nonsing_inv_mul _ u * hgZero2 ℚ α.1⁻¹ * (killingMatrix2 D.L ℚ)⁻¹ + (killingMatrix2 D.L ℚ)⁻¹ * (hgZero2 ℚ α.1)ᵀ * killingMatrix2 D.L ℚ * (cast_integral_matrix_inv_products (R := ℚ) α.1).1 * (killingMatrix2 D.L ℚ)⁻¹ +
      (killingMatrix2 D.L ℚ)⁻¹ * (hgZero2 ℚ α.1)ᵀ * mul_nonsing_inv _ u
  rw [m, m, m, e, mul_assoc _ (hgZero2 ℚ α.1⁻¹), k, ← mul_assoc, mul_assoc _ (p.map _), mul_smul_comm, smul_mul_assoc]
  generalize v.map (Int.cast : ℤ → ℚ) = z
  refine congrArg _ (Eq.trans ?_ (exists_biadditive_polarization (LinearMap.mk₂ ℚ (fun a b => ⁅adLinear D.L ℚ a, ⁅adLinear D.L ℚ b, hgZero2 ℚ α.1 * z * hgZero2 ℚ α.1⁻¹⁆⁆)
    (by simp) (by simp) (by simp) (by simp)) _ _).symm)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  change _ = ⁅ad D.L ℚ _, ⁅ad D.L ℚ _, _⁆⁆
  have j : ∀ A, hgZero2 ℚ α.1⁻¹ * (hgZero2 ℚ α.1 * A) = A := fun A => by rw [← mul_assoc, i, one_mul]
  simp only [ad_mul_vec_eq_conjugate hChartAt, Ring.lie_def, mul_sub, sub_mul, mul_assoc, j]

def EntrywiseLimit (C : Set (SquareMatrix n ℤ)) (l : ℕ) (P : SquareMatrix n ℤ → Prop) : Prop :=
  (∀ w, P w) ∨ ∃ K : Submodule (ZMod l) (SquareMatrix n (ZMod l)), (∃ w ∈ C, gatherAt l w ∉ K) ∧ ∀ w, gatherAt l w ∉ K → P w
theorem card_avoiding_permutations_bound {ι : Type} [Fintype ι] {C : Set (SquareMatrix n ℤ)} {P : ι → SquareMatrix n ℤ → Prop} (hl : l.Prime) (c : Fintype.card ι < l)
    (h : ∀ i, EntrywiseLimit C l (P i)) : ∃ w ∈ Submodule.span ℤ C, ∀ i, P i w := by
  classical
  have := Fact.mk hl
  choose K a b using fun i : {i // ¬ ∀ w, P i w} => (h i).resolve_left i.2
  obtain ⟨u, -, m⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ
    (fun i => (K i).comap (Submodule.span (ZMod l) (gatherAt l '' C)).subtype) (fun i e => (a i).elim fun w k =>
      k.2 (Submodule.eq_top_iff'.1 e ⟨_, Submodule.subset_span ⟨w, k.1, rfl⟩⟩)) (by
        rw [ENat.card_eq_coe_fintype_card, ZMod.card]
        exact_mod_cast (Fintype.card_subtype_le _).trans_lt c))
  obtain ⟨w, k, e⟩ : ∃ w ∈ Submodule.span ℤ C, gatherAt l w = u.1 := Submodule.span_induction
    (p := fun u _ => ∃ w ∈ Submodule.span ℤ C, gatherAt l w = u) (by rintro _ ⟨w, k, e⟩; exact ⟨w, Submodule.subset_span k, e⟩)
    ⟨0, zero_mem _, by ext; simp⟩ (fun _ _ _ _ ⟨w, k, e⟩ ⟨w', k', e'⟩ => ⟨_, add_mem k k', by rw [← e, ← e']; ext; simp⟩)
    (fun s _ _ ⟨w, k, e⟩ => ⟨_, Submodule.smul_mem _ (s.cast : ℤ) k, by
      rw [← e]; ext; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ZMod.intCast_cast, ZMod.cast_id', id]⟩) u.2
  exact ⟨w, k, fun i => by_contra fun q => q (b ⟨i, fun z => q (z w)⟩ w fun z => m
    (Set.mem_biUnion (Finset.mem_univ (⟨i, fun z => q (z w)⟩ : {i // ¬ ∀ w, P i w})) (show u.1 ∈ _ from e ▸ z)))⟩
theorem avoidsSubspace_imp {C : Set (SquareMatrix n ℤ)} {P : SquareMatrix n ℤ → Prop} {q : Prop} (h : q → EntrywiseLimit C l P) : EntrywiseLimit C l fun w => q → P w := by
  by_cases k : q
  exacts [Or.imp (fun a w _ => a w) (fun ⟨K, a, b⟩ => ⟨K, a, fun w m _ => b w m⟩) (h k), .inl fun _ a => absurd a k]
theorem avoidsSubspace_of_conj (α : D.level2 3) {P P' : SquareMatrix D.n ℤ → Prop} (k : ∀ w, P (α.1.1 * w * α.1⁻¹.1) → P' w)
    (h : EntrywiseLimit {w | DoubleBracketRelation D (act2 α.1 y) (α.1.1 * v * α.1⁻¹.1) w} l P) : EntrywiseLimit {w | DoubleBracketRelation D y v w} l P' := by
  refine h.imp (fun a w => k w (a _)) fun ⟨K, ⟨w, a, b⟩, c⟩ => ⟨K.comap (LinearMap.mulRight _ (gatherAt l α.1⁻¹.1) ∘ₗ
    LinearMap.mulLeft _ (gatherAt l α.1.1)), ⟨α.1⁻¹.1 * w * α.1.1, ?_, fun m => b ?_⟩, fun w m => k w (c _ (by rwa [encodedChartWitness.reduction_mul4, encodedChartWitness.reduction_mul4]))⟩
  · have := relation_conj_action α⁻¹ a
    rw [Subgroup.coe_inv, encodedChartWitness.arithmetic_action_inv_apply2, inv_inv] at this
    simpa only [Set.mem_ofPred_eq, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using this
  · have : gatherAt l α.1.1 * gatherAt l (α.1⁻¹.1 * w * α.1.1) * gatherAt l α.1⁻¹.1 ∈ K := m
    simpa only [← encodedChartWitness.reduction_mul4, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this

def IsCentral (Λ : Set (SquareMatrix D.n ℤ)) (a : Vec2 D.n ℝ) : Prop := ∀ z : SquareMatrix D.n ℝ, (∀ u ∈ realSpan3 Λ, Commute u z) → DomainSizeBound a a z = 0
theorem exists_cm_field_of_imaginary_roots {z : SquareMatrix D.n ℝ} (h : ∀ u ∈ Λ, Commute (toReal2 u) z) : ∀ u ∈ realSpan3 Λ, Commute u z := fun u m =>
  sub_eq_zero.1 (realSpan_map_mem_of_generators (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (fun u k => sub_eq_zero.2 (h u k)) u m)
theorem exists_subspace_iff_annihilates (Λ : Set (SquareMatrix D.n ℤ)) : ∃ W : RationalSubspace D.n, ∀ a, a ∈ project2 W ↔ IsCentral Λ a := by
  have f : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (A : SquareMatrix D.n ℝ) (z : SquareMatrix D.n ℚ), (A * realMatrix z).map φ = A.map φ * z ∧ (realMatrix z * A).map φ = z * A.map φ :=
    fun φ A z => by
      constructor <;> ext <;> simp only [realMatrix, mul_apply, map_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
      · rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have t : ∀ u : SquareMatrix D.n ℤ, toReal2 u = realMatrix (u.map Int.cast) := fun u => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨⨅ (z : SquareMatrix D.n ℚ) (_ : ∀ u ∈ Λ, Commute (u.map Int.cast) z),
    LinearMap.eqLocus (LinearMap.mulRight ℚ z ∘ₗ adLinear D.L ℚ) (LinearMap.mulLeft ℚ z ∘ₗ adLinear D.L ℚ), fun a => ⟨fun m z c => ?_, fun h => ?_⟩⟩
  · refine sub_eq_zero.2 ((realSpan_le_iff (W := LinearMap.eqLocus (LinearMap.mulRight ℝ z ∘ₗ adLinear D.L ℝ) (LinearMap.mulLeft ℝ z ∘ₗ adLinear D.L ℝ))).2
      (fun b k => ?_) m)
    change ad D.L ℝ _ * z = z * ad D.L ℝ _
    rw [ad_rat_cast_real]
    refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k (z.map φ)) fun u q =>
      (f φ z _).2.symm.trans ((congrArg (·.map φ) (t u ▸ (c _ (intCast_mem_realSpan q)).eq)).trans (f φ z _).1)
    rw [map_sub, sub_eq_zero]
    exact congrFun₂ ((f φ z _).2.trans (Eq.trans this (f φ z _).1.symm)) i j
  · refine mem_real_span_iff_rho_add_central.2 fun φ => (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun c => ?_
    have e : (ad D.L ℝ a).map φ = ad D.L ℚ (φ ∘ a) := by
      ext; simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h (realMatrix z) (exists_cm_field_of_imaginary_roots fun u q => by
      rw [t]; exact (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix (c u q).eq).trans (ratMatrixToReal_mul _ _)))))
    exact show ad D.L ℚ (φ ∘ a) * z = z * ad D.L ℚ (φ ∘ a) from e ▸ (f φ _ z).1.symm.trans (Eq.trans this (f φ _ z).2)
theorem IsCentral.ad (st : Stab (DomainSizeBound y y) Λ) (h : IsCentral Λ x) : IsCentral Λ (ad D.L ℝ y *ᵥ x) := fun z c => by
  have a := h z c
  have b := h (DomainSizeBound y y z) fun u m => by
    have p := (c u m).eq
    have q := (c _ (st u m)).eq
    rw [pairAd_apply] at q ⊢
    change _ * _ = _ * _
    linear_combination (norm := noncomm_ring) PureShimura2.ad D.L ℝ y * p - p * PureShimura2.ad D.L ℝ y - q
  simp only [pairAd_apply, ad_bracket_eq_commutator] at a b ⊢
  linear_combination (norm := noncomm_ring) PureShimura2.ad D.L ℝ y * a - a * PureShimura2.ad D.L ℝ y - b
def CoordStepRel (𝒯 : Set (Bool → Vec2 D.n ℝ)) (v : SquareMatrix D.n ℤ) (y : Vec2 D.n ℝ) : Prop := ∃ V W, D.IsMinimalLie V y ∧ V ≠ ⊥ ∧ V ≤ W ∧ project2 W ⊓ D.pp y ≤ project2 V ∧
  (∀ t ∈ 𝒯, D.TorsionMatrixCompatibility W (t false)) ∧ ∀ a ∈ project2 V, DomainSizeBound a a (toReal2 v) = 0
theorem realPeriodCoords (lv : F.CanonicalHeights2) (F : StructuralData ρ 𝒯) {s} (hs : s ∈ 𝒯) (i : IsInvariant3 (ρ false) (ρ false) Λ) (st : Stab (DomainSizeBound (s false) (s false)) Λ)
    (t : D.IsMinimalLie V (s false)) (e : ∀ a ∈ D.pp (s false), a ∈ project2 V ↔ IsCentral Λ a) (b : IsCentral Λ x) (ne : ad D.L ℝ (s false) *ᵥ x ≠ 0)
    (z : ∀ a ∈ project2 V, DomainSizeBound a a (toReal2 v) = 0) : CoordStepRel 𝒯 v (s false) := by
  obtain ⟨W, m⟩ := exists_subspace_iff_annihilates Λ
  have hDSub : D.Sub W := fun a p a' p' => cast_mem_realSpan_iff.1 ((m _).2 fun z c => by
    have u := (m _).1 (cast_mem_realSpan p) z c
    have u' := (m _).1 (cast_mem_realSpan p') z c
    rw [← ad_cast_mulVec_cast]
    simp only [pairAd_apply, ad_bracket_eq_commutator] at u u' ⊢
    linear_combination (norm := noncomm_ring) ad D.L ℝ (countable_algebraicClosure_rat a) * u' + u * ad D.L ℝ (countable_algebraicClosure_rat a') - ad D.L ℝ (countable_algebraicClosure_rat a') * u - u' * ad D.L ℝ (countable_algebraicClosure_rat a))
  have k := @ad_sub_mem_of_invariant _ _ _ _ _ lv F W fun γ a p => cast_mem_realSpan_iff.1 (by
    rw [PrimeFiltrationFamily.rat_cast_mulVec_real, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]
    refine (m _).2 fun z c => ?_
    have g := toReal2_mul_inv_eq_one (ρ false γ)
    have g' := endoRange (ρ false γ)
    have := (m _).1 (cast_mem_realSpan p) (toReal2 (ρ false γ)⁻¹.1.1 * z * toReal2 (ρ false γ).1.1) fun u q => by
      have := (c _ (realSpan_mul_mem_of_stable (i γ) u q)).eq
      change _ * _ = _ * _
      generalize toReal2 (ρ false γ).1.1 = A, toReal2 (ρ false γ)⁻¹.1.1 = B at *
      linear_combination (norm := noncomm_ring) B * this * A - g' * u * B * z * A + B * z * A * u * g'
    rw [pairAd_apply] at this ⊢
    rw [ad_action_eq_conj lv]
    generalize toReal2 (ρ false γ).1.1 = A, toReal2 (ρ false γ)⁻¹.1.1 = B, ad D.L ℝ (countable_algebraicClosure_rat a) = X at *
    linear_combination (norm := noncomm_ring) A * this * B - A * X * B * z * g + g * z * A * X * B)
  refine ⟨V, W, t, fun h0 => ne ?_, t.2 W hDSub fun a p => (m a).2 ((e a p.2).1 p.1), fun a p => (e a p.2).2 ((m a).1 p.1),
    fun τ hτ => ⟨(F.mem τ hτ).1 _, hDSub, fun a p => ?_⟩, z⟩
  · refine (realSpan_le_iff (U := V) (W := ⊥)).2 (fun w k => ?_) ((e _ ⟨_, rfl⟩).2 (b.ad st))
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · rw [← sub_add_cancel (τ false) (s false), ad_add, add_mulVec]
    exact add_mem (k hτ hs (cast_mem_realSpan p)) ((m _).2 (((m _).1 (cast_mem_realSpan p)).ad st))

end PureShimura2.FinitenessEstimates.ExponentAssembly
