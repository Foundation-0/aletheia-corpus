/- Reading edition
Relates domain membership for Lie subalgebras to real spans of rational subspaces, shows
integer matrix actions commute with rational casting, and extends matrix actions linearly
to the symplectic representation space.
-/

import P.SpecialSubvarieties.H.HermitianLiftsFromTraceForms

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.RationalSubspaceDomains
open Matrix Complex Siegel4 Finset HermitianTransfer.B HermitianTransfer.HermitianLiftConstruction
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization SubvarietyBasicProperties BlockLieProducts hHost extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ} (c : PeriodRepresentation L J₀ g m) (h₀ : J₀ ∈ periodPoints2 L)

theorem mem_domain_iff (l1 : coefficientNorm2) {𝔨 : Lie g} {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : τ ∈ domain2 𝔨 ↔ hcLe2 τ ∈ project2 𝔨 :=
  ⟨fun ⟨_, _, a, b⟩ => (((l1 g).1 τ h).2.2.2.2 _).1 b ▸ a, fun a => ⟨h, _, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩

abbrev toFamily2 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

theorem int_matrix_mul_vec_cast (X : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (fun i => ((X.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℝ)) = X.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ) :=
  funext fun i => by simp [mulVec, dotProduct]

include h₀
theorem change_support_weight_bound {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = rhoLinear ℚ c x + zCombination ℚ c w)
    (h2 : ∀ x ∈ U, ∃ w, rhoLinear ℚ c x + zCombination ℚ c w ∈ 𝔨) (x : Fin n → ℝ) : x ∈ toFamily2 U ↔ ∃ w, rhoLinear ℝ c x + zCombination ℝ c w ∈ project2 𝔨 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have : toFamily2 U ≤ (project2 𝔨 ⊔ (zCombination ℝ c).range).comap (rhoLinear ℝ c) := Submodule.span_le.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨w, b⟩ := h2 x a
      refine Submodule.mem_sup.2 ⟨toR _, Submodule.subset_span ⟨_, b, rfl⟩, _, ⟨-fun i => (w i : ℝ), rfl⟩, ?_⟩
      rw [toR_add2, to_real_rho_linear, to_real_central_linear, map_neg, add_neg_cancel_right])
    obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩
  · have : project2 𝔨 ≤ (toFamily2 U).map (rhoLinear ℝ c) ⊔ (zCombination ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, b, w, rfl⟩ := h1 A a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, Submodule.subset_span ⟨x, b, rfl⟩, (to_real_rho_linear c x).symm⟩, _, ⟨_, (to_real_central_linear c w).symm⟩,
        (toR_add2 _ _).symm⟩)
    obtain ⟨_, ⟨y, b, rfl⟩, _, ⟨w', rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact rho_argument_eq_mod_centralizer c h₀ (central_commutes_rho c w') (central_commutes_rho c w) e ▸ b

theorem mem_domain_iff_mem_rational_span (l1 : coefficientNorm2) (p : DomainPointsHaveHermitianLifts) {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)}
    (k : ∀ x, x ∈ toFamily2 U ↔ ∃ w, rhoLinear ℝ c x + zCombination ℝ c w ∈ project2 𝔨) {τ : CoordinateFamily g} {x : Fin n → ℝ} (o : c.Corresponds τ x)
    (b : ∀ w, rhoLinear ℝ c x + zCombination ℝ c w ∈ project2 𝔨 → τ ∈ domain2 𝔨) : τ ∈ domain2 𝔨 ↔ x ∈ PureShimura2.domain2 L J₀ U := by
  refine ⟨fun h => ⟨mem_hermitianDomain_of_corresponds p h₀ o, ((toFamily2 U).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((k _).2 ⟨c.t, ?_⟩)⟩,
    fun h => ((k x).1 h.2).elim b⟩
  rw [map_smul, ← double_eq_add, ← o.2]
  exact (mem_domain_iff l1 h.1).1 h

theorem exists_linear_extension2 {R : Type} [Field R] [CharZero R] (M : Matrix (Fin n) (Fin n) R) :
    ∃ Φ : MatrixFamily g R →ₗ[R] MatrixFamily g R, ∀ x w, Φ (rhoLinear R c x + zCombination R c w) = rhoLinear R c (M *ᵥ x) + zCombination R c w := by
  obtain ⟨π, hπ⟩ := exists_projection2 (R := R) c h₀
  refine ⟨LinearMap.id + rhoLinear R c ∘ₗ (M - 1).mulVecLin ∘ₗ π, fun x w => ?_⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, hπ, mulVecLin_apply,
    sub_mulVec, one_mulVec, map_sub]
  abel

theorem exists_lie_equiv_compatible (γ : GL (Fin n) ℤ) (h : IsAut2 L J₀ γ) : ∃ (φ : c.logHeight2 ≃ₗ⁅ℚ⁆ c.logHeight2) (ψ : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ),
    (∀ A : c.logHeight2, ψ (toR A.1) = toR (φ A).1) ∧ ∀ x, c.coordinateEmbedding2 (PureShimura2.act2 γ x) = ψ (c.coordinateEmbedding2 x) := by
  choose Φ hΦ using exists_linear_extension2 (R := ℚ) c h₀
  obtain ⟨ψ, hψ⟩ := exists_linear_extension2 c h₀ (hgZero2 ℝ γ)
  have mem : ∀ M (A : c.logHeight2), Φ M A.1 ∈ c.logHeight2 := fun M A => by
    obtain ⟨x, w, e⟩ := (mem_lie_span_iff_rho_add_central c _).1 A.2
    exact (mem_lie_span_iff_rho_add_central c _).2 ⟨M *ᵥ x, w, by rw [e, hΦ]⟩
  have hPhiLeftInverse : ∀ M M', M * M' = 1 → ∀ A : c.logHeight2, Φ M (Φ M' A.1) = A.1 := fun M M' i A => by
    obtain ⟨x, w, e⟩ := (mem_lie_span_iff_rho_add_central c _).1 A.2
    rw [e, hΦ, hΦ, mulVec_mulVec, i, one_mulVec]
  have li : ∀ A B : c.logHeight2, Φ (hgZero2 ℚ γ) (A.1 * B.1 - B.1 * A.1) =
      Φ (hgZero2 ℚ γ) A.1 * Φ (hgZero2 ℚ γ) B.1 - Φ (hgZero2 ℚ γ) B.1 * Φ (hgZero2 ℚ γ) A.1 := fun A B => by
    obtain ⟨x, w, e⟩ := (mem_lie_span_iff_rho_add_central c _).1 A.2
    obtain ⟨y, w', e'⟩ := (mem_lie_span_iff_rho_add_central c _).1 B.2
    have := hΦ (hgZero2 ℚ γ) (ad L ℚ x *ᵥ y) 0
    rw [map_zero, add_zero, add_zero] at this
    rw [e, e', commutator_rho_add_central, this, hΦ, hΦ, commutator_rho_add_central, mulVec_mulVec, mulVec_mulVec, cast_matrix_intertwines_ad h]
  refine ⟨{ toFun := fun A => ⟨_, mem (hgZero2 ℚ γ) A⟩
            map_add' := fun A B => Subtype.ext (map_add (Φ _) A.1 B.1)
            map_smul' := fun r A => Subtype.ext (map_smul (Φ _) r A.1)
            map_lie' := fun {A B} => Subtype.ext (li A B)
            invFun := fun A => ⟨_, mem (hgZero2 ℚ γ⁻¹) A⟩
            left_inv := fun A => Subtype.ext (hPhiLeftInverse _ _ (cast_integral_matrix_inv_products γ).2 A)
            right_inv := fun A => Subtype.ext (hPhiLeftInverse _ _ (cast_integral_matrix_inv_products γ).1 A) }, ψ, fun A => ?_, fun x => ?_⟩
  · obtain ⟨x, w, e⟩ := (mem_lie_span_iff_rho_add_central c _).1 A.2
    change _ = toR (Φ (hgZero2 ℚ γ) A.1)
    rw [e, hΦ, toR_add2, toR_add2, to_real_rho_linear, to_real_rho_linear, to_real_central_linear, hψ, int_matrix_mul_vec_cast]
  · rw [double_eq_add, double_eq_add, ← map_smul (rhoLinear ℝ c) _ x, hψ, mulVec_smul, map_smul]
    rfl

omit h₀
theorem lie_slices_compatibility (l1 : coefficientNorm2) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (hBlock5 : BlockLieProducts) (p : DomainPointsHaveHermitianLifts) : LieSlicesAndActionCompatibility := fun g n m L J₀ c h₀ => by
  refine ⟨fun U hU => ?_, fun 𝔨 le ⟨τ₁, h₁⟩ => ?_, exists_lie_equiv_compatible c h₀⟩
  · let 𝔨 : Lie g := { U.map (rhoLinear ℚ c) ⊔ (zCombination ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, b', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left (S := U.map (rhoLinear ℚ c)) ⟨_, hU x a' y b', (commutator_rho_add_central c x y w w').symm⟩ }
    have h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = rhoLinear ℚ c x + zCombination ℚ c w := fun A a => by
      obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨x, a', w, rfl⟩
    have h2 : ∀ x ∈ U, ∀ w, rhoLinear ℚ c x + zCombination ℚ c w ∈ 𝔨 := fun x a w => Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    have h3 : ∀ w, zCombination ℝ c w ∈ project2 𝔨 := linearCombination_mem_realSpan 𝔨 c.z fun i => by
      have := h2 0 U.zero_mem (Pi.single i 1)
      rwa [map_zero, zero_add, zCombination, Fintype.linearCombination_apply_single, one_smul] at this
    refine ⟨𝔨, fun A a => (mem_lie_span_iff_rho_add_central c A).2 (let ⟨x, _, h⟩ := h1 A a; ⟨x, h⟩), fun τ x o =>
      mem_domain_iff_mem_rational_span c h₀ l1 p (change_support_weight_bound c h₀ h1 fun x a => ⟨0, h2 x a 0⟩) o fun w b => (mem_domain_iff l1 o.1.1).2 ?_⟩
    rw [o.2]
    exact add_mem (Submodule.smul_mem _ _ (((project2 𝔨).add_mem_iff_left (h3 w)).1 b)) (h3 c.t)
  · let U := (𝔨.toSubmodule ⊔ (zCombination ℚ c).range).comap (rhoLinear ℚ c)
    have h2 : ∀ x, x ∈ U ↔ ∃ w, rhoLinear ℚ c x + zCombination ℚ c w ∈ 𝔨 := fun x => ⟨fun h => by
      obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h
      exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩, fun ⟨w, h⟩ =>
        Submodule.mem_sup.2 ⟨_, h, _, ⟨-w, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩⟩
    have sp : Siegel2.IsSymplecticLieSubalgebra 𝔨 := fun A a => generated_lie_is_symplectic c locUnif A (le a)
    refine ⟨U, fun x a y b => ?_, fun τ x o => mem_domain_iff_mem_rational_span c h₀ l1 p (change_support_weight_bound c h₀ (fun A a => ?_) fun x => (h2 x).1) o fun w b =>
      (((hBlock5 g τ₁).2.1 𝔨 ⟨h₁.1, sp, (mem_domain_iff l1 h₁.1).1 h₁⟩).2.2.1 τ).2 ⟨o.1.1, sp, fun A a => ?_⟩⟩
    · obtain ⟨w, a⟩ := (h2 x).1 a
      obtain ⟨w', b⟩ := (h2 y).1 b
      exact (h2 _).2 ⟨0, by rw [map_zero, add_zero, ← commutator_rho_add_central c x y w w']; exact 𝔨.lie_mem a b⟩
    · obtain ⟨x, w, e⟩ := (mem_lie_span_iff_rho_add_central c A).1 (le a)
      exact ⟨x, (h2 x).2 ⟨w, e ▸ a⟩, w, e⟩
    · have a' : toR A ∈ project2 𝔨 := Submodule.subset_span ⟨A, a, rfl⟩
      obtain ⟨y, w', rfl⟩ := (mem_lie_span_iff_rho_add_central c A).1 (le a)
      rw [toR_add2, to_real_rho_linear, to_real_central_linear] at a' ⊢
      rw [o.2, affine_commutator_rho_add_central, ← commutator_rho_add_central c x _ w fun i => (w' i : ℝ)]
      exact Submodule.smul_mem _ _ (((exists_singleton_norm_lower_bound g).2.2 𝔨).2.2.1 _ b _ a')

end HermitianTransfer.RationalSubspaceDomains
