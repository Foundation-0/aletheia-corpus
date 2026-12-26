/- Reading edition
Studies conjugation of matrices by integral symplectic elements, including inverse
identities, rational–real compatibility and Siegel action equivariance. Matrices comparing
the induced action on the representation image are shown unique, integral and
automorphisms.
-/

import P.SpecialSubvarieties.R.RationalSubspaceDomains

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.ConjugationAction
open Matrix Complex Siegel4 Finset HermitianTransfer.B HermitianTransfer.HermitianLiftConstruction HermitianTransfer.RationalSubspaceDomains
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization extendModuli TorsionMatrixCompatibility lieLocus CongruentMod)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

theorem finiteIndex_of_finite_classes {G ι : Type} [Group G] [Finite ι] (Λ : Subgroup G) (κ : G → ι) (h : ∀ a b, κ a = κ b → a⁻¹ * b ∈ Λ) :
    Λ.FiniteIndex := by
  have : Finite (G ⧸ Λ) := Finite.of_injective (fun q => κ q.out) fun p q e => by
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem exists_int_multiple2 {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = D * q i := by
  have := Fintype.ofFinite ι
  choose k hk using fun p => dvd_prod_of_mem (fun p => (q p).den) (mem_univ p)
  refine ⟨_, fun i => k i * (q i).num, prod_pos fun p (_ : p ∈ univ) => (q p).den_pos, fun i => ?_⟩
  rw [hk i, Int.cast_mul, ← Rat.mul_den_eq_num]
  push_cast
  ring

section
variable (R : Type) [CommRing R]
def height_mul2 : SubFamily g →* MatrixFamily g R := (Int.castRingHom R).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)
def powAct (δ : SubFamily g) : MatrixFamily g R →ₗ[R] MatrixFamily g R := .mulRight R (height_mul2 R δ⁻¹) ∘ₗ .mulLeft R (height_mul2 R δ)
variable {R}
theorem cast_inv_mul (δ : SubFamily g) : height_mul2 R δ⁻¹ * height_mul2 R δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem cast_mul_inv (δ : SubFamily g) : height_mul2 R δ * height_mul2 R δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem powAct_eq_conj (δ : SubFamily g) (Y : MatrixFamily g R) : powAct R δ Y = height_mul2 R δ * Y * height_mul2 R δ⁻¹ := rfl
theorem powAct_one (Y : MatrixFamily g R) : powAct R 1 Y = Y := by rw [powAct_eq_conj, inv_one, map_one, one_mul, mul_one]
theorem powAct_mul2 (a b : SubFamily g) (Y : MatrixFamily g R) : powAct R (a * b) Y = powAct R a (powAct R b Y) := by
  simp only [powAct_eq_conj, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem powAct_inv_cancel (a : SubFamily g) (Y : MatrixFamily g R) : powAct R a⁻¹ (powAct R a Y) = Y ∧ powAct R a (powAct R a⁻¹ Y) = Y :=
  ⟨by rw [← powAct_mul2, inv_mul_cancel, powAct_one], by rw [← powAct_mul2, mul_inv_cancel, powAct_one]⟩
theorem powAct_map_mul (δ : SubFamily g) (Y Z : MatrixFamily g R) : powAct R δ (Y * Z) = powAct R δ Y * powAct R δ Z := by
  simp only [powAct_eq_conj, mul_assoc]
  rw [← mul_assoc (height_mul2 R δ⁻¹), cast_inv_mul, one_mul]
end

theorem cast_rat_to_real (δ : SubFamily g) : toR (height_mul2 ℚ δ) = height_mul2 ℝ δ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem conj_act_cast_real (δ : SubFamily g) (A : MatrixFamily g ℚ) : toR (powAct ℚ δ A) = powAct ℝ δ (toR A) := by
  have t : ∀ A B : MatrixFamily g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [powAct_eq_conj, t, t, cast_rat_to_real, cast_rat_to_real, powAct_eq_conj]
theorem siegel_action_conj_complex_structure (routing_lower_bound : GramDeterminantBounds) (δ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    act2 δ.1 τ ∈ siegelProof g ∧ hcLe2 (act2 δ.1 τ) = powAct ℝ δ (hcLe2 τ) := by
  obtain ⟨a, b, -⟩ := ((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 δ).1).2 τ h
  rw [(routing_lower_bound g).1, b, show toR (intToRat δ.1) = height_mul2 ℝ δ from cast_rat_to_real δ, inv_eq_left_inv (cast_inv_mul δ)]
  exact ⟨a, rfl⟩

theorem nz {𝔥 : Lie g} {δ : SubFamily g} (h : δ ∈ arithmeticSubgroup 𝔥) : ∀ Y ∈ project2 𝔥, powAct ℝ δ Y ∈ project2 𝔥 := by
  refine Subgroup.closure_induction (p := fun δ _ => ∀ Y ∈ project2 𝔥, powAct ℝ δ Y ∈ project2 𝔥)
    (fun δ h Y y => (Submodule.span_le (p := (project2 𝔥).comap (powAct ℝ δ))).2 ?_ y) (fun Y y => by rwa [powAct_one])
    (fun a b _ _ ha hb Y y => by rw [powAct_mul2]; exact ha _ (hb _ y)) (fun a _ ha Y y => ?_) h
  · rintro _ ⟨A, a, rfl⟩
    obtain ⟨B, b, e⟩ := h A a
    refine Submodule.subset_span ⟨B, b, (Eq.trans ?_ (congrArg (· * height_mul2 ℝ δ⁻¹) e).symm)⟩
    change _ = _ * height_mul2 ℝ δ * height_mul2 ℝ δ⁻¹
    rw [mul_assoc, cast_mul_inv, mul_one]
  · obtain ⟨Z, e⟩ := (LinearMap.injective_iff_surjective (f := (powAct ℝ a).restrict ha)).1 (fun Z Z' e => Subtype.ext
      ((powAct_inv_cancel a Z.1).1.symm.trans ((congrArg (powAct ℝ a⁻¹) (congrArg Subtype.val e)).trans (powAct_inv_cancel a Z'.1).1))) ⟨Y, y⟩
    rw [← show powAct ℝ a Z.1 = Y from congrArg Subtype.val e, (powAct_inv_cancel a _).1]
    exact Z.2

variable (c : PeriodRepresentation L J₀ g m)
def UniformPowerComparison (δ : SubFamily g) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x w, ∃ w', powAct ℝ δ (rhoLinear ℝ c x + zCombination ℝ c w) = rhoLinear ℝ c (M *ᵥ x) + zCombination ℝ c w'

variable {c} (h₀ : J₀ ∈ periodPoints2 L) {a b : SubFamily g} {M M' : Matrix (Fin n) (Fin n) ℝ}
theorem one3 : UniformPowerComparison c 1 1 := fun x w => ⟨w, by rw [powAct_one, one_mulVec]⟩
theorem mul37 (h : UniformPowerComparison c a M) (k : UniformPowerComparison c b M') : UniformPowerComparison c (a * b) (M * M') := fun x w => by
  obtain ⟨w', e⟩ := k x w
  rw [powAct_mul2, e, ← mulVec_mulVec]
  exact h _ _
include h₀
theorem power_comparison_unique (h : UniformPowerComparison c a M) (k : UniformPowerComparison c a M') : M = M' := matrix_ext_of_dot_mul_vec fun _ x => congrArg _ <|
  let ⟨w, e⟩ := h x 0
  let ⟨w', e'⟩ := k x 0
  rho_argument_eq_mod_centralizer c h₀ (central_commutes_rho c w) (central_commutes_rho c w') (e.symm.trans e')
theorem inv8 (z : a ∈ arithmeticSubgroup c.logHeight2) (h : UniformPowerComparison c a M) (i : M' * M = 1) : UniformPowerComparison c a⁻¹ M' := fun x w => by
  obtain ⟨y, w', e⟩ := (mem_real_span_iff_rho_add_central c _).1 (nz (inv_mem z) _ ((mem_real_span_iff_rho_add_central c _).2 ⟨x, w, rfl⟩))
  obtain ⟨w'', e'⟩ := h y w'
  rw [← e, (powAct_inv_cancel a _).2] at e'
  exact ⟨w', by rw [e, rho_argument_eq_mod_centralizer c h₀ (central_commutes_rho c w) (central_commutes_rho c w'') e', mulVec_mulVec, i, one_mulVec]⟩
theorem comparison_matrix_conj_ad (h : UniformPowerComparison c a M) (x : Fin n → ℝ) : M * ad L ℝ x = ad L ℝ (M *ᵥ x) * M := matrix_ext_of_dot_mul_vec fun _ y => congrArg _ (by
  obtain ⟨w, e⟩ := h x 0
  obtain ⟨w', e'⟩ := h y 0
  obtain ⟨w'', e''⟩ := h (ad L ℝ x *ᵥ y) 0
  rw [map_zero, add_zero, ← commutator_rho_add_central c x y 0 0, map_sub, powAct_map_mul, powAct_map_mul, e, e', commutator_rho_add_central, mulVec_mulVec, mulVec_mulVec] at e''
  exact rho_argument_eq_mod_centralizer c h₀ (central_commutes_rho c w'') (fun _ => Commute.zero_left _) (e''.symm.trans (add_zero _).symm))
theorem corresponds_of_power_comparison (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (p : DomainPointsHaveHermitianLifts) (h : UniformPowerComparison c a M) {τ : CoordinateFamily g} {x : Fin n → ℝ} (o : c.Corresponds τ x) :
    c.Corresponds (act2 a.1 τ) (M *ᵥ x) := by
  obtain ⟨s, e⟩ := siegel_action_conj_complex_structure routing_lower_bound a o.1.1
  obtain ⟨w, e'⟩ := h ((2 : ℝ) • x) c.t
  rw [map_smul, ← double_eq_add, ← o.2, ← e] at e'
  obtain ⟨y, -, o'⟩ := p g n m L J₀ c h₀ _ ((mem_domain_iff l1 s).2 ((mem_real_span_iff_rho_add_central c _).2 ⟨_, _, e'⟩))
  rw [o'.2, double_eq_add, ← map_smul, mulVec_smul] at e'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (rho_argument_eq_mod_centralizer c h₀ (central_commutes_rho c _) (central_commutes_rho c w) e') ▸ o'
theorem conj_act_preserves_low_lift (z : a ∈ arithmeticSubgroup c.logHeight2) (w : Fin m → ℝ) : ∃ w', powAct ℝ a (zCombination ℝ c w) = zCombination ℝ c w' := by
  obtain ⟨y, w', e⟩ := (mem_real_span_iff_rho_add_central c _).1 (nz z _ ((mem_real_span_iff_rho_add_central c _).2 ⟨0, w, rfl⟩))
  rw [map_zero, zero_add] at e
  have : 0 = y := rho_argument_eq_mod_centralizer c h₀ (fun u => by
    obtain ⟨u', v, f⟩ := (mem_real_span_iff_rho_add_central c _).1 (nz (inv_mem z) _ ((mem_real_span_iff_rho_add_central c _).2 ⟨u, 0, rfl⟩))
    rw [map_zero, add_zero] at f
    rw [← (powAct_inv_cancel a (rhoLinear ℝ c u)).2, f]
    exact (powAct_map_mul _ _ _).symm.trans ((congrArg _ ((central_commutes_rho c w u').add_right (central_commutes_central c w v)).eq).trans (powAct_map_mul _ _ _)))
    (central_commutes_rho c w') (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans e)
  exact ⟨w', by rw [e, ← this, map_zero, zero_add]⟩

variable (c) in
theorem exists_integral_comparison_matrix (exists_singleton_norm_lower_bound : hCoordBounds) : ∃ N : ℕ, 0 < N ∧ ∀ a ∈ arithmeticSubgroup c.logHeight2, CongruentMod N a.1 1 →
    ∃ X : Matrix (Fin n) (Fin n) ℤ, UniformPowerComparison c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π, hπ⟩ := exists_projection2 (R := ℚ) c h₀
  obtain ⟨D, k, hD, hk⟩ := exists_int_multiple2 fun p : Fin n × SymplecticIndex g × SymplecticIndex g => c.ρ p.1 p.2.1 p.2.2
  obtain ⟨E, l, hE, hl⟩ := exists_int_multiple2 fun p : Fin n × SymplecticIndex g × SymplecticIndex g => π (single p.2.1 p.2.2 1) p.1
  refine ⟨E * D, mul_pos hE hD, fun a z h => ?_⟩
  choose V hV using h
  let q : MatrixFamily g ℤ →+* MatrixFamily g ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : ∀ (W : MatrixFamily g ℤ) i, ∃ s : ℤ, (s : ℚ) = E * π (q W) i := fun W i => ⟨∑ r, ∑ t, W r t * l (i, r, t), by
    rw [matrix_eq_sum_single (q W)]
    simp only [map_sum, Finset.sum_apply, mul_sum, Int.cast_sum, Int.cast_mul, hl]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    rw [show single r t (q W r t) = (W r t : ℚ) • single r t 1 by rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩
  choose s hs using h1
  have h2 : ∀ j, ∃ W, powAct ℚ a (c.ρ j) = c.ρ j + (E : ℚ) • q W := fun j => by
    refine ⟨(of V * of (fun r t => k (j, r, t)) - of (fun r t => k (j, r, t)) * of V) * a⁻¹.1, ?_⟩
    have e1 : q (of fun r t => k (j, r, t)) = (D : ℚ) • c.ρ j := Matrix.ext fun r t => hk (j, r, t)
    have e2 : height_mul2 ℚ a = 1 + (E * D : ℚ) • q (of V) := by
      rw [← sub_eq_iff_eq_add', ← map_one q]
      refine (map_sub q a.1 1).symm.trans (Matrix.ext fun r t => (congrArg (Int.cast : ℤ → ℚ) (hV r t)).trans ?_)
      simp [q]
    have hConjExpand : powAct ℚ a (c.ρ j) = c.ρ j + (height_mul2 ℚ a * c.ρ j - c.ρ j * height_mul2 ℚ a) * height_mul2 ℚ a⁻¹ := by
      rw [sub_mul, mul_assoc (c.ρ j), cast_mul_inv, mul_one, add_sub_cancel, powAct_eq_conj]
    rw [hConjExpand, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = height_mul2 ℚ a⁻¹ from rfl]
    generalize height_mul2 ℚ a⁻¹ = b
    rw [e2]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have r : ∀ j, c.ρ j = rhoLinear ℚ c (Pi.single j 1) + zCombination ℚ c 0 := fun j => by
    rw [map_zero, add_zero, rhoLinear, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (X : Fin n → ℤ) (w : Fin m → ℝ), powAct ℝ a (toR (c.ρ j)) = rhoLinear ℝ c (fun i => X i) + zCombination ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (mem_lie_span_iff_rho_add_central c _).1 ((((exists_singleton_norm_lower_bound g).2.2 c.logHeight2).2.1 (powAct ℚ a (c.ρ j))).1 (by
      rw [conj_act_cast_real]
      exact nz z _ (Submodule.subset_span ⟨_, (mem_lie_span_iff_rho_add_central c _).2 ⟨_, _, r j⟩, rfl⟩)))
    obtain ⟨W, hW⟩ := h2 j
    have f := congrArg π (hW.symm.trans e)
    rw [hπ, map_add, map_smul, (congrArg π (r j)).trans (hπ _ _)] at f
    have : ∀ i, ∃ X : ℤ, (X : ℚ) = y i := fun i => ⟨Pi.single (M := fun _ => ℤ) j 1 i + s W i, by
      rw [← f, Int.cast_add, hs]
      simp [Pi.single_apply]⟩
    choose X hX using this
    refine ⟨X, fun i => w i, ?_⟩
    rw [← conj_act_cast_real, e, toR_add2, to_real_rho_linear, to_real_central_linear]
    simp only [← hX, Rat.cast_intCast]
  choose X w hX using h3
  refine ⟨(of X)ᵀ, fun x v => ?_⟩
  obtain ⟨v', e⟩ := conj_act_preserves_low_lift h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : (of X)ᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X j i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show rhoLinear ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem is_aut_of_power_comparison (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (p : DomainPointsHaveHermitianLifts) (o : HermitianPointsHaveDomainLifts) (z : a ∈ arithmeticSubgroup c.logHeight2) {γ : GL (Fin n) ℤ} (h : UniformPowerComparison c a (hgZero2 ℝ γ)) :
    IsAut2 L J₀ γ := by
  have k : ∀ {a M}, UniformPowerComparison c a M → ∀ x ∈ hermitianDomain2 L J₀, M *ᵥ x ∈ hermitianDomain2 L J₀ := fun h x d =>
    (o g n m L J₀ c h₀ x d).elim fun _ v => mem_hermitianDomain_of_corresponds p h₀ (corresponds_of_power_comparison h₀ l1 routing_lower_bound p h v)
  refine ⟨fun x => Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_, Set.Subset.antisymm ?_ fun x d =>
    ⟨_, k (inv8 h₀ z h (cast_integral_matrix_inv_products γ).2) x d, ?_⟩⟩
  · have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.castRingHom ℝ) = ad L ℝ fun i => y i := fun y => by
      ext p q
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).trans (Eq.trans ?_ (Matrix.map_mul (f := Int.castRingHom ℝ)).symm)
    rw [mp, mp]
    refine (comparison_matrix_conj_ad h₀ h _).trans (congrArg (ad L ℝ · * hgZero2 ℝ γ) (funext fun i => ?_))
    simp [mulVec, dotProduct]
  · rintro _ ⟨x, d, rfl⟩
    exact k h x d
  · change hgZero2 ℝ γ *ᵥ hgZero2 ℝ γ⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]

omit h₀
theorem lowerComparison_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (p : DomainPointsHaveHermitianLifts) (o : HermitianPointsHaveDomainLifts) : LowerComparison := fun g n m L J₀ c h₀ Γ a ⟨_, T, hT, hTSpec⟩ ha => by
  obtain ⟨N, hNPos, hN⟩ := exists_integral_comparison_matrix c h₀ exists_singleton_norm_lower_bound
  let Λ : Subgroup (arithmeticSubgroup c.logHeight2) :=
    { carrier := {δ | ∃ γ ∈ Γ, UniformPowerComparison c δ.1 (hgZero2 ℝ γ)}
      one_mem' := ⟨1, one_mem _, by rw [cast_integral_matrix_one]; exact one3⟩
      mul_mem' := fun ⟨γ, a, h⟩ ⟨γ', b, k⟩ => ⟨_, mul_mem a b, by rw [cast_integral_matrix_mul]; exact mul37 h k⟩
      inv_mem' := fun {δ} ⟨γ, a, h⟩ => ⟨_, inv_mem a, inv8 h₀ δ.2 h (cast_integral_matrix_inv_products γ).2⟩ }
  let red : arithmeticSubgroup c.logHeight2 → MatrixFamily g (ZMod N) := fun δ => height_mul2 (ZMod N) δ.1
  have H0 : ∀ u v, red u = red v → ∃ X : Matrix (Fin n) (Fin n) ℤ, UniformPowerComparison c (u⁻¹ * v).1 (X.map (Int.cast : ℤ → ℝ)) :=
    fun u v e => hN _ (u⁻¹ * v).2 fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun
      (show height_mul2 (ZMod N) 1 = height_mul2 (ZMod N) (u.1⁻¹ * v.1) by
        rw [map_mul, map_one, ← show height_mul2 (ZMod N) u.1 = height_mul2 (ZMod N) v.1 from e, cast_inv_mul]) i) j)
  have H : ∀ u v, red u = red v → ∃ (γ : GL (Fin n) ℤ) (t : T), UniformPowerComparison c (u⁻¹ * v).1 (hgZero2 ℝ γ) ∧ t.1⁻¹ * γ ∈ Γ := fun u v e => by
    obtain ⟨X, hX⟩ := H0 u v e
    obtain ⟨X', hX'⟩ := H0 v u e.symm
    have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ))
      ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans ((power_comparison_unique h₀ (mul37 hX hX') (by
        rw [← Subgroup.coe_mul, show u⁻¹ * v * (v⁻¹ * u) = 1 by group]; exact one3)).trans cast_integral_matrix_one.symm))
    let γ : GL (Fin n) ℤ := ⟨X, X', i, mul_eq_one_comm.1 i⟩
    obtain ⟨t, ht, k⟩ := hTSpec γ (is_aut_of_power_comparison h₀ l1 routing_lower_bound p o (u⁻¹ * v).2 hX)
    exact ⟨γ, ⟨t, ht⟩, hX, k⟩
  choose γ t h1 h2 using fun v => H (Function.invFun red (red v)) v (Function.invFun_eq ⟨v, rfl⟩)
  have := hT.to_subtype
  have : NeZero N := ⟨hNPos.ne'⟩
  refine ⟨Λ, finiteIndex_of_finite_classes Λ (fun v => (red v, t v)) fun u v e => ⟨(γ u)⁻¹ * γ v, ?_, ?_⟩, fun δ ⟨γ, b, h⟩ => ⟨⟨γ, b⟩, fun τ d => ?_⟩⟩
  · have := mul_mem (inv_mem (h2 u)) (h2 v)
    rwa [show t u = t v from congrArg Prod.snd e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · have := mul37 (inv8 h₀ (Subtype.prop _) (h1 u) (cast_integral_matrix_inv_products _).2) (h1 v)
    rwa [show red u = red v from congrArg Prod.fst e, ← cast_integral_matrix_mul, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · obtain ⟨x, -, v⟩ := p g n m L J₀ c h₀ τ d
    have v1 := ha ⟨γ, b⟩ τ x v
    have v2 := corresponds_of_power_comparison h₀ l1 routing_lower_bound p h v
    exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end HermitianTransfer.ConjugationAction
