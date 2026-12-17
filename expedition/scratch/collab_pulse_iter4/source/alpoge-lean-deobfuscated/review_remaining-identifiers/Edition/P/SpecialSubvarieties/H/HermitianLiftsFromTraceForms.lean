/- Reading edition
Uses the trace form of a rational representation and the reflection 1 + 2·ad(x)² to show
that corresponding points give complex structures with positive definite forms, lying in
the Hermitian domain.
-/

import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.HermitianLiftConstruction
open Matrix Complex Siegel4 Finset HermitianTransfer.B
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization SubvarietyBasicProperties BlockLieProducts hHost extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

theorem trace_mul_pos {κ : Type} [Fintype κ] [DecidableEq κ] {G A A' : Matrix κ κ ℝ} (p : G.PosDef) (e : Aᵀ * G = G * A')
    (n : A ≠ 0) : 0 < (A * A').trace := by
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := A.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mul,
    trace_mul_comm] at this

theorem trace_pos_of_infSymplectic (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {A : MatrixFamily g ℝ} (a : IsInfinitesimallySymplectic A) (n : A ≠ 0) :
    0 < (A * (hcLe2 τ * A * hcLe2 τ)).trace := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  refine trace_mul_pos p ?_ n
  unfold IsInfinitesimallySymplectic at a
  unfold extendModuli
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * s * A * hcLe2 τ - a * hcLe2 τ

variable (L) in
abbrev exceptionRateNNReal (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • ad L ℝ x ^ 2

theorem polynomial_matrix_degree_bounds {T : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (s : Tᵀ = T) (i : (ad L ℝ x)ᵀ * T + T * ad L ℝ x = 0) :
    (-(T * exceptionRateNNReal L x)).IsHermitian := by
  refine IsHermitian.neg ?_
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, s, transpose_add, transpose_one, transpose_smul,
    pow_two, transpose_mul, exceptionRateNNReal, pow_two, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) (ad L ℝ x)ᵀ * i + (ad L ℝ x)ᵀ * i - i * ad L ℝ x - i * ad L ℝ x

variable (c : PeriodRepresentation L J₀ g m)

theorem exists_projection2 {R : Type} [Field R] [CharZero R] (h₀ : J₀ ∈ periodPoints2 L) :
    ∃ π : MatrixFamily g R →ₗ[R] Fin n → R, ∀ x w, π (rhoLinear R c x + zCombination R c w) = x := by
  obtain ⟨p, hp⟩ := ((zCombination R c).range.mkQ ∘ₗ rhoLinear R c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact rho_argument_eq_mod_centralizer c h₀ (fun _ => Commute.zero_left _) (central_commutes_rho c w) (by rw [map_zero, add_zero, zero_add, hw]))
  refine ⟨p ∘ₗ (zCombination R c).range.mkQ, fun x w => ?_⟩
  have : (zCombination R c).range.mkQ (zCombination R c w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  rw [LinearMap.comp_apply, map_add, this, add_zero]
  exact LinearMap.congr_fun hp x

theorem holds_of_mem_domain (locUnif : LocalUniformization) {𝔥 : Lie g} (h : Siegel2.IsSymplecticLieSubalgebra 𝔥) {Y : MatrixFamily g ℝ} (y : Y ∈ project2 𝔥) : IsInfinitesimallySymplectic Y := by
  obtain ⟨𝔰, h1, h2⟩ := (locUnif g).2.1
  exact (h2 Y).1 (Submodule.span_mono (Set.image_mono fun A a => (h1 A).2 (h A a)) y)

theorem rhoLinear_isInfSymplectic (locUnif : LocalUniformization) (y : Fin n → ℝ) : IsInfinitesimallySymplectic (rhoLinear ℝ c y) :=
  holds_of_mem_domain locUnif (generated_lie_is_symplectic c locUnif) ((mem_real_span_iff_rho_add_central c _).2 ⟨y, 0, by rw [map_zero, add_zero]⟩)

def traceForm2 (R : Type) [Field R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((c.ρ i).map (Rat.cast : ℚ → R) * (c.ρ j).map (Rat.cast : ℚ → R)).trace

section
variable {R : Type} [Field R] [CharZero R]
theorem dotProduct_traceForm (x y : Fin n → R) : x ⬝ᵥ traceForm2 c R *ᵥ y = (rhoLinear R c x * rhoLinear R c y).trace := by
  rw [rhoLinear, Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, mul_sum, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
theorem traceForm_transpose : (traceForm2 c R)ᵀ = traceForm2 c R := Matrix.ext fun i j => by
  rw [transpose_apply, traceForm2, of_apply, of_apply, trace_mul_comm]
theorem ad_skew_traceForm (x : Fin n → R) : (ad L R x)ᵀ * traceForm2 c R + traceForm2 c R * ad L R x = 0 := matrix_ext_of_dot_mul_vec fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dotProduct_traceForm, dotProduct_traceForm,
    rho_linear_bracket, rho_linear_bracket, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    trace_mul_comm (rhoLinear R c x), mul_assoc, mul_assoc]
  ring
end

section
variable {x : Fin n → ℝ} (s : c.coordinateEmbedding2 x * c.coordinateEmbedding2 x = -1)
include s
theorem epsilon_eq_first_offset_mul_ratio (y : Fin n → ℝ) : rhoLinear ℝ c (exceptionRateNNReal L x *ᵥ y) = -(c.coordinateEmbedding2 x * rhoLinear ℝ c y * c.coordinateEmbedding2 x) := by
  have e := affine_commutator_rho c x y
  rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, ← affine_commutator_rho]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at e ⊢
  linear_combination (norm := noncomm_ring) e * c.coordinateEmbedding2 x - c.coordinateEmbedding2 x * e + s * rhoLinear ℝ c y + rhoLinear ℝ c y * s

theorem ResidueVector : ad L ℝ x ^ 3 = -ad L ℝ x := by
  have : exceptionRateNNReal L x * ad L ℝ x = -ad L ℝ x := matrix_ext_of_dot_mul_vec fun u y => congrArg _ (rho_linear_injective c (by
    have e := affine_commutator_rho c x y
    rw [← mulVec_mulVec, epsilon_eq_first_offset_mul_ratio c s, neg_mulVec, map_neg]
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [two_smul] at e ⊢
    linear_combination (norm := noncomm_ring) c.coordinateEmbedding2 x * e * c.coordinateEmbedding2 x - e - s * rhoLinear ℝ c y * c.coordinateEmbedding2 x + c.coordinateEmbedding2 x * rhoLinear ℝ c y * s))
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [exceptionRateNNReal, two_smul] at this ⊢
  linear_combination (norm := noncomm_ring) this

theorem ad_mul_reflection_eq (y : Fin n → ℝ) : ad L ℝ y * exceptionRateNNReal L x = exceptionRateNNReal L x * ad L ℝ (exceptionRateNNReal L x *ᵥ y) :=
  matrix_ext_of_dot_mul_vec fun u v => congrArg _ (rho_linear_injective c (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, rho_linear_bracket, epsilon_eq_first_offset_mul_ratio c s, epsilon_eq_first_offset_mul_ratio c s, rho_linear_bracket, epsilon_eq_first_offset_mul_ratio c s]
    linear_combination (norm := noncomm_ring) c.coordinateEmbedding2 x * rhoLinear ℝ c v * c.coordinateEmbedding2 x * rhoLinear ℝ c y * s
      - s * rhoLinear ℝ c y * c.coordinateEmbedding2 x * rhoLinear ℝ c v * c.coordinateEmbedding2 x))
end

variable {c}
theorem spliceInputs_sq_eq_neg_one (l1 : coefficientNorm2) {τ : CoordinateFamily g} {x : Fin n → ℝ} (h : c.Corresponds τ x) : c.coordinateEmbedding2 x * c.coordinateEmbedding2 x = -1 :=
  h.2 ▸ ((l1 g).1 τ h.1.1).1

theorem neg_traceForm_mul_reflection_posDef (l1 : coefficientNorm2) (locUnif : LocalUniformization) {τ : CoordinateFamily g} {x : Fin n → ℝ} (h : c.Corresponds τ x) : (-(traceForm2 c ℝ * exceptionRateNNReal L x)).PosDef :=
  .of_dotProduct_mulVec_pos (polynomial_matrix_degree_bounds (traceForm_transpose c) (ad_skew_traceForm c x)) fun y hyPos => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_traceForm, epsilon_eq_first_offset_mul_ratio c (spliceInputs_sq_eq_neg_one l1 h), mul_neg, trace_neg, neg_neg,
      ← h.2]
    exact trace_pos_of_infSymplectic l1 h.1.1 (rhoLinear_isInfSymplectic c locUnif y) fun e => hyPos (rho_linear_injective c (e.trans (map_zero _).symm))

theorem mem_periodPoints (l1 : coefficientNorm2) (locUnif : LocalUniformization) (h₀ : J₀ ∈ periodPoints2 L) {τ : CoordinateFamily g} {x : Fin n → ℝ} (h : c.Corresponds τ x) : x ∈ periodPoints2 L :=
  ⟨ResidueVector c (spliceInputs_sq_eq_neg_one l1 h), .of_dotProduct_mulVec_pos (polynomial_matrix_degree_bounds killing_matrix_transpose (ad_skew_killing x)) fun y hyPos => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, killing_eq_trace_ad_mul, ← trace_neg, ← mul_neg]
    refine trace_mul_pos (neg_traceForm_mul_reflection_posDef l1 locUnif h) ?_ fun e => hyPos (eq_zero_of_ad_eq_zero h₀ e)
    have a := ad_skew_traceForm c y
    have b := ad_mul_reflection_eq c (spliceInputs_sq_eq_neg_one l1 h) y
    change _ = _ * -ad L ℝ (exceptionRateNNReal L x *ᵥ y)
    generalize ad L ℝ (exceptionRateNNReal L x *ᵥ y) = E at *
    generalize exceptionRateNNReal L x = θ at *
    linear_combination (norm := noncomm_ring) traceForm2 c ℝ * b - a * θ⟩

variable (c)
def rhoLieSubalgebra : Lie g := { (rhoLinear ℚ c).range with
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, rho_linear_bracket c x y⟩ }

theorem linearCombination_mem_realSpan {k : ℕ} (𝔨 : Lie g) (v : Fin k → MatrixFamily g ℚ) (h : ∀ i, v i ∈ 𝔨) (x : Fin k → ℝ) :
    Fintype.linearCombination ℝ (fun i => (v i).map (Rat.cast : ℚ → ℝ)) x ∈ project2 𝔨 := by
  rw [Fintype.linearCombination_apply]
  exact (project2 𝔨).sum_mem fun i _ => (project2 𝔨).smul_mem _ (Submodule.subset_span ⟨_, h i, rfl⟩)

theorem mem_realSpan_imageLie_iff (Y : MatrixFamily g ℝ) : Y ∈ project2 (rhoLieSubalgebra c) ↔ ∃ x, rhoLinear ℝ c x = Y := by
  refine ⟨fun h => (Submodule.span_le (p := (rhoLinear ℝ c).range)).2 ?_ h, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (to_real_rho_linear c x).symm⟩
  · rintro ⟨x, rfl⟩
    exact linearCombination_mem_realSpan (rhoLieSubalgebra c) c.ρ (fun i => ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩) x

theorem exists_corresponding_of_mem_domain (l1 : coefficientNorm2) (locUnif : LocalUniformization) (energyBounds : SubvarietyBasicProperties) (hBlock5 : BlockLieProducts) {τ : CoordinateFamily g} (h : τ ∈ domain2 c.logHeight2) : ∃ x, c.Corresponds τ x := by
  have o := base_point_corresponds c l1
  obtain ⟨N, e, -⟩ := (hBlock5 g c.τ₀).2.1 _ (scaleFilter locUnif o)
  have N' : TorsionMatrixCompatibility (rhoLieSubalgebra c) c.τ₀ := ⟨c.mem, fun A ⟨x, a⟩ => generated_lie_is_symplectic c locUnif A ((mem_lie_span_iff_rho_add_central c A).2 ⟨x, 0, by rw [map_zero, add_zero, a]⟩),
    fun A ⟨x, a⟩ => (mem_realSpan_imageLie_iff c _).2 (by rw [o.2, ← a, to_real_rho_linear, affine_commutator_rho, ← map_smul]; exact ⟨_, rfl⟩)⟩
  obtain ⟨y, hy⟩ := (mem_realSpan_imageLie_iff c _).1 (((energyBounds g _ _ N).2.2.2.1 _ N').1.2 (by
    rw [lie_intersection_eq_rho_ad_range l1 o]
    rintro _ ⟨y, -, rfl⟩
    exact (mem_realSpan_imageLie_iff c _).2 ⟨y, rfl⟩) (e ▸ h)).2
  refine ⟨J₀ + (1 / 2 : ℝ) • y, h, ?_⟩
  rw [double_eq_add, map_add, map_smul, hy, o.2, double_eq_add]
  module

theorem bilin_reduction (l1 : coefficientNorm2) (locUnif : LocalUniformization) (energyBounds : SubvarietyBasicProperties) (hBlock5 : BlockLieProducts) (a3 : hHost) : DomainPointsHaveHermitianLifts := fun g n m L J₀ c h₀ τ h => by
  obtain ⟨π, hπ⟩ := exists_projection2 (R := ℝ) c h₀
  have hC := base_point_corresponds c l1
  have e : ∀ τ x, c.Corresponds τ x → (1 / 2 : ℝ) • π (hcLe2 τ) = x := fun τ x o => by
    rw [o.2, double_eq_add, ← map_smul (rhoLinear ℝ c), hπ, smul_smul]
    simp
  have d : IsPreconnected (domain2 c.logHeight2) := by
    obtain ⟨N, e, -⟩ := (hBlock5 g c.τ₀).2.1 _ (scaleFilter locUnif hC)
    obtain ⟨D, Φ, ch⟩ := a3 g _ _ N
    rw [e, ← ch.commutant_bound_of_pow_sub]
    exact ch.conv.isPreconnected.image _ ch.holomorphic.continuousOn
  obtain ⟨x, o⟩ := exists_corresponding_of_mem_domain c l1 locUnif energyBounds hBlock5 h
  refine ⟨x, (d.image (fun τ => (1 / 2 : ℝ) • π (hcLe2 τ)) ((π.continuous_of_finiteDimensional.comp_continuousOn
    ((l1 g).2.2.1.mono (t := domain2 c.logHeight2) fun _ h => h.1)).const_smul (1 / 2 : ℝ))).subset_connectedComponentIn ⟨_, hC.1, e _ _ hC⟩ ?_ ⟨τ, h, e _ _ o⟩, o⟩
  rintro _ ⟨τ, h, rfl⟩
  obtain ⟨x, o⟩ := exists_corresponding_of_mem_domain c l1 locUnif energyBounds hBlock5 h
  exact (congrArg (· ∈ periodPoints2 L) (e _ _ o)).mpr (mem_periodPoints l1 locUnif h₀ o)

variable {c}
theorem mem_hermitianDomain_of_corresponds (p : DomainPointsHaveHermitianLifts) (h₀ : J₀ ∈ periodPoints2 L) {τ : CoordinateFamily g} {x : Fin n → ℝ} (h : c.Corresponds τ x) : x ∈ hermitianDomain2 L J₀ :=
  let ⟨_, d, o⟩ := p g n m L J₀ c h₀ τ h.1
  affine_representation_injective c (o.2.symm.trans h.2) ▸ d

end HermitianTransfer.HermitianLiftConstruction
