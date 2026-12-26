/- Reading edition
Defines the subgroup of the lifted symplectic group fixing torus basis vectors, its
induced action on mixed points (τ, z, y), and shows this action matches the Jacobi orbit
relation.
-/

import P.MixedShimura.J.JacobiFormLiftToSiegelModular

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (SubFamily g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

def IsTrivialOn {G : ℕ} {ι : Type} (e : ι → SymplecticIndex G → ℤ) : Subgroup (SubFamily G) where
  carrier := {γ | ∀ j, γ.1 *ᵥ e j = e j}
  one_mem' := fun _ => one_mulVec _
  mul_mem' := fun a b j => by rw [Submonoid.coe_mul, ← mulVec_mulVec, b j, a j]
  inv_mem' := fun {γ} a j => by
    conv_lhs => rw [← a j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
    exact one_mulVec _
def baseForm (H : FiniteCoords) (Γ : Subgroup (SubFamily g)) (n : ℕ) : Subgroup (SubFamily (g + (n + 1))) :=
  hat H Γ (n + 1) ⊓ IsTrivialOn fun j : Fin n => Pi.single (e3 g (n + 1) (.inr (.inr j.succ))) 1
def fiberPoint (T : CoordinateFamily (g + (n + 1))) (y : Fin n → ℂ) : SiegelFiberTorusPoint g n := (tau2 T, remaining_condition (tau2 T) fun i => lowerUnit T i 0, y)
def ua (γ : SubFamily (g + (n + 1))) (p : SiegelFiberTorusPoint g n) : SiegelFiberTorusPoint g n := fiberPoint (act2 γ.1 (signMatrix p)) p.2.2
def firstDiagonalShift (g n : ℕ) (t : ℂ) : CoordinateFamily (g + (n + 1)) := idempotent_combination_mul g (t • single 0 0 1)

theorem is_symm_smul_single_zero_zero {R : Type} [CommRing R] (t : R) : (t • single 0 0 1 : ReducedFourVertexData (n + 1) R).IsSymm :=
  IsSymm.smul (transpose_single _ _ _) t
theorem logDiag_add_corner_isSymm (y : Fin n → ℂ) (t : ℂ) : (size2 y + t • single 0 0 1).IsSymm := (isSymm_diagonal _).add (is_symm_smul_single_zero_zero t)
theorem firstCol_isotropic (l : SymplecticIndex g → ℤ) : (hBoxCompat (firstColumnMatrix n l))ᵀ * J (Fin g) ℚ * hBoxCompat (firstColumnMatrix n l) = 0 := by
  rw [hBoxCompat, colEmbed_map _ Int.cast_zero, Matrix.mul_assoc, mul_colEmbed, colEmbed_transpose_mul]
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
theorem to_real_mul_vec_int_cast (A : MatrixFamily g ℤ) (l : SymplecticIndex g → ℤ) : toR (intToRat A) *ᵥ (fun i => (l i : ℝ)) = fun i => ((A *ᵥ l) i : ℝ) := by
  funext i; simp [toR, intToRat, mulVec, dotProduct]
theorem jacobi_point_add (τ : CoordinateFamily g) (v w : SymplecticIndex g → ℝ) : remaining_condition τ v + remaining_condition τ w = remaining_condition τ (v + w) := by
  rw [remaining_condition, remaining_condition, remaining_condition, ← mulVec_add]; congr 1; funext i; simp
theorem mem_complex_cornerLine_iff {S : CoordinateFamily (n + 1)} : S ∈ baseChangeSubmodule ℂ (hENondegenerate2 n) ↔ ∃ t : ℂ, t • single 0 0 1 = S := by
  have e : ∀ a : ℚ, (a • single 0 0 1 : ReducedFourVertexData (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = (a : ℂ) • single 0 0 1 := fun a => by
    ext i j; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  refine ⟨fun h => Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ h), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    exact Submodule.mem_span_singleton.2 ⟨a, (e a).symm⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨_, Submodule.mem_span_singleton.2 ⟨1, rfl⟩,
      (e 1).trans (by rw [Rat.cast_one, one_smul])⟩)
theorem cornerLine_isSymm : ∀ S ∈ hENondegenerate2 n, S.IsSymm := fun S h => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact is_symm_smul_single_zero_zero a
theorem character_logDiag_add_corner {μ : ReducedFourVertexData (n + 1) ℚ} {α : Fin n → ℕ} (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) (t : ℂ) : traceCharacter μ (size2 y + t • single 0 0 1) = hIdem4 (μ 0 0 * t) * ∏ j, y j ^ α j := by
  have e : (μ.map (Rat.cast : ℚ → ℂ) * (size2 y + t • single 0 0 1)).trace =
      μ 0 0 * t + ∑ j, α j / 2 * (log (y j) / (Real.pi * I)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, size2, add_comm]
    simp [trace, Fin.sum_univ_succ, h, mul_comm]
  rw [traceCharacter, e, hIdem4, hIdem4, mul_add, exp_add, Finset.mul_sum, exp_sum]
  congr 2
  funext j
  have p : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * I * (α j / 2 * (log (y j) / (Real.pi * I))) = α j * log (y j) by field_simp,
    exp_nat_mul, exp_log (hy j)]

variable (H : FiniteCoords) {γ δ : SubFamily (g + (n + 1))} {p q : SiegelFiberTorusPoint g n} {T : CoordinateFamily (g + (n + 1))}
theorem levelSet2 (h : γ ∈ baseForm H Γ n) : ∃ γ₀ ∈ Γ, ∃ (l : SymplecticIndex g → ℤ) (x : ℤ), IsBlockLift γ γ₀ (firstColumnMatrix n l) ((x : ℚ) • single 0 0 1) := by
  obtain ⟨⟨a, γ₀, h0, e⟩, f⟩ := h
  obtain ⟨γ₁, b, κ, d⟩ := H.exists_scaled_trace_projection a
  obtain rfl : γ₀ = γ₁ := Subtype.ext (e.trans (H.base_block_eq_of_lift d))
  have z : ∀ x (j : Fin n), x ≠ .inr (.inr j.succ) → γ.1 (e3 g _ x) (e3 g _ (.inr (.inr j.succ))) = 0 := fun x j hx => by
    simpa [hx] using congrFun (f j) (e3 g _ x)
  obtain ⟨l, rfl⟩ : ∃ l, b = firstColumnMatrix n l := ⟨fun i => b i 0, Matrix.ext fun i j =>
    Fin.cases rfl (fun j => (d.hb i _).trans (z _ j nofun)) j⟩
  have k := d.central_correction_eq_entry
  simp only [firstCol_isotropic, smul_zero, sub_zero] at k
  have hKappaSuccZero : ∀ i (j : Fin n), κ i j.succ = 0 := fun i j => by rw [k, z (.inr (.inl i)) j nofun, Int.cast_zero]
  refine ⟨γ₀, h0, l, γ.1 (e3 g _ (.inr (.inl 0))) (e3 g _ (.inr (.inr 0))), ?_⟩
  convert d
  clear * - k hKappaSuccZero d
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [k]
    · rw [d.hyPolar.apply, hKappaSuccZero]; simp [(Fin.succ_ne_zero i).symm]
  · rw [hKappaSuccZero]; simp [(Fin.succ_ne_zero j).symm]

theorem exists_lift_first_column {γ₀ : SubFamily g} (h : γ₀ ∈ Γ) (l : SymplecticIndex g → ℤ) : ∃ γ ∈ baseForm H Γ n, IsBlockLift γ γ₀ (firstColumnMatrix n l) (((0 : ℤ) : ℚ) • single 0 0 1) := by
  obtain ⟨γ, d⟩ := H.exists_block_lift_of_integral_correction γ₀ (firstColumnMatrix n l) (is_symm_smul_single_zero_zero ((0 : ℤ) : ℚ)) fun i j => ⟨0, by simp [firstCol_isotropic]⟩
  refine ⟨γ, ⟨⟨d.gammaValid, γ₀, h, (H.base_block_eq_of_lift d).symm⟩, fun j => funext fun x => Int.cast_injective (α := ℚ) ?_⟩, d⟩
  obtain ⟨x, rfl⟩ := (e3 g _).surjective x
  rw [mulVec_single_one]
  refine (congrFun (congrFun d.eq _) _).trans ?_
  rw [jacobiBlockMatrix, firstCol_isotropic]
  rcases x with i | i | i <;> simp [matrixBlock, hBoxCompat, firstColumnMatrix, Pi.single_apply, one_apply]

include H
theorem action_pointToModel_of_decomp {γ₀ : SubFamily g} {l : SymplecticIndex g → ℤ} {x : ℤ} (d : IsBlockLift γ γ₀ (firstColumnMatrix n l) ((x : ℚ) • single 0 0 1)) {τ : CoordinateFamily g}
    (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) {s : CoordinateFamily (n + 1)} (hs : s.IsSymm) : act2 γ.1 (point2 τ (firstColumnMatrix n v) s) =
      point2 (act2 γ₀.1 τ) (firstColumnMatrix n (toR (intToRat γ₀.1) *ᵥ v + fun i => (l i : ℝ)))
        (s + ((x - logDeriv2 (fun i => l i) (toR (intToRat γ₀.1) *ᵥ v) : ℝ) : ℂ) • single 0 0 1) := by
  have e : realMatrix (hBoxCompat (firstColumnMatrix n l)) = firstColumnMatrix n fun i => (l i : ℝ) := by
    rw [hBoxCompat, colEmbed_map _ Int.cast_zero, realMatrix, colEmbed_map _ Rat.cast_zero]; simp
  rw [H.action_on_grid_components hτ _ hs d, shift2, e, mul_colEmbed, ← colEmbed_add, scaledBoxBudget, Matrix.mul_assoc, Matrix.mul_assoc, mul_colEmbed, colEmbed_transpose_mul, mul_colEmbed, colEmbed_transpose_mul,
    ← logDeriv2, ← logDeriv2, symplecticPairing_antisymm]
  clear * -
  congr 2
  ext i j
  simp only [local_rules, realMatrix, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem projectPoint_pointToModel {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) {s : CoordinateFamily (n + 1)} (hs : s.IsSymm) (y : Fin n → ℂ) :
    fiberPoint (point2 τ (firstColumnMatrix n v) s) y = (τ, remaining_condition τ v, y) := by rw [fiberPoint, H.tau_point_to_model hτ _ hs, H.lowerUnit_pointToModel hτ _ hs]; rfl
theorem projectPoint_add_slot (h : T ∈ siegelBlockMatrices g (n + 1)) (t : ℂ) (y : Fin n → ℂ) : fiberPoint (T + firstDiagonalShift g n t) y = fiberPoint T y := by
  rw [fiberPoint, firstDiagonalShift, (H.symmetric_corner_translation h (is_symm_smul_single_zero_zero t)).2.1, H.lowerUnit_add_corner h (is_symm_smul_single_zero_zero t), fiberPoint]
theorem add_slot_mem_domain (h : T ∈ siegelBlockMatrices g (n + 1)) (t : ℂ) : T + firstDiagonalShift g n t ∈ siegelBlockMatrices g (n + 1) := (H.symmetric_corner_translation h (is_symm_smul_single_zero_zero t)).1
theorem action_add_slot_of_fixesLow (a : FixesLowVectors γ) (h : T ∈ siegelBlockMatrices g (n + 1)) (t : ℂ) : act2 γ.1 (T + firstDiagonalShift g n t) = act2 γ.1 T + firstDiagonalShift g n t :=
  ((H.symmetric_corner_translation h (is_symm_smul_single_zero_zero t)).2.2.2 γ a).1
theorem add_slot_add_slot (h : T ∈ siegelBlockMatrices g (n + 1)) (t u : ℂ) : T + firstDiagonalShift g n t + firstDiagonalShift g n u = T + firstDiagonalShift g n (t + u) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  rw [firstDiagonalShift, firstDiagonalShift, firstDiagonalShift, ← H.point_to_model_add_corner hτ v hs, ← H.point_to_model_add_corner hτ v hs, ← H.point_to_model_add_corner hτ v (hs.add (is_symm_smul_single_zero_zero t)), add_smul, add_assoc]
theorem actOnMixedPoint_of_decomp {γ₀ : SubFamily g} {l : SymplecticIndex g → ℤ} {x : ℤ} (d : IsBlockLift γ γ₀ (firstColumnMatrix n l) ((x : ℚ) • single 0 0 1)) {τ : CoordinateFamily g}
    (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) (y : Fin n → ℂ) : ua γ (τ, remaining_condition τ v, y) =
      (act2 γ₀.1 τ, remaining_condition (act2 γ₀.1 τ) (toR (intToRat γ₀.1) *ᵥ v + fun i => (l i : ℝ)), y) := by
  rw [ua, embedPoint_eq_pointToModel, action_pointToModel_of_decomp H d hτ v (logDiag_add_corner_isSymm y _), projectPoint_pointToModel H (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ) _ ((logDiag_add_corner_isSymm y _).add (is_symm_smul_single_zero_zero _))]
theorem coord_diagSlot_eq_mul (b1 : hBOne) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (j : Fin n) (x : LayeredIndex g M) : co M (point2 τ (firstColumnMatrix n v) (size2 y + t • single 0 0 1)) (some ⟨(j.succ, j.succ), le_rfl⟩, x) =
      co M (point2 τ (firstColumnMatrix n v) (size2 y + t • single 0 0 1)) (none, x) * y j := by
  have m := H.mem_hom_iff_intertwines hτ (firstColumnMatrix n v) (logDiag_add_corner_isSymm y t)
  rw [co_eq_theta_mul_trace_character b1 m, co_eq_theta_mul_trace_character b1 m, H.lowerUnit_pointToModel hτ _ (logDiag_add_corner_isSymm y t), H.subspaceBlock_pointToModel hτ _ (logDiag_add_corner_isSymm y t),
    character_logDiag_add_corner (α := Pi.single j 1) (fun i => by simp [segmentProfile, pairIndicator, Pi.single_apply]) hy,
    character_logDiag_add_corner (α := 0) (fun i => by simp [segmentProfile, pairIndicator]) hy,
    show (firstColumnMatrix n v *ᵥ fun i => (pairIndicator (some ⟨(j.succ, j.succ), le_rfl⟩) i : ℝ)) = firstColumnMatrix n v *ᵥ fun i => (pairIndicator none i : ℝ) by
      funext i; simp [mulVec, dotProduct, firstColumnMatrix, pairIndicator, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]]
  simp [segmentProfile, pairIndicator, hIdem4, (Fin.succ_ne_zero j).symm, Pi.single_apply, pow_ite]

theorem theta_rel_iff_exists_group_slot (hGridInvariance : MumfordTateAlgebraStatement) (D : AsympMonotone g (n + 1) M (hENondegenerate2 n)) (h : T ∈ siegelBlockMatrices g (n + 1)) {T'} (h' : T' ∈ siegelBlockMatrices g (n + 1)) :
    NonzeroScalarProportional (D.θ T) (D.θ T') ↔ ∃ δ ∈ degree_closure_realization g (n + 1) M, ∃ t, T' = act2 δ.1 (T + firstDiagonalShift g n t) := by
  refine (D.sep T h T' h').trans (exists_congr fun δ => and_congr_right fun _ => ?_)
  rw [(((hGridInvariance g _).2.2 T h).2.2.2.2.2 _ cornerLine_isSymm).2.2.2]
  exact ⟨fun ⟨_, ⟨_, a, b⟩, e⟩ => (mem_complex_cornerLine_iff.1 a).imp fun t f => by rw [e, b, ← f, firstDiagonalShift],
    fun ⟨t, e⟩ => ⟨_, ⟨_, mem_complex_cornerLine_iff.2 ⟨t, rfl⟩, rfl⟩, e⟩⟩

variable (hRegimeBound : JacobiRealModelStatement)
include hRegimeBound
omit H in
theorem exists_standard_form_of_mem (h : p ∈ univ2 g n) : ∃ τ ∈ siegelProof g, ∃ v y, (∀ j, y j ≠ 0) ∧ p = (τ, remaining_condition τ v, y) := by
  obtain ⟨v, e⟩ := ((hRegimeBound g).1 _ h.1).1 p.2.1
  exact ⟨_, h.1, v, _, h.2, by rw [e]⟩
theorem lift_mem_and_project_lift (h : p ∈ univ2 g n) : signMatrix p ∈ siegelBlockMatrices g (n + 1) ∧ fiberPoint (signMatrix p) p.2.2 = p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := exists_standard_form_of_mem hRegimeBound h
  rw [embedPoint_eq_pointToModel]
  exact ⟨H.mem_hom_iff_intertwines hτ _ (logDiag_add_corner_isSymm y _), projectPoint_pointToModel H hτ v (logDiag_add_corner_isSymm y _) y⟩
theorem action_mem_and_exists_diagonal_shift (a : γ ∈ baseForm H Γ n) (h : p ∈ univ2 g n) : ua γ p ∈ univ2 g n ∧ ∃ t, signMatrix (ua γ p) = act2 γ.1 (signMatrix p + firstDiagonalShift g n t) := by
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := exists_standard_form_of_mem hRegimeBound h
  obtain ⟨γ₀, -, l, x, d⟩ := levelSet2 H a
  rw [actOnMixedPoint_of_decomp H d hτ, embedPoint_eq_pointToModel, embedPoint_eq_pointToModel]
  refine ⟨⟨CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ, hy⟩, jacobiPhase (act2 γ₀.1 τ) (toR (intToRat γ₀.1) *ᵥ v + fun i => (l i : ℝ)) - jacobiPhase τ v -
    ((x - logDeriv2 (fun i => l i) (toR (intToRat γ₀.1) *ᵥ v) : ℝ) : ℂ), ?_⟩
  rw [firstDiagonalShift, ← H.point_to_model_add_corner hτ _ (logDiag_add_corner_isSymm y _), action_pointToModel_of_decomp H d hτ v ((logDiag_add_corner_isSymm y _).add (is_symm_smul_single_zero_zero _))]
  congr 1
  module
theorem actOnMixedPoint_mul (a : γ ∈ baseForm H Γ n) (b : δ ∈ baseForm H Γ n) (h : p ∈ univ2 g n) : ua (δ * γ) p = ua δ (ua γ p) := by
  obtain ⟨t, e⟩ := (action_mem_and_exists_diagonal_shift H hRegimeBound a h).2
  have m := (lift_mem_and_project_lift H hRegimeBound h).1
  rw [ua.eq_1 δ, e, ← H.action_mul_apply3 a.1.1 b.1.1 (add_slot_mem_domain H m t), action_add_slot_of_fixesLow H (FixesLowVectors.mul b.1.1 a.1.1) m,
    projectPoint_add_slot H (H.arithmetic_action_mem (FixesLowVectors.mul b.1.1 a.1.1) m)]
  rfl
theorem jacobiOrbitRel_iff_exists_fixedTorus (h : p ∈ univ2 g n) : jacobiOrbitRel Γ p q ↔ ∃ γ ∈ baseForm H Γ n, q = ua γ p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := exists_standard_form_of_mem hRegimeBound h
  simp only [jacobiOrbitRel, jacobi_point_add, ((hRegimeBound g).1 τ hτ).2, mulVec_add, to_real_mul_vec_int_cast]
  constructor
  · rintro ⟨γ₀, a, l, rfl⟩
    obtain ⟨γ, b, d⟩ := exists_lift_first_column (n := n) H a (γ₀.1 *ᵥ l)
    exact ⟨γ, b, (actOnMixedPoint_of_decomp H d hτ v y).symm⟩
  · rintro ⟨γ, a, rfl⟩
    obtain ⟨γ₀, b, l, x, d⟩ := levelSet2 H a
    refine ⟨γ₀, b, γ₀⁻¹.1 *ᵥ l, ?_⟩
    rw [actOnMixedPoint_of_decomp H d hτ, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mulVec]

end MixedShimura2.ProjectiveTransfer
