/- Reading edition
Describes special loci in the mixed Siegel space via Lie data, rational subspaces and
translates, and combines transport results to reduce mixed special subvarieties to these
explicit chart descriptions.
-/

import P.MixedShimura.D.DiagonalTorusBlockSubspaces

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def mixedSpecialLocus (𝔥 : Lie g) (B : Submodule ℚ (SymplecticIndex g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Set (CoordinateFamily (g + (n + 1))) :=
  {T | ∃ τ ∈ domain2 𝔥, ∃ v ∈ spanOver2 ℝ (B : Set (SymplecticIndex g → ℚ)), ∃ w ∈ spanOver2 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = point2 τ (firstColumnMatrix n v) (fiberDiagonal a w)}
def translatedFiberDomain (𝔥 : Lie g) (B : Submodule ℚ (SymplecticIndex g → ℚ)) (v₀ : SymplecticIndex g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (CoordinateFamily (g + (n + 1))) :=
  {T | ∃ τ ∈ domain2 𝔥, ∃ v ∈ spanOver2 ℝ (B : Set (SymplecticIndex g → ℚ)), ∃ w ∈ spanOver2 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = point2 τ (firstColumnMatrix n fun i => (v₀ i : ℝ) + v i) (fiberDiagonal a fun j => (w₀ j : ℂ) + w j)}
abbrev fiberLie (𝔥 : Lie g) (B : Submodule ℚ (SymplecticIndex g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Lie (g + (n + 1)) :=
  mk true 𝔥 (B.map (firstColLinear ℚ (SymplecticIndex g) n)) (fiberDiagonalSubspace L)
theorem mem_locus_iff_admissible {𝔪 : Lie (g + r)} {T₀ : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔪 T₀) (T : CoordinateFamily (g + r)) : T ∈ lieLocus 𝔪 T₀ ↔ IsAdmissibleExtension 𝔪 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using add_mem a.2 h.2.2⟩, fun a => ⟨a.1, sub_mem a.2.2 h.2.2⟩⟩
theorem mem_domain_iff3 (l1 : coefficientNorm2) {𝔥 : Lie g} {τ : CoordinateFamily g} : τ ∈ domain2 𝔥 ↔ τ ∈ siegelProof g ∧ hcLe2 τ ∈ project2 𝔥 :=
  and_congr_right fun h => ⟨fun ⟨J, a, b⟩ => ((((l1 g).1 τ h).2.2.2.2 J).1 b) ▸ a,
    fun a => ⟨_, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩
theorem chartData_subset_points {𝔥 : Lie g} {B v₀ L w₀} : chartData2 (n := n) 𝔥 B v₀ L w₀ ⊆ univ2 g n := by
  rintro p ⟨a, -, w, -, e⟩
  exact ⟨a.1, fun j => by rw [e]; exact exp_ne_zero _⟩

structure PointCountHypotheses : Prop where
  H : FiniteCoords
  l1 : coefficientNorm2
  localUniformization2 : LocalUniformization
  blockLieProducts2 : BlockLieProducts
  lieTransport2 : LieDomainTransportByIsomorphism
  hGridInvariance : MumfordTateAlgebraStatement
  hNonEmptyStep : ConjugationTransportStatement
  hStepAux26 : UnipotentDecompositionStatement
  hFinalStep8 : WeaklySpecialChartStatement
  hStabilizer3 : AnalyticCoveringStatement
  b1 : hBOne
namespace PointCountHypotheses
variable (Y : PointCountHypotheses)
include Y
theorem translation_matrix_symplectic (b : IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ} (h : c.IsSymm) : IsLowFixingSymplectic (jacobiBlockMatrix 1 b c) :=
  (((Y.H.rho_inv_mul_rho g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem translation_action_point_and_is_symm {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : IsPowerProductForm g r ℝ) {s : CoordinateFamily r} (hs : s.IsSymm) (b : IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ}
    (h : c.IsSymm) : rationalSymplecticAction (jacobiBlockMatrix 1 b c) (point2 τ v s) = point2 τ (v + realMatrix b) (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v)) ∧
      (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v)).IsSymm := by
  have e : toR (1 : MatrixFamily g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have a := ((Y.H.base_ad_cube_mul_vec g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h
  have b' := Y.H.shift_isSymm 1 b h v
  rw [shift2] at b'
  rw [e, Matrix.one_mul] at a b'
  rw [((Y.H.routing_lower_bound g).2.2.1 τ).1] at a
  exact ⟨a, hs.add (complexify_isSymm b')⟩
theorem trans {α : MatrixFamily (g + r) ℚ} (p : IsLowFixingSymplectic α) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : IsAdmissibleExtension 𝔩 T) (u : modular_uniform_below_budget g 𝔲 ≤ 𝔩) :
    ∃ liePrime, IsAdmissibleExtension liePrime (rationalSymplecticAction α T) ∧ modular_uniform_below_budget g 𝔲 ≤ liePrime ∧ rationalSymplecticAction α '' lieLocus 𝔩 T = lieLocus liePrime (rationalSymplecticAction α T) ∧ hFinMod liePrime (rationalSymplecticAction α T) = hFinMod 𝔩 T := by
  obtain ⟨liePrime, j⟩ := (Y.lieTransport2 _ _ p.1).1 𝔩
  obtain ⟨-, x, y, z⟩ := ((Y.hNonEmptyStep g r _ p).2.2.2 𝔩 liePrime j).2.2 T a.1
  refine ⟨liePrime, x a, fun A hA => ?_, y, z⟩
  have d := SymplecticGroup.symplectic_det p.1
  have e : α * (α⁻¹ * A * α) * α⁻¹ = A := by
    rw [Matrix.mul_assoc α⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ d, Matrix.mul_nonsing_inv_cancel_right _ _ d]
  have k := (j _).1 (u (((Y.hNonEmptyStep g r _ p).2.1 𝔲 (α⁻¹ * A * α)).2 (by rw [e]; exact hA)))
  rwa [e] at k
theorem exists_shift_for_translation_action {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) (v₀ : SymplecticIndex g → ℚ) (a₀ : ℚ) (w₀ : Fin n → ℚ) : ∃ t : ℂ, ∀ a w,
    rationalSymplecticAction (jacobiBlockMatrix 1 (firstColumnMatrix n v₀) (fiberDiagonal a₀ w₀)) (point2 τ (firstColumnMatrix n v) (fiberDiagonal a w)) =
      point2 τ (firstColumnMatrix n fun i => (v₀ i : ℝ) + v i) (fiberDiagonal (a + t) fun j => (w₀ j : ℂ) + w j) := by
  obtain ⟨t, ht⟩ := exists_pairing_eq_torusDiag (n := n) (fun i => (v₀ i : ℝ)) v
  have e1 : realMatrix (firstColumnMatrix n v₀) = firstColumnMatrix n fun i => (v₀ i : ℝ) := colEmbed_map _ Rat.cast_zero v₀
  have e2 : realMatrix (fiberDiagonal a₀ w₀) = fiberDiagonal (a₀ : ℝ) fun j => (w₀ j : ℝ) := map_fiber_diagonal (Rat.castHom ℝ) a₀ w₀
  have hOfRealCompat : ∀ (a : ℝ) (w : Fin n → ℝ), local_rules (fiberDiagonal a w) = fiberDiagonal (a : ℂ) fun j => (w j : ℂ) := map_fiber_diagonal ofRealHom
  refine ⟨(((a₀ : ℝ) + 2⁻¹ * t : ℝ) : ℂ), fun a w => ?_⟩
  rw [(Y.translation_action_point_and_is_symm hτ _ (torusDiag_isSymm a w) _ (torusDiag_isSymm a₀ w₀)).1, e1, e2, ht, smul_fiber_diagonal, fiber_diagonal_add, hOfRealCompat, fiber_diagonal_add, ← colEmbed_add]
  congr 2
  · exact add_comm _ _
  · funext j
    simp [add_comm]
theorem move (𝔥 : Lie g) (B) (v₀ : SymplecticIndex g → ℚ) (L) (a₀ : ℚ) (w₀ : Fin n → ℚ) :
    rationalSymplecticAction (jacobiBlockMatrix 1 (firstColumnMatrix n v₀) (fiberDiagonal a₀ w₀)) '' mixedSpecialLocus 𝔥 B L = translatedFiberDomain 𝔥 B v₀ L w₀ := by
  ext T
  constructor
  · rintro ⟨_, ⟨τ, hτ, v, hWitness, w, hw, a, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Y.exists_shift_for_translation_action hτ.1 v v₀ a₀ w₀
    exact ⟨τ, hτ, v, hWitness, w, hw, _, ht a w⟩
  · rintro ⟨τ, hτ, v, hWitness, w, hw, a, rfl⟩
    obtain ⟨t, ht⟩ := Y.exists_shift_for_translation_action hτ.1 v v₀ a₀ w₀
    exact ⟨_, ⟨τ, hτ, v, hWitness, w, hw, a - t, rfl⟩, by rw [ht, sub_add_cancel]⟩
theorem admissible_of_splitGadget {𝔥 : Lie g} {B L} (t : IsSplitGadget (r := r) 𝔥 B L) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : IsPowerProductForm g r ℝ) {s : CoordinateFamily r}
    (hs : s.IsSymm) : IsAdmissibleExtension (MixedShimura2.mk true 𝔥 B L) (point2 τ v s) ↔ τ ∈ domain2 𝔥 ∧ v ∈ baseChangeSubmodule ℝ B ∧ s ∈ baseChangeSubmodule ℂ L := by
  rw [((Y.hStepAux26 g r _ (Y.H.mem_hom_iff_intertwines hτ v hs)).2.1 𝔥 B L t).1, Y.H.tau_point_to_model hτ v hs, Y.H.lowerUnit_pointToModel hτ v hs, Y.H.subspaceBlock_pointToModel hτ v hs,
    mem_domain_iff3 Y.l1]
  exact and_congr_left' ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, t.1, a.2⟩⟩
theorem admissible_extendLie_iff {𝔥 : Lie g} {B : Submodule ℚ (SymplecticIndex g → ℚ)} {L : Submodule ℚ (Fin n → ℚ)}
    (t : IsSplitGadget 𝔥 (B.map (firstColLinear ℚ (SymplecticIndex g) n)) (fiberDiagonalSubspace L)) (T) : IsAdmissibleExtension (fiberLie 𝔥 B L) T ↔ T ∈ mixedSpecialLocus 𝔥 B L := by
  constructor
  · intro a
    obtain ⟨τ, hτ, v, s, hs, rfl⟩ := Y.H.rep a.1
    obtain ⟨x, y, z⟩ := (Y.admissible_of_splitGadget t hτ v hs).1 a
    obtain ⟨v', hWitness, rfl⟩ := mem_real_firstColSpan_iff.1 y
    obtain ⟨w, hw, a', rfl⟩ := mem_complex_torusSubspace_iff.1 z
    exact ⟨τ, x, v', hWitness, w, hw, a', rfl⟩
  · rintro ⟨τ, hτ, v, hWitness, w, hw, a, rfl⟩
    exact (Y.admissible_of_splitGadget t hτ.1 _ (torusDiag_isSymm a w)).2 ⟨hτ, mem_real_firstColSpan_iff.2 ⟨v, hWitness, rfl⟩, mem_complex_torusSubspace_iff.2 ⟨w, hw, a, rfl⟩⟩
theorem exists_admissible_fiber_orbit_with_dim {𝔥 : Lie g} (h : IsSymplecticLieSubalgebra 𝔥) {B : Submodule ℚ (SymplecticIndex g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) (v₀)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀) {τ} (hτ : τ ∈ domain2 𝔥) : ∃ 𝔪 T, IsAdmissibleExtension 𝔪 T ∧ modular_uniform_below_budget g (hENondegenerate2 n) ≤ 𝔪 ∧
    lieLocus 𝔪 T = translatedFiberDomain 𝔥 B v₀ L w₀ ∧ 2 * hFinMod 𝔪 T = 2 * Siegel2.hFinMod 𝔥 τ + Module.finrank ℚ (B.map (firstColLinear ℚ (SymplecticIndex g) n)) +
      2 * Module.finrank ℚ (fiberDiagonalSubspace L) := by
  have t := is_split_of_invariant_submodule h hB L
  obtain ⟨hTop12, k2, hLower, hUpper⟩ := (Y.H.m1 g (n + 1)).2.2.2 true _ _ _ t
  have a := (Y.admissible_extendLie_iff t _).2 ⟨τ, hτ, 0, zero_mem _, 0, zero_mem _, 0, rfl⟩
  obtain ⟨𝔪, x, y, z, d⟩ := Y.trans (Y.translation_matrix_symplectic (firstColumnMatrix n v₀) (torusDiag_isSymm 0 w₀)) (𝔲 := hENondegenerate2 n) a fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((Y.H.m1 g (n + 1)).2.2.1 _ A).1 hA
    exact (hTop12 _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_left hS, rfl⟩
  refine ⟨𝔪, _, x, y, ?_, ?_⟩
  · rw [← z, ← Y.move 𝔥 B v₀ L 0 w₀]
    exact congrArg _ (Set.ext fun T => (mem_locus_iff_admissible a T).trans (Y.admissible_extendLie_iff t T))
  · have := (((Y.hStepAux26 g (n + 1) _ a.1).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ ((hTop12 _).2
      ⟨1, fun e => absurd e (by decide), 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2
      (((Y.hGridInvariance g (n + 1)).2.2 _ a.1).2.2.1 _ a).1).2.2
    rw [k2, hLower, hUpper, Y.H.tau_point_to_model hτ.1 _ (torusDiag_isSymm 0 0)] at this
    rw [d]
    exact this
theorem co_fiber_point_eq_co_model (M : ℕ) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (x : SymplecticIndex g → ℝ) (u : Fin n → ℂ) :
    co M (signMatrix (τ, remaining_condition τ x, fun j => hIdem4 (u j))) = co M (point2 τ (firstColumnMatrix n x) (fiberDiagonal (jacobiPhase τ x) u)) := by
  obtain ⟨k, hk⟩ := exists_int_shift_logDiag_exp u
  rw [embedPoint_eq_pointToModel, hk, smul_single_eq_torusDiag, add_right_comm, fiber_diagonal_add 0 _ u, zero_add, add_zero]
  have s1 := torusDiag_isSymm (jacobiPhase τ x) u
  have s2 := s1.add (torusDiag_isSymm 0 fun j => (k j : ℂ))
  funext o
  rw [(((Y.b1 g _).1 _ (Y.H.mem_hom_iff_intertwines hτ _ s1)).2.2.2 M o).1, (((Y.b1 g _).1 _ (Y.H.mem_hom_iff_intertwines hτ _ s2)).2.2.2 M o).1,
    Y.H.tau_point_to_model hτ _ s1, Y.H.tau_point_to_model hτ _ s2, Y.H.lowerUnit_pointToModel hτ _ s1, Y.H.lowerUnit_pointToModel hτ _ s2, Y.H.subspaceBlock_pointToModel hτ _ s1, Y.H.subspaceBlock_pointToModel hτ _ s2, ex_eq_of_integer_shift]
variable {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
theorem theta_proportional_iff_exists_lift (D : AsympMonotone g (n + 1) M (hENondegenerate2 n)) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (x : SymplecticIndex g → ℝ) (u : Fin n → ℂ) {T}
    (hT : T ∈ siegelBlockMatrices g (n + 1)) : NonzeroScalarProportional (D.θ (signMatrix (τ, remaining_condition τ x, fun j => hIdem4 (u j)))) (D.θ T) ↔
      ∃ γ ∈ degree_closure_realization g (n + 1) M, ∃ a, T = act2 γ.1 (point2 τ (firstColumnMatrix n x) (fiberDiagonal a u)) := by
  have s1 := torusDiag_isSymm (jacobiPhase τ x) u
  have m := Y.H.mem_hom_iff_intertwines hτ (firstColumnMatrix n x) s1
  have k : ∀ t : ℂ, point2 τ (firstColumnMatrix n x) (fiberDiagonal (jacobiPhase τ x) u) + idempotent_combination_mul g (t • single 0 0 1) = point2 τ (firstColumnMatrix n x) (fiberDiagonal (jacobiPhase τ x + t) u) :=
    fun t => by rw [← Y.H.point_to_model_add_corner hτ _ s1, smul_single_eq_torusDiag, fiber_diagonal_add, add_zero]
  rw [AsympMonotone.θ, AsympMonotone.θ, Y.co_fiber_point_eq_co_model M hτ, D.sep _ m T hT, (((Y.hGridInvariance g _).2.2 _ m).2.2.2.2.2 _ D.symm).2.2.2, rationalSpanOver_cornerLine]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, e⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨_, by rw [e, k]⟩
  · rintro ⟨a, e⟩
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨a - jacobiPhase τ x, rfl⟩, by rw [k, add_sub_cancel]⟩, e⟩
theorem upperSet_chartData_eq_closure (blockSumEmbedding : ThetaFamilyStructure g (n + 1) M 𝒯) (D : AsympMonotone g (n + 1) M (hENondegenerate2 n)) (𝔥 : Lie g) (B v₀ L w₀) :
    up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (chartData2 𝔥 B v₀ L w₀) = orbitSet (degree_closure_realization g (n + 1) M) (translatedFiberDomain 𝔥 B v₀ L w₀) := by
  ext T
  constructor
  · rintro ⟨hT, ⟨τ, z, y⟩, ⟨hτ, ⟨v, hWitness, e⟩, w, hw, e'⟩, p⟩
    obtain rfl : z = remaining_condition τ fun i => (v₀ i : ℝ) + v i := e
    obtain rfl : y = fun j => hIdem4 ((w₀ j : ℂ) + w j) := e'
    obtain ⟨γ, hγ, a, e⟩ := (Y.theta_proportional_iff_exists_lift D (τ := τ) hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).1 p
    exact ⟨γ, hγ, _, ⟨τ, hτ, v, hWitness, w, hw, a, rfl⟩, e⟩
  · rintro ⟨γ, hγ, _, ⟨τ, hτ, v, hWitness, w, hw, a, rfl⟩, rfl⟩
    have hT := Y.H.arithmetic_action_mem ((blockSumEmbedding.mem γ).1 hγ).1 (Y.H.mem_hom_iff_intertwines hτ.1 (firstColumnMatrix n fun i => (v₀ i : ℝ) + v i)
      (torusDiag_isSymm a fun j => (w₀ j : ℂ) + w j))
    exact ⟨hT, (τ, remaining_condition τ fun i => (v₀ i : ℝ) + v i, fun j => hIdem4 ((w₀ j : ℂ) + w j)), ⟨hτ, ⟨v, hWitness, rfl⟩, w, hw, rfl⟩,
      (Y.theta_proportional_iff_exists_lift D hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).2 ⟨γ, hγ, a, rfl⟩⟩
theorem univ_eq_chart_of_domain_eq {𝔰 : Lie g} (h : domain2 𝔰 = siegelProof g) : univ2 g n = chartData2 𝔰 ⊤ 0 ⊤ 0 := by
  refine le_antisymm ?_ chartData_subset_points
  rintro ⟨τ, z, y⟩ ⟨hτ, hy⟩
  have t : tau2 (signMatrix (n := 0) (τ, z, 0)) = τ := by ext i j; simp [tau2, signMatrix]
  have m : signMatrix (n := 0) (τ, z, 0) ∈ siegelBlockMatrices g (0 + 1) :=
    ⟨(Matrix.IsSymm.fromBlocks hτ.1 rfl (isSymm_diagonal _)).submatrix _, by
      have : tau2 (signMatrix (n := 0) (τ, z, 0)) ∈ siegelProof g := by rw [t]; exact hτ
      exact this⟩
  have e := ((Y.H.base_ad_cube_mul_vec g _).1 _ m).1
  rw [t] at e
  generalize lowerUnit (signMatrix (n := 0) (τ, z, 0)) = v at e
  refine ⟨h.ge hτ, ⟨fun i => v i 0, mem_spanOver_top _, funext fun i => ?_⟩, fun j => log (y j) / (2 * Real.pi * I), mem_spanOver_top _,
    funext fun j => ?_⟩
  · have := congrFun (congrFun e (Fin.castAdd _ i)) (Fin.natAdd g 0)
    simp only [point2, signMatrix, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₂] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
    exact this.symm
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_add, hIdem4]
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hy j)]
theorem saturation_arithmetic_action_image (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {γ : SubFamily (g + r)} (hγ : γ ∈ degree_closure_realization g r M) {X : Set (CoordinateFamily (g + r))} (hX : X ⊆ siegelBlockMatrices g r) :
    orbitSet (degree_closure_realization g r M) (act2 γ.1 '' X) = orbitSet (degree_closure_realization g r M) X := by
  have p := fun δ (h : δ ∈ degree_closure_realization g r M) => ((blockSumEmbedding.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, hδ, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, x, hx, (Y.H.action_mul_apply3 (p _ hγ) (p _ hδ) (hX hx)).symm⟩
  · rintro ⟨δ, hδ, x, hx, rfl⟩
    have k := mul_mem hδ (inv_mem hγ)
    refine ⟨_, k, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Y.H.action_mul_apply3 (p _ hγ) (p _ k) (hX hx), inv_mul_cancel_right]
theorem exists_admissible_image_of_fixesLow {γ : SubFamily (g + r)} (p : FixesLowVectors γ) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : IsAdmissibleExtension 𝔩 T) (u : modular_uniform_below_budget g 𝔲 ≤ 𝔩) :
    ∃ liePrime T', IsAdmissibleExtension liePrime T' ∧ modular_uniform_below_budget g 𝔲 ≤ liePrime ∧ act2 γ.1 '' lieLocus 𝔩 T = lieLocus liePrime T' := by
  obtain ⟨liePrime, x, y, z, -⟩ := Y.trans ((Y.H.rho_inv_mul_rho g r).2.2.1 γ p).1 a u
  rw [show act2 γ.1 = rationalSymplecticAction (intToRat γ.1) from funext (arithmetic_action_of_mem _)]
  exact ⟨liePrime, _, x, y, z⟩
theorem exists_orbit_subset_with_same_saturation (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {𝔲 : Sub r} {𝔩 𝔪 : Lie (g + r)} {T T₀} (a : IsAdmissibleExtension 𝔩 T) (u : modular_uniform_below_budget g 𝔲 ≤ 𝔩) (a₀ : IsAdmissibleExtension 𝔪 T₀)
    (u₀ : modular_uniform_below_budget g 𝔲 ≤ 𝔪) (h : orbitSet (degree_closure_realization g r M) (lieLocus 𝔩 T) ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔪 T₀)) :
    ∃ liePrime T', IsAdmissibleExtension liePrime T' ∧ modular_uniform_below_budget g 𝔲 ≤ liePrime ∧ lieLocus liePrime T' ⊆ lieLocus 𝔪 T₀ ∧ orbitSet (degree_closure_realization g r M) (lieLocus 𝔩 T) = orbitSet (degree_closure_realization g r M) (lieLocus liePrime T') := by
  have one : ∀ T : CoordinateFamily (g + r), act2 (1 : SubFamily (g + r)).1 T = T := fun T => by
    rw [arithmetic_action_of_mem, show intToRat (1 : SubFamily (g + r)).1 = 1 from CongruenceAndGaloisLifting.rat_matrix_one]; exact ((Y.H.routing_lower_bound _).2.2.1 T).1
  have hLieCondition : ∀ {𝔨 : Lie (g + r)} {T}, IsAdmissibleExtension 𝔨 T → TorsionMatrixCompatibility 𝔨 T := fun a => (((Y.hGridInvariance g r).2.2 _ a.1).2.2.1 _ a).1
  have : Countable (MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (SymplecticIndex (g + r) → SymplecticIndex (g + r) → ℤ))
  obtain ⟨D, Φ, Ξ, c⟩ := Y.hFinalStep8 g r 𝔩 T (hLieCondition a)
  obtain ⟨hOneLeIOne, hThreeLeTwoPowIOne, hOneLeCo, -, hFirstCubicBoundLeNo⟩ := c.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, k⟩ := Y.hStabilizer3 g r _ D Φ ((fun γ : SubFamily (g + r) => act2 γ.1 '' lieLocus 𝔪 T₀) '' (degree_closure_realization g r M : Set _)) hOneLeIOne
    (hThreeLeTwoPowIOne.isConnected ⟨0, hOneLeCo⟩) c.hAnalytic2 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔨, T', x, -, z⟩ := Y.exists_admissible_image_of_fixesLow ((blockSumEmbedding.mem γ).1 hγ).1 a₀ u₀
      exact ⟨𝔨, T', hLieCondition x, z⟩) (fun T hT => (hFirstCubicBoundLeNo.le hT).1)
    ⟨0, hOneLeCo, Filter.mem_of_superset (hOneLeIOne.mem_nhds hOneLeCo) fun w hw => by
      obtain ⟨γ, hγ, x, hx, e⟩ := h ⟨1, one_mem _, Φ w, hFirstCubicBoundLeNo.le ⟨w, hw, rfl⟩, (one _).symm⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, x, hx, e.symm⟩⟩
  have p := ((blockSumEmbedding.mem γ).1 hγ).1
  obtain ⟨liePrime, T', x, y, z⟩ := Y.exists_admissible_image_of_fixesLow (FixesLowVectors.inv2 p) a u
  refine ⟨liePrime, T', x, y, ?_, by rw [← z, Y.saturation_arithmetic_action_image blockSumEmbedding (inv_mem hγ) fun T hT => hT.1]⟩
  rw [← z]
  rintro _ ⟨T₁, h₁, rfl⟩
  obtain ⟨T₂, h₂, rfl⟩ := k (hFirstCubicBoundLeNo.ge h₁)
  rw [← Y.H.action_mul_apply3 p (FixesLowVectors.inv2 p) h₂.1, inv_mul_cancel, one]
  exact h₂
theorem exists_fiber_domain_eq_orbit {𝔩 : Lie (g + (n + 1))} {T} (a : IsAdmissibleExtension 𝔩 T) (u : modular_uniform_below_budget g (hENondegenerate2 n) ≤ 𝔩) {𝔰 : Lie g} {B₀ x₀ L₀ y₀}
    (h : lieLocus 𝔩 T ⊆ translatedFiberDomain 𝔰 B₀ x₀ L₀ y₀) : ∃ (𝔥 : Lie g) (B : Submodule ℚ (SymplecticIndex g → ℚ)) (v₀ : SymplecticIndex g → ℚ)
      (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (domain2 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
        lieLocus 𝔩 T = translatedFiberDomain 𝔥 B v₀ L w₀ := by
  obtain ⟨v₀, s₀, hPointSpec, hw⟩ := (Y.hStepAux26 g _ T a.1).1
  obtain ⟨𝔨, x, y, z, -⟩ := Y.trans (Y.translation_matrix_symplectic v₀ hPointSpec) a u
  have back : rationalSymplecticAction (jacobiBlockMatrix 1 (-v₀) (-s₀)) '' lieLocus 𝔨 (rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) T) = lieLocus 𝔩 T := by
    have e : jacobiBlockMatrix (1 : MatrixFamily g ℚ) (-v₀) (-s₀) * jacobiBlockMatrix 1 v₀ s₀ = 1 := by
      rw [(((Y.H.rho_inv_mul_rho g _).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((Y.H.rho_inv_mul_rho g _).1 ℚ).2.1]
      congr 1 <;> simp [scaledBoxBudget]
    rw [← z, Set.image_image]
    refine (Set.image_congr fun T' hT' => ?_).trans (Set.image_id _)
    rw [← ((Y.H.hPullData g _ T' hT'.1).2.2.2 _ (Y.translation_matrix_symplectic v₀ hPointSpec)).2.2 _ (Y.translation_matrix_symplectic (-v₀) hPointSpec.neg), e]
    exact ((Y.H.routing_lower_bound _).2.2.1 T').1
  have hNeg := hPointSpec.neg
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) T = T' at hw x back
  generalize -v₀ = b at back
  generalize -s₀ = c at back hNeg
  have w := ((Y.hGridInvariance g _).2.2 _ x.1).2.1 𝔨 x.2.2 hw
  obtain ⟨t, -, e, -⟩ := (Y.hStepAux26 g _ T' x.1).2.2.1 𝔨 x.2.1 (LieSubalgebra.le_normalizer _ w)
  replace e := e w
  have hE : (single 0 0 1 : ReducedFourVertexData (n + 1) ℚ) ∈ two_pow_mono 𝔨 := Submodule.subset_span
    (y (((Y.H.m1 g _).2.2.1 _ _).2 ⟨_, Submodule.subset_span rfl, rfl⟩))
  generalize baseBlockLieSubalgebra 𝔨 = 𝔥 at t e
  generalize weight_polynomial_matrix_bound 𝔨 = B at t e
  generalize two_pow_mono 𝔨 = L at t e hE
  subst e
  obtain ⟨τ, hτ, v₁, s₁, hs₁, rfl⟩ := Y.H.rep x.1
  have d := ((Y.admissible_of_splitGadget t hτ v₁ hs₁).1 x).1
  have key : ∀ v ∈ B, ∀ s ∈ L, (∀ i (j : Fin n), (v + b) i j.succ = 0) ∧
      (v = 0 → ∀ i j, i ≠ j → (s + c) i j = 0) := fun v hWitness s hs => by
    have s1 : (s.map (Rat.cast : ℚ → ℂ)).IsSymm := (t.2.1 s hs).map _
    obtain ⟨hMatrixSpec, hTauInput⟩ := Y.translation_action_point_and_is_symm hτ (realMatrix v) s1 b hNeg
    obtain ⟨τ', hτ', v', -, w', -, a', hRepEq⟩ := h (back.le ⟨_, (mem_locus_iff_admissible x _).2 ((Y.admissible_of_splitGadget t hτ (realMatrix v) s1).2
      ⟨d, Submodule.subset_span ⟨v, hWitness, rfl⟩, Submodule.subset_span ⟨s, hs, rfl⟩⟩), hMatrixSpec⟩)
    have hFirstComponentEq := (Y.H.lowerUnit_pointToModel hτ _ hTauInput).symm.trans ((congrArg lowerUnit hRepEq).trans (Y.H.lowerUnit_pointToModel hτ'.1 _ (torusDiag_isSymm _ _)))
    have hSecondComponentEq := (Y.H.subspaceBlock_pointToModel hτ _ hTauInput).symm.trans ((congrArg hSignSq hRepEq).trans (Y.H.subspaceBlock_pointToModel hτ'.1 _ (torusDiag_isSymm _ _)))
    refine ⟨fun i j => ?_, fun e i j ne => ?_⟩
    · have : ((v i j.succ : ℚ) : ℝ) + (b i j.succ : ℚ) = 0 := congrFun (congrFun hFirstComponentEq i) j.succ
      rw [Matrix.add_apply]
      exact_mod_cast this
    · rw [e, show realMatrix (0 : IsPowerProductForm g (n + 1) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero,
        show scaledBoxBudget (realMatrix b) 0 = 0 by simp [scaledBoxBudget], smul_zero, add_zero] at hSecondComponentEq
      have : ((s i j : ℚ) : ℂ) + (((c i j : ℚ) : ℝ) : ℂ) = 0 := (congrFun (congrFun hSecondComponentEq i) j).trans (torusDiag_apply_ne _ _ ne)
      rw [Matrix.add_apply]
      exact_mod_cast this
  obtain ⟨hTop12, k2⟩ := key 0 (zero_mem _) 0 (zero_mem _)
  replace k2 := k2 rfl
  rw [zero_add] at hTop12 k2
  have eB : (B.comap (firstColLinear ℚ (SymplecticIndex g) n)).map (firstColLinear ℚ (SymplecticIndex g) n) = B := Submodule.map_comap_eq_self fun v hWitness =>
    ⟨_, (eq_firstCol_of_succ_cols_zero fun i j => by simpa [hTop12] using (key v hWitness 0 (zero_mem _)).1 i j).symm⟩
  have eL : fiberDiagonalSubspace (L.comap (fiberDiagonalLinearMap ℚ n)) = L := by
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hE)) (Submodule.map_comap_le _ _))
      fun s hs => ?_
    have e := eq_torusDiag_of_offDiag_zero (s := s) fun i j ne => by simpa [k2 i j ne] using (key 0 (zero_mem _) s hs).2 rfl i j ne
    refine mem_torusSubspace_iff.2 ⟨_, ?_, _, e⟩
    have hs' : (fiberDiagonal (s 0 0) fun j => s j.succ j.succ / 2) ∈ L := by rw [← e]; exact hs
    have := L.add_mem hs' (L.smul_mem (-s 0 0) hE)
    rw [smul_single_eq_torusDiag, fiber_diagonal_add, add_neg_cancel, add_zero] at this
    exact this
  refine ⟨𝔥, B.comap (firstColLinear ℚ (SymplecticIndex g) n), fun i => b i 0, L.comap (fiberDiagonalLinearMap ℚ n), fun j => c j.succ j.succ / 2, ⟨τ, d⟩,
    fun a ha v hWitness => ?_, ?_⟩
  · have := t.2.2.1 a ha (firstColumnMatrix n v) hWitness
    rw [mul_colEmbed] at this
    exact this
  · rw [← back, ← Y.move _ _ _ _ (c 0 0), ← eq_firstCol_of_succ_cols_zero hTop12, ← eq_torusDiag_of_offDiag_zero k2]
    refine congrArg _ (Set.ext fun T => (mem_locus_iff_admissible x T).trans ?_)
    rw [← Y.admissible_extendLie_iff (by rw [eB, eL]; exact t), fiberLie, eB, eL]
end PointCountHypotheses
end U

open U in
theorem mixed_chart_statement_of_inputs (hAtZero3 : AuxiliaryResults15) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hGridInvariance : MumfordTateAlgebraStatement) (hNonEmptyStep : ConjugationTransportStatement) (hStepAux26 : UnipotentDecompositionStatement) (hFinalStep8 : WeaklySpecialChartStatement)
    (hStabilizer3 : AnalyticCoveringStatement) (b1 : hBOne) (hb : isBoundedMeasurable2) : SpecialSetClassification := by
  intro g n M c 𝒯 G D
  have Y : PointCountHypotheses := ⟨⟨hAtZero3.hLTwo, hAtZero3.hSecondAux2, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩, hAtZero3.hCoefficientNorm, hAtZero3.hLocalUniformization, hAtZero3.hStabilizer, hAtZero3.hRouting2, hGridInvariance, hNonEmptyStep, hStepAux26, hFinalStep8, hStabilizer3, b1⟩
  have blockSumEmbedding := hb g (n + 1) M c 𝒯 G
  obtain ⟨τ₀, h₀⟩ := (Y.l1 g).2.2.2
  obtain ⟨-, -, 𝔰, s1, s2, hSubspaceSpec⟩ := (Y.blockLieProducts2 g τ₀).2.2.2 h₀
  obtain ⟨𝔪, T₀, a₀, u₀, e₀, d₀⟩ := Y.exists_admissible_fiber_orbit_with_dim (n := n) s1.2.1 (B := ⊤) (fun _ _ _ _ => trivial) 0 ⊤ 0 (s2.ge h₀)
  have top : up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (univ2 g n) = orbitSet (degree_closure_realization g (n + 1) M) (lieLocus 𝔪 T₀) := by
    rw [Y.univ_eq_chart_of_domain_eq s2, Y.upperSet_chartData_eq_closure blockSumEmbedding, e₀]
  refine ⟨fun S' => ⟨?_, ?_⟩, 𝔪, T₀, a₀, u₀, top, ?_⟩
  · rintro ⟨h, 𝔩, T, a, u, rfl⟩
    obtain ⟨liePrime, T', x, y, z, e⟩ := Y.exists_orbit_subset_with_same_saturation blockSumEmbedding a u a₀ u₀ (h.trans top.le)
    obtain ⟨𝔥, B, v₀, L, w₀, p, q, e'⟩ := Y.exists_fiber_domain_eq_orbit x y (z.trans e₀.le)
    exact ⟨𝔥, B, v₀, L, w₀, p, q, by rw [e, e', Y.upperSet_chartData_eq_closure blockSumEmbedding]⟩
  · rintro ⟨𝔥, B, v₀, L, w₀, ⟨τ, hτ⟩, q, rfl⟩
    refine ⟨fun T ⟨a, p, b, e⟩ => ⟨a, p, chartData_subset_points b, e⟩, ?_⟩
    obtain ⟨eligibleC, t1, t2⟩ := (Y.localUniformization2 g).2.1
    have e1 : project2 (𝔥 ⊓ eligibleC) = project2 𝔥 ⊓ project2 eligibleC := by rw [← sInf_pair, (Y.localUniformization2 g).1, iInf_pair]
    have e2 : domain2 (𝔥 ⊓ eligibleC) = domain2 𝔥 := Set.ext fun τ => by
      rw [mem_domain_iff3 Y.l1, mem_domain_iff3 Y.l1, e1]
      exact and_congr_right fun h => and_iff_left ((t2 _).2 ((Y.l1 g).1 τ h).2.1)
    obtain ⟨subspace, T', a, u, e, -⟩ := Y.exists_admissible_fiber_orbit_with_dim (𝔥 := 𝔥 ⊓ eligibleC) (fun A hA => (t1 A).1 hA.2) (fun a ha => q a ha.1) v₀ L w₀ (e2.ge hτ)
    exact ⟨subspace, T', a, u, by rw [Y.upperSet_chartData_eq_closure blockSumEmbedding, e, translatedFiberDomain, translatedFiberDomain, e2]⟩
  · rw [hSubspaceSpec, finrank_firstColSpan_top, finrank_torusSubspace_top] at d₀
    omega

end MixedShimura2.ProjectiveTransfer
