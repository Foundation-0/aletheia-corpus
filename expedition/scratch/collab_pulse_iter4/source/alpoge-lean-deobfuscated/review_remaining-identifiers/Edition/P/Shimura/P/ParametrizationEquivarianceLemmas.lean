/- Reading edition
Collects compatibility facts between the rational Lie embedding, complexification and
period parametrization. Level-fixing integral symplectic elements carry parametrized
points to parametrized points, and nilpotent directions act by translation with commutator
scalar 2i.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.Shimura.M.MixedShimuraInputPackages
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly.Eq
open Matrix Complex PureShimura2
open Siegel2 (MatrixFamily CoordinateFamily SubFamily intToRat IsInfinitesimallySymplectic)
open MixedShimura2 (siegelBlockMatrices toSubmodule2 degreeBlock toC modular_uniform_below_budget IsPowerProductForm ReducedFourVertexData e3 matrixBlock)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r : ℕ} {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {T : CoordinateFamily (g + r)} {μ μ' : Vec2 n ℂ}

theorem extended_representation_rat_cast (K : Type) [Field K] [CharZero K] (x : Vec2 n ℚ) : growthRate ρ K (fun i => (x i : K)) = (ρ x).map Rat.cast := by
  rw [show ρ x = ∑ i, x i • ρ (Pi.single i 1) from (congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul])]
  ext i j
  simp [growthRate, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem to_complex_mul (A B : MatrixFamily (g + r) ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complex_intertwining {p} {γ : SquareMatrix n ℤ} (h : IsSymplecticIntertwiner ρ ℚ p (γ.map Int.cast)) (μ : Vec2 n ℂ) :
    growthRate ρ ℂ (γ.map Int.cast *ᵥ μ) * toC p = toC p * growthRate ρ ℂ μ := by
  have q : ∀ x, growthRate ρ ℚ x = ρ x := fun x => extended_representation_rat_cast ℚ x
  have k : ∀ x : Vec2 n ℚ, growthRate ρ ℂ (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) * toC p = toC p * growthRate ρ ℂ fun i => (x i : ℂ) := fun x => by
    rw [show (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) = fun i => (((γ.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℚ) : ℂ) from
      funext fun i => by simp [mulVec, dotProduct], extended_representation_rat_cast, extended_representation_rat_cast]
    have := congrArg toC (h.2.2 x)
    rwa [q, q, to_complex_mul, to_complex_mul] at this
  rw [pi_eq_sum_univ' μ]
  simp only [mulVec_sum, map_sum, Matrix.sum_mul, Matrix.mul_sum, mulVec_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show (Pi.single i 1 : Vec2 n ℂ) = fun j => (((Pi.single i 1 : Vec2 n ℚ) j : ℚ) : ℂ) from funext fun j => by
    simp only [Pi.single_apply]; split_ifs <;> simp]
  exact k _
theorem complex_lie_eq_map_span {U : Set (Vec2 n ℚ)} {𝔥 : Siegel2.Lie (g + r)} (h : (𝔥 : Set (MatrixFamily (g + r) ℚ)) = ρ '' U) :
    degreeBlock 𝔥 = (MixedShimura2.spanOver2 ℂ U).map (growthRate ρ ℂ) := by
  rw [MixedShimura2.spanOver2, Submodule.map_span, MixedShimura2.degreeBlock, h, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => (extended_representation_rat_cast ℂ x).symm)
theorem two_mul_i_ne_zero : (2 * I : ℂ) ≠ 0 := by simp
variable (a : OptimalSubvarietyInputs)
include a
theorem param_point_action {β : SubFamily (g + r)} (i : MixedShimura2.FixesLowVectors β) {γ : SquareMatrix n ℤ} (h : IsSymplecticIntertwiner ρ ℚ (intToRat β.1) (γ.map Int.cast)) (u : IsSiegelLift ρ T μ) :
    IsSiegelLift ρ (Siegel2.act2 β.1 T) (γ.map Int.cast *ᵥ μ) := by
  have d : IsUnit (toC (intToRat β.1)).det := isUnit_det_of_right_inverse (B := toC (intToRat β⁻¹.1)) (by
    rw [← to_complex_mul, ← MixedShimura2.rat_matrix_mul, mul_inv_cancel]; simp [toC, intToRat])
  refine ⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l i u.1, ?_⟩
  rw [(a.G.f.hLTwo (g + r)).1, ((a.l.hMFourth g r T u.1).2.2.2 _ ((a.l.hOptimalInput g r).2.2.1 β i).1).2.1, u.2, Matrix.mul_smul, Matrix.smul_mul,
    ← complex_intertwining h, mul_nonsing_inv_cancel_right _ _ d]
theorem comm_period_and_translate (hyPolar : ∀ S ∈ 𝔲, S.IsSymm) (hT : T ∈ siegelBlockMatrices g r) (sp : IsInfinitesimallySymplectic (MixedShimura2.local_rules (Siegel2.hcLe2 (MixedShimura2.tau2 T)))) {Y} (y : Y ∈ degreeBlock (modular_uniform_below_budget g 𝔲)) :
    Y * MixedShimura2.inducedMap T - MixedShimura2.inducedMap T * Y = (2 * I) • Y ∧ ∃ T' ∈ siegelBlockMatrices g r, MixedShimura2.inducedMap T' = MixedShimura2.inducedMap T + Y := by
  obtain ⟨a1, -, a3, -⟩ := a.l.hML2 g r
  have z : ∀ t (S S' : ReducedFourVertexData r ℂ), toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S + t • toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S' = toSubmodule2 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, b1, rfl⟩ : ∃ S : ReducedFourVertexData r ℂ, S.IsSymm ∧ Y = toSubmodule2 0 0 0 S := by
    induction y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hyPolar S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j <;>
        simp [toC, toSubmodule2, matrixBlock]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, finitenessBranch, slotLabels, -⟩ := (a.l.hSymmetricInput g r).2.1 (MixedShimura2.tau2 T) hT.2 (MixedShimura2.lowerUnit T) _ (((a.l.hSymmetricInput g r).1 T hT).2.1.add (b1.smul (-I / 2)))
  have k := fun c a v S' => (a1 ℂ c 0 1 a 0 v 0 S' S).1
  simp only [one_smul, mul_zero, smul_zero, add_zero] at k
  refine ⟨?_, _, c1, ?_⟩
  · have := z (2 * I) 0 S
    rw [z0, zero_add, zero_add] at this
    rw [(a.l.hMFourth g r T hT).2.2.1, (a1 ℂ 0 I 0 0 _ 0 _ S _).2.2.2.2 (by simp [IsInfinitesimallySymplectic]) sp, this]
    simp only [MixedShimura2.scaledBoxBudget, Matrix.zero_mul, Matrix.mul_zero, mul_zero, sub_self, smul_zero, zero_smul, add_zero, sub_zero, zero_add, transpose_zero]
  · rw [(a.l.hMFourth g r _ c1).2.2.1, c2, finitenessBranch, slotLabels, (a.l.hMFourth g r T hT).2.2.1, k, smul_add, smul_smul,
      show 2 * I * (-I / 2) = 1 by linear_combination (-1 : ℂ) * I_sq, one_smul, add_sub_right_comm]

theorem frameEquations (fiberPoint : ScalarExtendedLieEmbedding) (pt : DomainPointsHaveHermitianLifts) : BoundedDefiningMatrices := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ M _ _ Γ _ im => by
  obtain ⟨inj, hImage, monoElt, -⟩ := fiberPoint n g r 𝔲 D ρ P ℂ
  have hLieImage : ∀ 𝔥 : Siegel2.Lie (g + r), (∀ A ∈ 𝔥, MixedShimura2.IsParabolicInfinitesimal A) → ∀ U : RationalSubspace n, (∀ x, x ∈ U ↔ ρ x ∈ 𝔥) → (𝔥 : Set (MatrixFamily (g + r) ℚ)) = ρ '' U :=
    fun 𝔥 p U e => Set.ext fun A => ⟨fun m => let ⟨x, u⟩ := (P.mem_range_ev_iff_is_symm A).1 (p A m); ⟨x, (e x).2 (u ▸ m), u⟩, fun ⟨x, u, v⟩ => v ▸ (e x).1 u⟩
  have u0 := hLieImage _ (((a.l.hMatrixInput g r).2.2 _ h₀.1).2.2.2.2.2 𝔲 P.u.1).2.1.2.1 _ P.u.2
  have hWeightBound := fun T μ (h : IsSiegelLift ρ T μ) Y => comm_period_and_translate (Y := Y) a P.u.1 h.1 (by
    obtain ⟨c, b, v, S, u, -, e⟩ := (hImage _).1 ⟨_, (map_smul _ _ _).trans h.2.symm⟩
    rw [(a.l.hMFourth g r T h.1).2.2.1] at e
    rwa [((((a.l.hML2 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1).1 e).2.1])
  have st : ∀ T μ, IsSiegelLift ρ T μ → ∀ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ)), ∀ γ : SquareMatrix n ℂ, (γ * (1 + ad D.L ℂ s)) *ᵥ μ = γ *ᵥ (μ + s) :=
    fun T μ h s m γ => by
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, show ad D.L ℂ s *ᵥ μ = s from inj (smul_right_injective _ two_mul_i_ne_zero (by
        show (2 * I) • _ = (2 * I) • _
        rw [monoElt, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.2]
        exact (hWeightBound T μ h _ ((complex_lie_eq_map_span u0).ge ⟨s, m, rfl⟩)).1))]
  have e1 : ∀ T μ μ', IsSiegelLift ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T), IsSiegelLift ρ T' μ') := fun T μ μ' h => by
    constructor
    · rintro ⟨γ, m, s, m', rfl⟩
      obtain ⟨β, b1, b2⟩ := im.1 γ m
      have y := Submodule.smul_mem _ (2 * I) ((complex_lie_eq_map_span u0).ge ⟨s, m', rfl⟩)
      obtain ⟨T₁, t1, t2⟩ := (hWeightBound T μ h _ y).2
      rw [st T μ h s m']
      exact ⟨_, ⟨β, b1, T₁, ⟨t1, by rwa [t2, add_sub_cancel_left]⟩, rfl⟩,
        param_point_action a (MixedShimura2.fixes_low_of_mem_level_group a.l b1) b2 ⟨t1, by rw [t2, h.2, map_add, smul_add]⟩⟩
    · rintro ⟨_, ⟨β, m, T₁, w, rfl⟩, h'⟩
      obtain ⟨γ, b1, b2⟩ := im.2 β m
      obtain ⟨s, m', e⟩ := (complex_lie_eq_map_span u0).le (Submodule.smul_mem _ (2 * I)⁻¹ w.2)
      refine ⟨γ, b1, s, m', ?_⟩
      rw [st T μ h s m']
      exact inj (smul_right_injective _ two_mul_i_ne_zero (h'.2.symm.trans (param_point_action a (MixedShimura2.fixes_low_of_mem_level_group a.l m) b2
        ⟨w.1, by rw [map_add, smul_add, ← h.2, e, smul_inv_smul₀ two_mul_i_ne_zero, add_sub_cancel]⟩).2))
  have hSubalgSpec : ∀ (𝔥 : Siegel2.Lie (g + r)) (U : RationalSubspace n), (𝔥 : Set (MatrixFamily (g + r) ℚ)) = ρ '' U → (∀ μ ∈ domain2 D μ₀ U, ∃ T, IsSiegelLift ρ T μ ∧ MixedShimura2.IsAdmissibleExtension 𝔥 T) ∧
      ∀ T, MixedShimura2.IsAdmissibleExtension 𝔥 T → ∃ μ ∈ domain2 D μ₀ U, IsSiegelLift ρ T μ := fun 𝔥 U e => ⟨fun μ m =>
    (((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).1 m.1).imp fun T h => ⟨h, h.1, fun A u => (P.mem_range_ev_iff_is_symm A).2 ((e.le u).imp fun _ v => v.2),
      h.2 ▸ Submodule.smul_mem _ _ ((complex_lie_eq_map_span e).ge ⟨μ, m.2, rfl⟩)⟩, fun T h => by
    obtain ⟨μ, m, v⟩ := (complex_lie_eq_map_span e).le (Submodule.smul_mem _ (2 * I)⁻¹ h.2.2)
    have : IsSiegelLift ρ T μ := ⟨h.1, by rw [v, smul_inv_smul₀ two_mul_i_ne_zero]⟩
    exact ⟨μ, ⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, this⟩, m⟩, this⟩⟩
  have e2 : ∀ (𝔥 : Siegel2.Lie (g + r)) (U : RationalSubspace n), (𝔥 : Set (MatrixFamily (g + r) ℚ)) = ρ '' U → ∀ T, MixedShimura2.IsAdmissibleExtension 𝔥 T → modular_uniform_below_budget g 𝔲 ≤ 𝔥 →
      MixedShimura2.hull2 (Eqv D Γ) (domain2 D μ₀ U) = {μ | ∃ T' ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔥 T), IsSiegelLift ρ T' μ} := fun 𝔥 U e T h u =>
    Set.ext fun μ' => ⟨fun ⟨μ, m, v⟩ => let ⟨T₁, t1, t2⟩ := (hSubalgSpec 𝔥 U e).1 μ m
      ((e1 T₁ μ μ' t1).1 v).imp fun _ w => ⟨MixedShimura2.orbit_hull_mono _ ((MixedShimura2.locus_mono u _).trans (h.lie_domain_eq_of_admissible t2).le) w.1, w.2⟩,
      fun ⟨T', ⟨β, m, T₁, w, v⟩, h'⟩ => let ⟨μ, t1, t2⟩ := (hSubalgSpec 𝔥 U e).2 T₁ (h.mem_lie_domain_iff_admissible.1 w)
        ⟨μ, t1, (e1 T₁ μ μ' t2).2 ⟨T', ⟨β, m, T₁, MixedShimura2.mem_own_lie_domain _ w.1, v⟩, h'⟩⟩⟩
  refine ⟨e1, fun S' => ⟨?_, ?_⟩⟩
  · rintro ⟨U, s, u, ⟨μ, m⟩, rfl⟩
    obtain ⟨𝔥, e⟩ : ∃ 𝔥 : Siegel2.Lie (g + r), (𝔥 : Set (MatrixFamily (g + r) ℚ)) = ρ '' U := ⟨⟨U.map ρ, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, s x hx y hy, P.monoElt x y⟩⟩, rfl⟩
    obtain ⟨T, -, h⟩ := (hSubalgSpec 𝔥 U e).1 μ m
    have le : modular_uniform_below_budget g 𝔲 ≤ 𝔥 := fun A v => e.ge (Set.image_mono u (u0.le v))
    exact ⟨𝔥, T, h, le, e2 𝔥 U e T h le⟩
  · rintro ⟨𝔥, T, h, u, rfl⟩
    have e := hLieImage 𝔥 h.2.1 (𝔥.toSubmodule.comap ρ) fun _ => Iff.rfl
    exact ⟨_, fun x m y m' => show ρ _ ∈ 𝔥 from P.monoElt x y ▸ 𝔥.lie_mem m m', fun x m => u ((P.u.2 x).1 m),
      ((hSubalgSpec 𝔥 _ e).2 T h).imp fun _ v => v.1, (e2 𝔥 _ e T h u).symm⟩

end MixedShimura3.FinalAssembly.Eq
