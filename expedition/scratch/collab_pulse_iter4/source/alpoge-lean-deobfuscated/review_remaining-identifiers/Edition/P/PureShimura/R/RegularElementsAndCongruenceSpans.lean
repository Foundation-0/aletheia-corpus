/- Reading edition
Finds regular semisimple-type elements via Killing algebras, builds automorphisms scaling
integer eigenspaces by uᵏ, and shows adjoint matrices lie in the span of congruence
elements minus identity.
-/

import P.PureShimura.C.CongruenceTorsionApproximation
import P.PureShimura.R.RationalStructureOfDomainProjection
import P.PureShimura.S.SemisimpleChevalleyGenerators
import P.PureShimura.N.NilpotentIdealGradingElement

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E.TorsionApproximation
open Matrix Filter Topology IsUltrametricDist PureShimura2.L
open Transfer4 (queryKey Lower2 Eqv)
open scoped Nat
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ}

open LieAlgebra LieSubalgebra in
theorem exists_regular_element {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, hMinimal⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : IsCartanSubalgebra (engel K x) := ⟨isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, hzMem, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (hMinimal _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩, normalizer_engel _ _⟩
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

section
variable {K : Type} [Field K] [CharZero K]
theorem reg2 {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) (h : Vec2 n K) : ∃ a : Vec2 n K, (∀ b, ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧
    ∀ b, ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧ ∀ b', ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0 := by
  letI := LT.hModLoc L K; letI := LT.la L K; haveI := LT.isKilling_of_period L K hIndexJ
  obtain ⟨a, s, k⟩ := exists_regular_element (K := K) h
  have e : ∀ x, LieAlgebra.ad K (Vec2 n K) x = toLin' (ad L K x) := fun x => LinearMap.ext fun y => rfl
  refine ⟨a, s, fun b hb => ⟨(k b hb).1.imp fun j hj => ?_, (k b hb).2⟩⟩
  rwa [e, ← toLin'_pow, toLin'_apply] at hj

variable {A : SquareMatrix n K}
abbrev LaurentPoly (A : SquareMatrix n K) (k : ℤ) : Submodule K (Vec2 n K) := Module.End.eigenspace (mulVecLin A) k
theorem exists_scalar_on_weight_spaces (A : SquareMatrix n K) (ψ : ℤ → K) : ∃ s : SquareMatrix n K, ∀ k, ∀ w ∈ LaurentPoly A k, s *ᵥ w = ψ k • w := by
  classical
  have f := (Module.End.finite_hasEigenvalue (mulVecLin A)).preimage (Int.cast_injective (α := K)).injOn
  refine ⟨LinearMap.toMatrix' (Polynomial.aeval (R := K) (mulVecLin A : Module.End K (Vec2 n K))
    (Lagrange.interpolate f.toFinset (Int.cast : ℤ → K) ψ)), fun k w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  · have v : Module.End.HasEigenvector (mulVecLin A) (k : K) w := ⟨m, z⟩
    rw [LinearMap.toMatrix'_mulVec, Module.End.aeval_apply_of_hasEigenvector v, Lagrange.eval_interpolate_at_node ψ
      Int.cast_injective.injOn (f.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v))]
omit [CharZero K] in
theorem matrix_ext_of_eigenspaces_top (h : ⨆ k, LaurentPoly A k = ⊤) {B C : SquareMatrix n K} (e : ∀ k, ∀ w ∈ LaurentPoly A k, B *ᵥ w = C *ᵥ w) : B = C :=
  mulVec_injective (funext fun w => (h.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial)
omit [CharZero K] in
theorem mem_eigenspace_iff3 {k : ℤ} {w : Vec2 n K} : w ∈ LaurentPoly A k ↔ A *ᵥ w = (k : K) • w := Module.End.mem_eigenspace_iff

theorem exists_aut_scaling_eigenspaces {h : Vec2 n K} (t : ⨆ k, LaurentPoly (ad L K h) k = ⊤) {u : K} (u0 : u ≠ 0) : ∃ s : SquareMatrix n K, harm L s ∧
    ∀ k, ∀ w ∈ LaurentPoly (ad L K h) k, s *ᵥ w = u ^ k • w := by
  obtain ⟨s, hs⟩ := exists_scalar_on_weight_spaces (ad L K h) (u ^ ·)
  refine ⟨s, fun x => matrix_ext_of_eigenspaces_top t fun j z hzMem2 => ?_, hs⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm x, ad_mul_vec_antisymm (s *ᵥ x), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  congr 2
  refine matrix_ext_of_eigenspaces_top t fun i x hxMem => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ _ hzMem2, hs _ _ hxMem, hs (j + i), ad_smul, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
  rw [mem_eigenspace_iff3, base_scale_input, mem_eigenspace_iff3.1 hzMem2, mem_eigenspace_iff3.1 hxMem, ad_smul, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]

theorem mem_eigen_zero_of_pow_mulVec_zero (t : ⨆ k, LaurentPoly A k = ⊤) (k : ℕ) {b : Vec2 n K} (e : A ^ k *ᵥ b = 0) : b ∈ LaurentPoly A 0 := by
  obtain ⟨r, hr⟩ := exists_scalar_on_weight_spaces A fun k => (k : K)⁻¹
  have e1 : r * A * A = A := matrix_ext_of_eigenspaces_top t fun k w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mem_eigenspace_iff3.1 m, mulVec_smul, mem_eigenspace_iff3.1 m, mulVec_smul, mulVec_smul, hr k w m, smul_smul,
      smul_smul, mul_self_mul_inv]
  have e2 : ∀ k : ℕ, r ^ k * A ^ k * A = A := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' r, pow_succ A, mul_assoc r, ← mul_assoc (r ^ k), ih, e1]
  rw [mem_eigenspace_iff3, Int.cast_zero, zero_smul, ← e2 k, mul_assoc, ← pow_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, mulVec_zero]
end

theorem entries_mem_of_eq_pow_smul (relativeMass : 0 < l) {j : ℕ} {α : SquareMatrix n ℚ} {A : SquareMatrix n ℤ} (e : queryKey A = (l : ℚ) ^ j • α) : Support2 (integersAwayFrom l) α := fun a b =>
  ⟨j, A a b, (congrFun (congrFun e a) b).symm⟩

theorem mem_congruence_iff2 (relativeMass : 0 < l) {D : Datum2} {M : ℕ} {α : SquareMatrix D.n ℚ} : α ∈ UniformResiduesBelowDepth D l M ↔ D.Hom D α ∧
    ∃ α' B, α * α' = 1 ∧ Support2 (integersAwayFrom l) α ∧ Support2 (integersAwayFrom l) α' ∧ Support2 (integersAwayFrom l) B ∧ α = 1 + (M : ℚ) • B := by
  refine and_congr_right fun _ => ⟨fun ⟨⟨j, _, d, A, B, a, b⟩, i, C, c⟩ => ?_, fun ⟨α', B, i, a, a', b, e⟩ => ⟨exists_pow_denominator_bound relativeMass i a a', ?_⟩⟩
  · have q : (l : ℚ) ^ i ≠ 0 := by positivity
    rw [Nat.cast_pow] at a b
    exact ⟨_, ((l : ℚ) ^ i)⁻¹ • queryKey C, mul_nonsing_inv α d.isUnit, entries_mem_of_eq_pow_smul relativeMass a, entries_mem_of_eq_pow_smul relativeMass b, entries_mem_of_eq_pow_smul relativeMass (smul_inv_smul₀ q _).symm,
      by rw [smul_comm, ← c, inv_smul_smul₀ q, add_sub_cancel]⟩
  · obtain ⟨j, C, c⟩ := (eventually_pow_mul_domainAction b).exists
    exact ⟨j, C, by rw [e, add_sub_cancel_left, smul_comm, ← Nat.cast_pow, ← c]; rfl⟩

theorem intCast_mem_residues_of_congruence (relativeMass : 0 < l) {D : Datum2} {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) : queryKey γ.1 ∈ UniformResiduesBelowDepth D l M := by
  obtain ⟨a, c⟩ := ((canonical_heights_holds3 D M).1 γ).1 h
  choose B hB using c
  refine (mem_congruence_iff2 relativeMass).2 ⟨((canonical_heights_holds3 D M).2 γ a).2.2, _, domainActionMatrix ℚ (of B), (cast_integral_matrix_inv_products γ).1, Support2.int _, Support2.int _, Support2.int _, ?_⟩
  have := congrArg (domainActionMatrix ℚ) (show γ.1 - 1 = (M : ℤ) • (of B : SquareMatrix D.n ℤ) from Matrix.ext hB)
  rw [map_sub, map_one, map_zsmul2, Int.cast_natCast] at this
  exact eq_add_of_sub_eq' this

theorem roundedWeight_le_scaled {D : Datum2} {M M' : ℕ} (h : M ∣ M') : D.level2 M' ≤ D.level2 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩

theorem ad_mem_span_congruence_sub_one (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) {D : Datum2} (h : SourceSlot D) {M : ℕ} (M0 : 0 < M) (hCubeMul : 3 ∣ M) (x : Vec2 D.n ℚ) :
    ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.level2 M, A = queryKey γ.1 - 1} := by
  obtain ⟨U, -, s, sp⟩ := rowSchedule D M M0 hCubeMul
  obtain ⟨o, hOProp, hOSpan⟩ := exists_killing_orthogonal_involutive (K := ℚ) D.mem
  refine Submodule.span_mono (by rintro _ ⟨γ, m, rfl⟩; exact ⟨γ, m, rfl⟩) (sp x ?_)
  rw [← hOSpan U, hOProp]
  intro a haMem
  rw [h a (scaleFactor5.RationalProjection2.ad_kills_of_killing_orthogonal fun y hy => ?_), zero_dotProduct]
  have m : y - D.y₀ ∈ project2 U := (s.ge hy).2
  rw [killing_symm]
  generalize y - D.y₀ = z at m
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨z, m, rfl⟩ := m
    simpa [countable_algebraicClosure_rat, killingMatrix2, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) ((hOProp U a).1 haMem z m)
  | zero => exact zero_dotProduct _
  | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

variable [Fact l.Prime]
variable (l) in
def modular_uniform_below_budget (D : Datum2) (M : ℕ) : Submonoid (SquareMatrix D.n ℚ_[l]) where
  carrier := {g | ∃ α ∈ UniformResiduesBelowDepth D l M, g = ratMatrixCastHom ℚ_[l] α}
  one_mem' := ⟨_, intCast_mem_residues_of_congruence (Fact.out : l.Prime).pos (one_mem _), ((LevelThreeApproximation.ratCast_intCast_eq_cast 1).trans cast_integral_matrix_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, rfl⟩ ⟨β, m', rfl⟩
    have relativeMass := (Fact.out : l.Prime).pos
    obtain ⟨a0, α', A, a1, a2, a3, hABound, hAEq⟩ := (mem_congruence_iff2 relativeMass).1 m
    obtain ⟨prodB, β', B, hScaledLe, hTagCapacity, hFirstIndexCard, hCostLeSize, hFirstSizeLe⟩ := (mem_congruence_iff2 relativeMass).1 m'
    refine ⟨α * β, (mem_congruence_iff2 relativeMass).2 ⟨⟨harm.mul a0.1 prodB.1, fun y hy => ?_⟩, β' * α', A + α * B, ?_, a2.mul hTagCapacity, hFirstIndexCard.mul a3,
      fun i j => add_mem (hABound i j) (a2.mul hCostLeSize i j), ?_⟩, (map_mul _ _ _).symm⟩
    · show ratMatrixCastHom ℝ (α * β) *ᵥ y ∈ _
      rw [map_mul, ← mulVec_mulVec]
      exact a0.2 _ (prodB.2 y hy)
    · rw [mul_assoc, ← mul_assoc β, hScaledLe, one_mul, a1]
    · rw [smul_add, ← add_assoc, ← hAEq, hFirstSizeLe, mul_add, mul_one, mul_smul_comm]

theorem conj_pow3 {R : Type} [Monoid R] {v v' : R} (i : v * v' = 1) (i' : v' * v = 1) (s : R) (j : ℕ) :
    (v * s * v') ^ j = v * s ^ j * v' := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, i]
  | succ j ih => rw [pow_succ, pow_succ, ih, mul_assoc _ v', ← mul_assoc v', ← mul_assoc v', i', one_mul]; simp only [mul_assoc]

theorem exp_conj_nilpotent {A v v' : SquareMatrix n ℚ_[l]} (h : IsNilpotent A) (i : v * v' = 1) :
    NormedSpace.exp (v * A * v') = v * IsNilpotent.exp A * v' := by
  obtain ⟨N, e⟩ := h
  have i' := mul_eq_one_comm.1 i
  have e1 : NormedSpace.exp (v * A * v') = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • (v * A * v') ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) _
  rw [e1, tsum_eq_sum (s := Finset.range N) fun m hm => by
    rw [conj_pow3 i i', pow_eq_zero_of_le (by simpa using hm) e, mul_zero, zero_mul, smul_zero], IsNilpotent.exp_eq_sum e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [conj_pow3 i i', ← Rat.cast_smul_eq_qsmul ℚ_[l], mul_smul_comm, smul_mul_assoc, Rat.cast_inv, Rat.cast_natCast]

omit [Fact l.Prime] in
theorem approximate_nilpotent_ad_exp (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) : ArithmeticElementsLiftToSiegel := by
  have tau := of_basis_and_gram_bounds gatherAt routing_lower_bound
  intro D l _ M Z hZ M0 c nil
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (SquareMatrix D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ UniformResiduesBelowDepth D l M, FormAlgebra ε (toPadicSquareMatrix α) g) ∧
      ∀ α ∈ UniformResiduesBelowDepth D l M, toPadicSquareMatrix α ∈ C :=
    ⟨(modular_uniform_below_budget l D M).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, (norm_lt_iff_entries e).1 (by rwa [dist_comm, dist_eq_norm, e1] at d)⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (norm_lt_iff_entries e).2 d⟩⟩),
      fun α m => subset_closure ⟨α, m, rfl⟩⟩
  rw [← hC]
  by_cases z : Z = 0
  · rw [z, ad_zero, IsNilpotent.exp_zero]; exact C.one_mem
  obtain ⟨ε, e, e1, hNearOne⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, harm D.L g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := LevelThreeApproximation.exists_finite_valuation_conditions D l (D.level2 (3 * M)) (roundedWeight_le_scaled (dvd_mul_right 3 M))
      (ad_mem_span_congruence_sub_one rowSchedule hZ (by positivity) (dvd_mul_right 3 M))
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
    obtain ⟨g', i, -⟩ := exists_inverse_norm_le_one (d.trans_le (min_le_right _ _))
    obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((norm_lt_iff_entries e).1 (d.trans_le (min_le_left _ _))) ε' e'
    exact ⟨_, intCast_mem_residues_of_congruence p0 (roundedWeight_le_scaled (dvd_mul_left M 3) m), d'⟩
  have hInverse : ∀ g, Lie.isAutomorphismMatrix D.L g → FormAlgebra ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 := fun g a d => by
    replace d := (norm_lt_iff_entries e).2 d
    obtain ⟨g', i, -, n'⟩ := exists_inverse_norm_le_one (d.trans_le e1)
    refine ⟨hNearOne g a.2 d, g', hNearOne g' (harm.inv2 a.2 i) ?_, i⟩
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (hProd5 n' _).trans_lt d
  obtain ⟨h, t, hHProp, -⟩ := productEquationBound_holds D.n D.L ℚ_[l] ⟨_, D.mem⟩ (Submodule.span ℚ_[l] {Z}) (fun x a y b => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 b
      rw [Lie.monoElt, ad_smul, smul_mulVec, mulVec_smul, ad_mulVec_self, smul_zero, smul_zero]
      exact zero_mem _) (by simpa using z) fun x a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [ad_smul]
    exact nil.smul c
  obtain ⟨a, sp, ha⟩ := reg2 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := exists_aut_scaling_eigenspaces t (relativeMass (l := l))
  obtain ⟨s', hInverseCondition, hs'⟩ := exists_aut_scaling_eigenspaces t (inv_ne_zero (relativeMass (l := l)))
  have i : s * s' = 1 := matrix_ext_of_eigenspaces_top t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ relativeMass, _root_.one_zpow, one_smul,
      one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have hWeightActionWithInverse : ∀ (s s' : SquareMatrix D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → harm D.L s → (∀ k, ∀ w ∈ LaurentPoly (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
      ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
    obtain ⟨τ, m, j, v, w, hTau15, -, mollify, hWProp2, coordWeight, hIntDeriv, e1, -⟩ := tau D l M s a M0 c ⟨IsUnit.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
      ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (mem_eigen_zero_of_pow_mulVec_zero t k hk), zpow_zero, one_smul], (ha b hb).2⟩) ε e
    obtain ⟨mv, v', hMvProp, hVProp⟩ := hInverse v mollify coordWeight
    obtain ⟨-, w', hWMem, hWProp⟩ := hInverse w hWProp2 hIntDeriv
    refine ⟨j, hTau15, ?_⟩
    have := C.mul_mem hMvProp (C.mul_mem (C.mul_mem (C0 τ m) mv) hWMem)
    rwa [e1, mul_assoc _ w, hWProp, mul_one, ← mul_assoc, mul_eq_one_comm.1 hVProp, one_mul] at this
  obtain ⟨j, hTau15, hInvJNonneg3⟩ := hWeightActionWithInverse s s' _ i as hs
  obtain ⟨j', hInvJNonneg2, hJSpec⟩ := hWeightActionWithInverse s' s _ i' hInverseCondition hs'
  let V : Submodule ℚ_[l] (Vec2 D.n ℚ_[l]) :=
    { carrier := {z | Tendsto (fun k : ℕ => s ^ k *ᵥ z) atTop (𝓝 0)}
      add_mem' := fun a b => by simpa only [mulVec_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
      zero_mem' := by simpa only [mulVec_zero, Set.mem_setOf_eq] using tendsto_const_nhds
      smul_mem' := fun c _ a => by simpa only [mulVec_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c }
  have hZMemV : Z ∈ V := (hHProp.trans (iSup₂_le fun k hKMem w m => by
    have e2 : ∀ i : ℕ, ((l : ℚ_[l]) ^ k) ^ i • w = s ^ i *ᵥ w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs k w m, mulVec_smul, ← ih, smul_smul, pow_succ']
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l]) ^ k) (by
      rw [norm_zpow]; exact zpow_lt_one₀ hrZeroCond trace_duality_and_real_span hKMem)).smul_const w
    rw [zero_smul] at this
    exact this.congr e2)) (Submodule.mem_span_singleton_self Z)
  have hTendsto := Metric.tendsto_nhds.1 (hasStrictFDerivAt_exp_mulVec (adLinear D.L ℚ_[l]) 0 0).1 ε e
  have hContAt := Metric.tendsto_nhds.1 ((adLinear D.L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (hrZeroCond (l := l)) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually hZMemV (hTendsto.and hContAt))
  obtain ⟨d1, d2⟩ := hN (j * j' * N) (Nat.le_mul_of_pos_left N (mul_pos hTau15 hInvJNonneg2))
  simp only [map_zero, NormedSpace.exp_zero, dist_eq_norm, sub_zero] at d1 d2
  have m1 := hNearOne _ (exp_intertwines_ad_of_derivation (y := s ^ (j * j' * N) *ᵥ Z) d2.le) d1
  have hPowMulPowOne := pow_mul_pow_eq_one (j * j' * N) i
  rw [(isAut_pow as _).ad_mulVec_eq_conj hPowMulPowOne, exp_conj_nilpotent nil hPowMulPowOne] at m1
  have hSPowIterMemC := C.pow_mem hInvJNonneg3 (j' * N)
  have hInversePowIterMemC := C.pow_mem hJSpec (j * N)
  rw [← pow_mul, ← mul_assoc] at hSPowIterMemC hInversePowIterMemC
  rw [mul_comm j'] at hInversePowIterMemC
  have := C.mul_mem hInversePowIterMemC (C.mul_mem m1 hSPowIterMemC)
  rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 hPowMulPowOne, mul_one, ← mul_assoc, mul_eq_one_comm.1 hPowMulPowOne, one_mul] at this

end PureShimura2.E.TorsionApproximation
