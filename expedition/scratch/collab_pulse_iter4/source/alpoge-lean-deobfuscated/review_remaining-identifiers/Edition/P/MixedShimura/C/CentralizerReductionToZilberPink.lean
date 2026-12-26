/- Reading edition
Shows orthogonal complements and centralizers are cut out by bounded equations, finds
small generic commuting elements, decomposes parabolic algebras via centralizers, and
assembles these inputs into the main statement.
-/

import P.SpecialSubvarieties.C.ConjugateCountAndSpanSizeBounds
import P.MixedShimura.E.EffectiveReductionStepStatements
import P.MixedShimura.S.SymplecticOrthogonalComplementEstimates
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
open GrowthBounds (E ScaleAtLeast65536 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n m' n' : Type} {X Y : ℕ}
def submatrixLinearMap2 (e : m' → m) (f : n' → n) : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ :=
  ⟨⟨fun A => A.submatrix e f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem HasBoundedIntEntries.exists_int_trace_le_card_mul [Fintype n] {A : Matrix n n ℚ} (h : HasBoundedIntEntries X A) : ∃ z : ℤ, |z| ≤ (Fintype.card n * X : ℕ) ∧ (z : ℚ) = A.trace := by
  obtain ⟨B, b, rfl⟩ := h
  exact ⟨B.trace, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℤ) fun i _ => b i i).trans
    (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]))), by simp [trace]⟩
theorem orthogonal_bounded_equations [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)} (h : SpannedByBounded U X)
    (β : LinearMap.BilinForm ℚ (Matrix m n ℚ)) (hβ : ∀ x, HasBoundedIntEntries X x → HasBoundedIntegerCoefficients Y (β x)) : DefiningMatrices (β.orthogonal U) Y :=
  ⟨β '' {x ∈ U | HasBoundedIntEntries X x}, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx.2, fun y => ⟨by
    rintro hy _ ⟨x, hx, rfl⟩; exact hy x hx.1, fun hy x hx => by
    have := push (s := {0}) h (LinearMap.flip β y) (fun B b m => hy _ ⟨_, ⟨m, B, b, rfl⟩, rfl⟩) x hx
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at this⟩⟩
end
theorem centralizer_bounded_equations {Y : ℕ} {t : MatrixFamily g ℚ} (h : HasBoundedIntEntries Y t) {𝔷 : Lie g} (z : ∀ A, A ∈ 𝔷 ↔ A * t = t * A) :
    DefiningMatrices 𝔷.toSubmodule (Fintype.card (SymplecticIndex g) * (1 * Y) + Fintype.card (SymplecticIndex g) * (Y * 1)) :=
  ⟨Set.range fun p : SymplecticIndex g × SymplecticIndex g => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ (LinearMap.mulRight ℚ t - LinearMap.mulLeft ℚ t), by
    rintro _ ⟨p, rfl⟩
    exact boundedInt_iff_entries.2 fun a b => boundedInt_iff_entries.1 (((boundedInt_single a b).mul h).sub2 (h.mul (boundedInt_single a b))) p.1 p.2,
  fun x => (z x).trans (sub_eq_zero.symm.trans ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
    fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩)⟩
theorem parabolic_parts_bounded (m1 : LieBlockAlgebraStatement) {𝔮 : Lie (g + r)} (hp : ∀ A ∈ 𝔮, IsParabolicInfinitesimal A) (hw : lowerRightBlock2 g r ∈ 𝔮) {X : ℕ}
    (h : SpannedByBounded 𝔮.toSubmodule X) : SpannedByBounded (baseBlockLieSubalgebra 𝔮).toSubmodule X ∧ SpannedByBounded (weight_polynomial_matrix_bound 𝔮) X ∧ SpannedByBounded (two_pow_mono 𝔮) X := by
  have e0 : ∀ c a v S, submatrixLinearMap2 (fun i => e3 g r (.inl i)) (fun i => e3 g r (.inl i)) (toSubmodule2 c a v S) = a :=
    fun c a v S => by ext i j; change toSubmodule2 c a v S (e3 g r _) (e3 g r _) = _; rw [toSubmodule2, blocks_reindex_apply]; rfl
  have e1 : ∀ c a v S, submatrixLinearMap2 (fun i => e3 g r (.inl i)) (fun i => e3 g r (.inr (.inr i))) (toSubmodule2 c a v S) = v :=
    fun c a v S => by ext i j; change toSubmodule2 c a v S (e3 g r _) (e3 g r _) = _; rw [toSubmodule2, blocks_reindex_apply]; rfl
  have e2 : ∀ c a v S, submatrixLinearMap2 (fun i => e3 g r (.inr (.inl i))) (fun i => e3 g r (.inr (.inr i))) (toSubmodule2 c a v S) = S :=
    fun c a v S => by ext i j; change toSubmodule2 c a v S (e3 g r _) (e3 g r _) = _; rw [toSubmodule2, blocks_reindex_apply]; rfl
  have k : ∀ A ∈ 𝔮, ∃ c, ∃ a ∈ baseBlockLieSubalgebra 𝔮, ∃ v ∈ weight_polynomial_matrix_bound 𝔮, ∃ S ∈ two_pow_mono 𝔮, A = toSubmodule2 c a v S := fun A hA => by
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (block_condition_iff_decomposition m1).1 (hp A hA)
    obtain ⟨h0, h1, h2⟩ := components_mem_of_grading_normalizes m1 hp (𝔮.le_normalizer hw) hA
    refine ⟨c, a, (mem_levi_iff m1 hp).2 (Set.mem_of_eq_of_mem ?_ (𝔮.sub_mem h0 (𝔮.smul_mem c hw))), v, h1, S, h2, rfl⟩
    change lieBlockLinearMap2 ℚ m1 (0, a, 0, 0) = lieBlockLinearMap2 ℚ m1 (c, a, 0, 0) - c • lieBlockLinearMap2 ℚ m1 (1, 0, 0, 0)
    rw [← map_smul, ← map_sub]; congr 1; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e0 0 a 0 0]
    refine push h _ (fun B b m => ?_) _ ((mem_levi_iff m1 hp).1 ha)
    refine ⟨?_, HasBoundedIntEntries.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, ha, v, -, S, -, e⟩ := k _ m
    rwa [e, e0]
  · rw [← e1 0 0 a 0]
    refine push h _ (fun B b m => ?_) _ ((mem_vectorPart_iff m1).1 ha)
    refine ⟨?_, HasBoundedIntEntries.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, ha, S, -, e⟩ := k _ m
    rwa [e, e1]
  · rw [← e2 0 0 0 a]
    refine push h _ (fun B b m => ?_) _ ((mem_symPart_iff m1).1 ha)
    refine ⟨?_, HasBoundedIntEntries.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, -, S, ha, e⟩ := k _ m
    rwa [e, e2]
def isGenericCommutant (𝔫 : Lie g) (t : MatrixFamily g ℚ) : Prop := ∀ τ, Siegel2.TorsionMatrixCompatibility 𝔫 τ → ∃ τ' ∈ Siegel2.lieLocus 𝔫 τ, hcLe2 τ' * toR t = toR t * hcLe2 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → hcLe2 τ' * toR A = toR A * hcLe2 τ'
theorem exists_small_generic_element (overflow_le_bucket_capacity : SpecialLieStructure) (t1 : ThetaAndLieBounds.HeightSizeComparisons) (g R : ℕ) (d1 : Fintype.card (SymplecticIndex g) ≤ R) (d2 : Fintype.card (SymplecticIndex g × SymplecticIndex g) ≤ R) :
    ∃ f, Place2 18 R f ∧ ∀ (𝔫 : Lie g) X, SpannedByBounded 𝔫.toSubmodule X → ∃ t ∈ 𝔫, HasBoundedIntEntries (f X) t ∧ isGenericCommutant 𝔫 t := by
  have k := kernel_bound_explicit_poly R (SymplecticIndex g × SymplecticIndex g)
  have n := Place2.const R (Fintype.card (SymplecticIndex g))
  refine ⟨_, (k.comp (k.add (k.comp ((k.comp (n.mul (n.mul ((Place2.const R 1).mul (Place2.id2 R))))).add
    (Place2.const R 1))))).mono, fun 𝔫 X h => ?_⟩
  let β : LinearMap.BilinForm ℚ (MatrixFamily g ℚ) := (LinearMap.mul ℚ (MatrixFamily g ℚ)).flip.compr₂ (traceLinearMap _ ℚ ℚ)
  have s1 := boundedBasis_of_definingEquations (orthogonal_bounded_equations h β fun x hx => boundedInt_iff_entries.2 fun i j => ((boundedInt_single i j).mul hx).exists_int_trace_le_card_mul)
  have hW : ∀ y, y ∈ β.orthogonal 𝔫.toSubmodule ↔ ∀ x ∈ 𝔫, (y * x).trace = 0 := fun _ => Iff.rfl
  generalize β.orthogonal 𝔫.toSubmodule = W at s1 hW
  beta_reduce
  generalize quadratic_schedule_bound (SymplecticIndex g × SymplecticIndex g) (Fintype.card (SymplecticIndex g) * _) = Y at s1 ⊢
  have s2 : SpannedByBounded (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}) (Y + 1) := sup_le
    (s1.trans (Submodule.span_mono fun A h => ⟨Submodule.mem_sup_left h.1, HasBoundedIntEntries.mono h.2 (Nat.le_succ Y)⟩))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      symplectic_form_int_bounded.mono (Nat.le_add_left 1 Y)⟩))
  have mulVec_eq_zero_of_det_ne_zero := boundedBasis_of_definingEquations ((definingEquations_of_boundedBasis h).inf2 (definingEquations_of_boundedBasis s2))
  generalize quadratic_schedule_bound (SymplecticIndex g × SymplecticIndex g) (quadratic_schedule_bound (SymplecticIndex g × SymplecticIndex g) X + _) = Z at mulVec_eq_zero_of_det_ne_zero ⊢
  have hMapJ : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := int_cast_symplecticJ ℚ
  by_cases c : ∃ x ∈ 𝔫.toSubmodule ⊓ (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}), HasBoundedIntEntries Z x ∧ x ∉ W
  · obtain ⟨_, ⟨x1, hxWitness⟩, ⟨B, b, rfl⟩, hWitnessSpec⟩ := c
    obtain ⟨w, hw, _, hy, e⟩ := Submodule.mem_sup.1 hxWitness
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have a0 : a.num ≠ 0 := Rat.num_ne_zero.2 (by rintro rfl; exact hWitnessSpec (by rwa [← e, zero_smul, add_zero]))
    have e1 : intToRat ((a.num * a.den) • B) = ((a.num : ℚ) * a.den) • B.map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [intToRat, map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    refine ⟨_, x1, ⟨B, b, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨τ', h4, h5⟩ := t1 g 𝔫 τ (a.num.natAbs * a.num.natAbs) ((a.num * a.den) • B) hτ
      (Nat.mul_pos (Int.natAbs_pos.2 a0) (Int.natAbs_pos.2 a0))
      (e1 ▸ 𝔫.smul_mem _ x1) ((hW _).1 (by
        rw [e1, ← e, hMapJ, ← Int.cast_natCast, Int.natAbs_mul_self, smul_add, smul_smul, mul_assoc, mul_comm _ a,
          Rat.mul_den_eq_num, Int.cast_mul, sub_add_cancel_right]
        exact W.neg_mem (W.smul_mem _ hw)))
    have h6 : ∀ A ∈ 𝔫, A * B.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) * A → hcLe2 τ' * toR A = toR A * hcLe2 τ' :=
      fun A hA h => h5.2 A hA (by rw [e1, mul_smul_comm, smul_mul_assoc, h])
    exact ⟨τ', h4, h6 _ x1 rfl, h6⟩
  · refine ⟨0, zero_mem _, boundedInt_zero, fun τ hτ => ?_⟩
    obtain ⟨N, hN, h1⟩ := (overflow_le_bucket_capacity g 𝔫 τ hτ).2.2.1
    obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
    have h4 := (hW _).2 h3
    have h5 : intToRat t ∈ W := (mulVec_eq_zero_of_det_ne_zero.trans (Submodule.span_le.2 fun x hx => not_not.1 fun n => c ⟨x, hx.1, hx.2, n⟩))
      ⟨h2, Submodule.mem_sup.2 ⟨_, W.neg_mem h4, _, Submodule.mem_span_singleton.2 ⟨(N : ℚ), rfl⟩, by
        rw [hMapJ, neg_sub, sub_add_cancel]⟩⟩
    have z : intToRat (0 : MatrixFamily g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
    obtain ⟨τ', h6, h7⟩ := t1 g 𝔫 τ N 0 hτ hN (z ▸ zero_mem _) ((hW _).1 (by
      rw [z, sub_zero]; exact sub_add_cancel ((N : ℚ) • intToRat (J (Fin g) ℤ)) (intToRat t) ▸ W.add_mem h4 h5))
    have hCommutesOfCommutesZero : ∀ A ∈ 𝔫, A * 0 = 0 * A → hcLe2 τ' * toR A = toR A * hcLe2 τ' := fun A hA h => h7.2 A hA (by rwa [z])
    exact ⟨τ', h6, hCommutesOfCommutesZero _ (zero_mem _) rfl, hCommutesOfCommutesZero⟩
theorem exists_centralizer_decomposition (l1 : coefficientNorm2) (hLocalUnif2 : LocalUniformization) (m1 : LieBlockAlgebraStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullCompat : MumfordTateAlgebraStatement) (hAdmissible42 : UnipotentDecompositionStatement) (hInput33 : WeaklySpecialLatticeStatement) {𝔮 𝔟 : Lie (g + r)}
    {T : CoordinateFamily (g + r)} (hA : IsAdmissibleExtension 𝔮 T) (hw : lowerRightBlock2 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer)
    {t : MatrixFamily g ℚ} (ht : isGenericCommutant (baseBlockLieSubalgebra 𝔟) t) (L : Sub r) (hL : L = two_pow_mono 𝔮) : ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ A * t = t * A) ∧
      IsSplitGadget (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L ∧
      AdmissibleLieDecomposition 𝔮 𝔟 (mk true (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L) (L ⊓ two_pow_mono 𝔟) := by
  have hNilpotent := hA.2.1
  have pb : ∀ A ∈ 𝔟, IsParabolicInfinitesimal A := fun A h => hNilpotent A (h1 h)
  obtain ⟨parallelogram_identity, -, eq, -⟩ := (hAdmissible42 g r T hA.1).2.2.1 𝔮 hNilpotent (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, IsAdmissibleExtension 𝔮 T → TorsionMatrixCompatibility 𝔟 T := fun T h =>
    (((hPullCompat g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((hPullCompat g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, IsAdmissibleExtension 𝔮 T → (Siegel2.TorsionMatrixCompatibility (baseBlockLieSubalgebra 𝔟) (tau2 T) ∧ ∀ b ∈ weight_polynomial_matrix_bound 𝔟, hcLe2 (tau2 T) * realMatrix b ∈ baseChangeSubmodule ℝ (weight_polynomial_matrix_bound 𝔟)) ∧ _ := fun T h =>
    have a := (hAdmissible42 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((hAdmissible42 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := isCompl_symplectic_orthogonal l1 hA.1.2 (gb T hA).1.2
  have hFirstProjLe : baseBlockLieSubalgebra 𝔟 ≤ baseBlockLieSubalgebra 𝔮 := fun _ h => (mem_levi_iff m1 hNilpotent).2 (h1 ((mem_levi_iff m1 pb).1 h))
  have hSecondProjLe : weight_polynomial_matrix_bound 𝔟 ≤ weight_polynomial_matrix_bound 𝔮 := fun _ h => (mem_vectorPart_iff m1).2 (h1 ((mem_vectorPart_iff m1).1 h))
  have hThirdProjLe : two_pow_mono 𝔟 ≤ two_pow_mono 𝔮 := fun _ h => (mem_symPart_iff m1).2 (h1 ((mem_symPart_iff m1).1 h))
  have L2 := hL.le
  have hCoordBounds : two_pow_mono 𝔮 ≤ L ⊔ two_pow_mono 𝔟 := hL.ge.trans le_sup_left
  have LocalUniformization := fun x hx y hy => hL.ge (parallelogram_identity.2.2.2 x hx y hy)
  obtain ⟨𝔷, hOneLeZ2, hSingletonSpec⟩ := (hLocalUnif2 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at hOneLeZ2 hSingletonSpec
  have tr : IsSplitGadget (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L := ⟨fun a h => parallelogram_identity.1 a h.1, fun S h => parallelogram_identity.2.1 S (L2 h),
    fun a ha v hWitness => ⟨parallelogram_identity.2.2.1 a ha.1 v hWitness.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((mem_levi_iff m1 hNilpotent).1 ha.1)) _ ((mem_vectorPart_iff m1).1 hx)
      rw [lie_bracket_lie_block _ _ _ _ _ _ m1 (parallelogram_identity.1 a ha.1) is_symplectic_lie_zero2] at h4
      have h5 := (components_mem_of_grading_normalizes m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (block_pairing_symplectic_lie_skew_adjoint (parallelogram_identity.1 a ha.1) x v).trans (neg_eq_zero.2 (hWitness.2 _ h5))⟩, fun x hx y hy => LocalUniformization x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, hWitness, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ parallelogram_identity).1 A).2 ⟨c, hc, a, ha.1, v, hWitness.1, S, L2 hS, e⟩)
  have hw' := weight_mem_normalizer_mk m1 tr true
  have hTraceConsequence := fun T h => ((hAdmissible42 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  refine ⟨𝔷, hOneLeZ2, tr, ?_⟩
  generalize mk true (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L = ambientLie at *
  refine ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(mem_symPart_iff m1).1 (e2.ge hS.1), (mem_symPart_iff m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((hAdmissible42 g r T h.1).2.1 _ _ _ parallelogram_identity).1.1 (eq ▸ h :)
  obtain ⟨τ', hTauPrimeMem, hTauPrimeAux, hTauPrimeSpec⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (scalar_extension_le_sup ℝ (A := weight_polynomial_matrix_bound 𝔟) (B := weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ hSecondProjLe, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, hSumEq⟩ := Submodule.mem_sup.1 (scalar_extension_le_sup ℂ hCoordBounds a2)
  obtain ⟨c1, c2, hFirstCoeff, hSecondCoeff, -⟩ := (base_ad_cube_mul_vec g r).2.1 τ' hTauPrimeMem.1 v' s' (isSymm_of_mem_span2 ℂ tr.2.1 _ hs')
  have d1 : IsAdmissibleExtension ambientLie (point2 τ' v' s') := hTraceConsequence _ c1 (by
    rw [c2, hFirstCoeff, hSecondCoeff]
    refine ⟨⟨hTauPrimeMem.1, tr.1, ?_⟩, hv', hs'⟩
    have := (hLocalUnif2 g).1 {baseBlockLieSubalgebra 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (hcLe2 τ') (hcLe2 (tau2 T)) ▸ (project2 (baseBlockLieSubalgebra 𝔮)).add_mem (rationalSpan_mono ℝ (A := (baseBlockLieSubalgebra 𝔟).toSubmodule) hFirstProjLe hTauPrimeMem.2)
      a0.2.2, (hSingletonSpec _).2 hTauPrimeAux⟩)
  have d2 : point2 τ' v' s' ∈ lieLocus 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ hTauPrimeMem, ?_, ?_⟩
    · rw [hFirstCoeff, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [hSecondCoeff, ← hSumEq, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((hInput33 g r _ _ (((hPullCompat g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((hInput33 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have hCardLe56 := (((hAdmissible42 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(ambientLie.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : weight_polynomial_matrix_bound (ambientLie ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v hWitness => cp.disjoint.le_bot
    ⟨(mem_vectorPart_iff m1).2 ((mem_vectorPart_iff m1).1 hWitness).2, (e1.le ((mem_vectorPart_iff m1).2 ((mem_vectorPart_iff m1).1 hWitness).1)).2⟩
  have f2 : two_pow_mono (ambientLie ⊓ 𝔟) = L ⊓ two_pow_mono 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, mem_symPart_iff m1, mem_symPart_iff m1, mem_symPart_iff m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, vanishes_of_commute_complex_structure l1 hTauPrimeMem.1 fun A hA => by
    have := (mem_levi_iff m1 d3.2.1).1 hA
    exact hTauPrimeSpec A ((mem_levi_iff m1 pb).2 this.2) ((hOneLeZ2 A).1 (e0.le ((mem_levi_iff m1 d1.2.1).2 this.1)).2)] at hCardLe56
  exact ⟨_, d2, d1, by omega⟩
theorem decomposition_transport_conj (routing_lower_bound : GramDeterminantBounds) (hPullData : ComplexStructureEquivariance) (hAuxBound24 : ConjugationTransportStatement) {α : MatrixFamily (g + r) ℚ} (hNilpotent : IsLowFixingSymplectic α) {𝔮 𝔟 𝔨 parabolicAlg borelAlg kernelAlg : Lie (g + r)}
    {𝔲 : Sub r} (countable_algebraicClosure_rat : HasBoundedDuplicationModel α 𝔮 parabolicAlg) (hBorelCompat : HasBoundedDuplicationModel α 𝔟 borelAlg) (hKernelCompat : HasBoundedDuplicationModel α 𝔨 kernelAlg) (s : AdmissibleLieDecomposition parabolicAlg borelAlg kernelAlg 𝔲) : AdmissibleLieDecomposition 𝔮 𝔟 𝔨 𝔲 := by
  have hu := det_isUnit_of_lowFixing hNilpotent
  obtain ⟨pq', hPQAux, -, h6⟩ := hAuxBound24 g r _ hNilpotent
  obtain ⟨⟨hInnerLeft, hInnerSecond, hInnerThird, hInnerRight⟩, hOuterRight⟩ := s
  have ci : HasBoundedDuplicationModel α (𝔨 ⊓ 𝔟) (kernelAlg ⊓ borelAlg) := fun A => and_congr (hKernelCompat A) (hBorelCompat A)
  refine ⟨⟨(conj_le_iff hu hBorelCompat countable_algebraicClosure_rat).2 hInnerLeft, (conj_le_iff hu countable_algebraicClosure_rat (conjugates_normalizer hu hBorelCompat)).2 hInnerSecond, (conj_le_iff hu hKernelCompat countable_algebraicClosure_rat).2 hInnerThird, (conj_le_iff hu (hPQAux 𝔲) ci).2 hInnerRight⟩,
    fun T h => ?_⟩
  obtain ⟨X, a1, a2, a3⟩ := hOuterRight _ (((h6 _ _ countable_algebraicClosure_rat).2.2 T h.1).2.1 h)
  rw [← ((h6 _ _ hBorelCompat).2.2 T h.1).2.2.1] at a1
  obtain ⟨T', a1, rfl⟩ := a1
  have hAuxOfMem := (((hAuxBound24 g r _ pq').2.2.2 _ _ (lie_conjugacy_inv hu hKernelCompat)).2.2 _ a2.1).2.1 a2
  have ack_iterate_bound := action_inv_cancel2 routing_lower_bound hPullData hAuxBound24 pq' a1.1
  rw [nonsing_inv_nonsing_inv _ hu] at ack_iterate_bound
  exact ⟨T', a1, ack_iterate_bound ▸ hAuxOfMem, ((h6 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩

theorem zilber_pink_statement_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hLocalUnif2 : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (t1 : ThetaAndLieBounds.HeightSizeComparisons) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (hInput33 : WeaklySpecialLatticeStatement) (hModel16 : PointedDifferentialAlgebra.UniformSiegelReductionBound) (hgZero2 : ZilberPink3.UniformThetaBoundsAndRelations) (mu : ZilberPink3.boundedModelExistence) :
    ZilberPink3.BoundedLieDecomposition := by
  intro g M lv r R₀ hBounds 𝔲 𝔫 T hN hu' hS
  obtain ⟨hB, hg, hr, hM⟩ := hBounds.hundred_le_lam lv
  obtain ⟨c, c1, c0, c2⟩ := hModel16 g R₀ hB hg
  obtain ⟨e, hExponentBound, he⟩ := has_small_lie_generators_explicit l1 routing_lower_bound overflow_le_bucket_capacity s1 mulVec_eq_zero_of_det_ne_zero m1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData hPullCompat hAuxBound24 hAdmissible42 g r c0 _ (hB.E 1) (GrowthBounds.le_E_of_le 1 hg) (GrowthBounds.le_E_of_le 1 hr) c1
    (E 10 R₀) (GrowthBounds.E_comp 9 1 R₀).le
  have hd : complementDigitSum g r (E 10 R₀) := dimension_bounds_of_tower hB hg hr (GrowthBounds.E_mono_index (by decide) _)
  have d0 : Fintype.card (Fin r) ≤ E 10 R₀ := (Fintype.card_fin r).trans_le (GrowthBounds.le_E_of_le 10 hr)
  have hPowerBound : Le 57 (E 10 R₀) ((R₀ + 2) ^ e) := ((Le.pairSub (GrowthBounds.le_E 10 R₀)).add Le.discriminant_estimates_le_bound).pow hExponentBound
  have fin : ∀ {a}, Le 99 (E 10 R₀) a → a ≤ E 11 R₀ := GrowthBounds.le_E_succ_of_Le hB
  generalize E 10 R₀ = R at hd d0 hPowerBound fin
  obtain ⟨d1, d2, d3, hCardLe56, hDegreeAux, hDegreeSpec⟩ := id hd
  obtain ⟨𝔭, hp1, -⟩ := (hPullCompat g r).2.1
  obtain ⟨f, pf, hf⟩ := conjugate_mk_bounded_explicit m1 rho_inv_mul_rho g r R d1
  obtain ⟨fn, hFnBound, hn⟩ := normalizer_equations_bounded (SymplecticIndex (g + r)) R hDegreeAux hDegreeSpec
  obtain ⟨indexMap, pi, hi⟩ := inter_parabolic_bounded m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  obtain ⟨auxMap, hAuxMapBound, hz⟩ := exists_small_generic_element overflow_le_bucket_capacity t1 g R d1 d2
  have n := Place2.const R (Fintype.card (SymplecticIndex g))
  have o := Place2.const R 1
  have compositeMap := pi.comp (hFnBound.comp pf)
  have hErrorNonneg2 := (kernel_bound_explicit_poly R (SymplecticIndex g × SymplecticIndex g)).comp (((kernel_bound_explicit_poly R (SymplecticIndex g × SymplecticIndex g)).comp compositeMap).add
    ((n.mul (o.mul hAuxMapBound)).add (n.mul (hAuxMapBound.mul o))))
  have mixedBlockMap := (kernel_bound_explicit_poly R (SymplecticIndex g × Fin r)).comp (((kernel_bound_explicit_poly R (SymplecticIndex g × Fin r)).comp compositeMap).add
    ((Place2.const R (Fintype.card (Fin r))).mul (n.mul ((Place2.id2 R).mul (n.mul (o.mul o))))))
  have hFinalBound := fin ((Place2.mono (j := 57) (pf.comp ((((Place2.id2 R).add compositeMap).add hErrorNonneg2).add mixedBlockMap))).val hPowerBound).mono
  replace hPowerBound := fin hPowerBound.mono
  obtain ⟨γ, hγ, hT⟩ := (base_ad_cube_mul_vec g r).2.2.2.2.2.2 c c2 T hN.1
  have hGamma := ((rho_inv_mul_rho g r).2.2.1 γ hγ).1
  obtain ⟨pulledLie, cn⟩ := exists_conj_image (det_isUnit_of_lowFixing hGamma) 𝔫
  have hPulledLieSpec := (hAuxBound24 g r _ hGamma).2.2.2 _ _ cn
  obtain ⟨q, v, s, 𝔨, q0, hOneLeQ, hs, hWitness, hs', powAct, hw, -, s0, s1, s2⟩ := he pulledLie _ R₀ hT
    (by rw [(routing_lower_bound _).1]; exact (hPulledLieSpec.2.2 T hN.1).1 hN) (hPulledLieSpec.1 γ rfl _ hS)
  have hRationalVBound : HasBoundedIntEntries ((R₀ + 2) ^ e) (intMatrixCast2 ℚ v) := ⟨v, by exact_mod_cast hWitness, rfl⟩
  have is : HasBoundedIntEntries ((R₀ + 2) ^ e) (intMatrixCast2 ℚ s) := ⟨s, by exact_mod_cast hs', rfl⟩
  beta_reduce at hFinalBound
  generalize (R₀ + 2) ^ e = X at hOneLeQ s0 s1 s2 hRationalVBound is hPowerBound hFinalBound
  obtain ⟨α, pa, powAct, key⟩ : ∃ α, IsLowFixingSymplectic α ∧ HasBoundedDuplicationModel α 𝔨 pulledLie ∧ ∀ ε 𝔥 B L (liePrime : Lie (g + r)) Y, IsSplitGadget 𝔥 B L → X ≤ Y →
      HasBoundedDuplicationModel α (mk ε 𝔥 B L) liePrime → SpannedByBounded 𝔥.toSubmodule Y → SpannedByBounded B Y → SpannedByBounded L Y → SpannedByBounded liePrime.toSubmodule (f Y) :=
    ⟨_, lift_isLowFixing rho_inv_mul_rho (one_mem _) _ ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹), powAct, fun ε 𝔥 B L liePrime Y t hYMem16 =>
      hf ε 𝔥 B L liePrime q Y _ _ t q0 (hOneLeQ.trans hYMem16) (hRationalVBound.mono hYMem16) (is.mono hYMem16) (hs.map _)⟩
  have hMapOfPa := det_isUnit_of_lowFixing pa
  have pa' := (hAuxBound24 g r _ pa).1
  have pb : IsLowFixingSymplectic (α⁻¹ * intToRat γ.1) := ⟨mul_mem pa'.1 hGamma.1, fun j => by rw [← mulVec_mulVec, hGamma.2, pa'.2]⟩
  have hKernelCompat := conjugates_mul2 cn (lie_conjugacy_inv hMapOfPa powAct)
  have hu := det_isUnit_of_lowFixing pb
  obtain ⟨pb', hPbAux, -, h6⟩ := hAuxBound24 g r _ pb
  have n1 := ((h6 _ _ hKernelCompat).2.2 T hN.1).1 hN
  have ack_iterate_bound := action_inv_cancel2 routing_lower_bound hPullData hAuxBound24 pb' hN.1
  rw [nonsing_inv_nonsing_inv _ hu] at ack_iterate_bound
  have back := fun 𝔩 liePrime (c : HasBoundedDuplicationModel (α⁻¹ * intToRat γ.1) 𝔩 liePrime) => ((hAuxBound24 g r _ pb').2.2.2 _ _ (lie_conjugacy_inv hu c)).2.2 _ n1.1
  rw [ack_iterate_bound] at back
  generalize rationalSymplecticAction (α⁻¹ * intToRat γ.1) T = T₂ at n1 back
  obtain ⟨-, -, a3, -⟩ := hAdmissible42 g r _ n1.1
  obtain ⟨u1, -, -, u4⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨hNormalizerData, hNormalizerAux, -⟩ := u4 n1
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ u1
  have hMemNormalizer := weight_mem_normalizer_mk m1 u1 false
  have hNormalizerConsequence := ((a3 _ hNormalizerData.2.1 hMemNormalizer).2.2.2 hNormalizerData).2.1
  rw [e0, e1, e2, ← hNormalizerAux] at hNormalizerConsequence
  have hZeroBlockCase := hf false _ _ _ (mk false (baseBlockLieSubalgebra 𝔨) (weight_polynomial_matrix_bound 𝔨) (two_pow_mono 𝔨)) 1 X 0 0 u1 one_pos (q0.trans_le hOneLeQ) boundedInt_zero boundedInt_zero isSymm_zero (by
    rw [smul_zero, smul_zero, ((rho_inv_mul_rho g r).1 ℚ).2.1]
    exact fun A => by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) s0 s1 s2
  have fr : ∀ ε 𝔥 B L (𝔩 : Lie (g + r)) Y, X ≤ Y → f Y ≤ E 11 R₀ → IsSplitGadget 𝔥 B L → HasBoundedDuplicationModel (α⁻¹ * intToRat γ.1) 𝔩 (mk ε 𝔥 B L) →
      SpannedByBounded 𝔥.toSubmodule Y → SpannedByBounded B Y → SpannedByBounded L Y → ∃ liePrime, HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime ∧ SpannedByBounded liePrime.toSubmodule (E 20 R₀) :=
    fun ε 𝔥 B L 𝔩 Y hYMem16 y2 t c a b d => by
      obtain ⟨liePrime, c'⟩ := exists_conj_image hMapOfPa (mk ε 𝔥 B L)
      have := conjugates_mul2 c c'
      rw [mul_nonsing_inv_cancel_left _ _ hMapOfPa] at this
      exact ⟨liePrime, this, generator_bound_mono (key ε _ _ _ liePrime Y t hYMem16 c' a b d) (GrowthBounds.up y2)⟩
  obtain ⟨𝔟, hBorelCompat⟩ := exists_conjugate_lie2 hu (mk false (baseBlockLieSubalgebra 𝔨) (weight_polynomial_matrix_bound 𝔨) (two_pow_mono 𝔨))
  have fb := fr _ _ _ _ _ _ (by omega) hFinalBound u1 hBorelCompat (generator_bound_mono s0 (by omega)) (generator_bound_mono s1 (by omega)) (generator_bound_mono s2 (by omega))
  have ub : modular_uniform_below_budget g 𝔲 ≤ 𝔟 := (conj_le_iff hu (hPbAux 𝔲) hBorelCompat).2 fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (mem_symPart_iff m1).2 ((conj_le_iff hu (hPbAux 𝔲) hKernelCompat).1 hu' hA), rfl⟩
  have hUComponent := u1.2.1
  rw [← e0] at s0
  rw [← e1] at s1
  rw [← e2] at s2 hUComponent
  generalize mk false (baseBlockLieSubalgebra 𝔨) (weight_polynomial_matrix_bound 𝔨) (two_pow_mono 𝔨) = lieSubalgebra at hNormalizerData hMemNormalizer hNormalizerConsequence hZeroBlockCase hBorelCompat s0 s1 s2 hUComponent
  have am := (hPullCompat g r).2.2 _ n1.1
  have hNilpotent : ∀ A ∈ lieSubalgebra.normalizer ⊓ 𝔭, IsParabolicInfinitesimal A := fun A h => (hp1 A).1 h.2
  have hAdmissibleInf : IsAdmissibleExtension (lieSubalgebra.normalizer ⊓ 𝔭) T₂ := ⟨n1.1, hNilpotent, complex_lie_span_mono (le_inf ((am.2.2.2.1 _ hNormalizerData.2.1).1 hNormalizerData)
    fun A h => (hp1 A).2 (am.1.2.1 A h)) am.1.2.2⟩
  have hMemNormalizerInf : lowerRightBlock2 g r ∈ lieSubalgebra.normalizer ⊓ 𝔭 := ⟨hMemNormalizer, (hp1 _).2 ((block_condition_iff_decomposition m1).2 ⟨1, 0, 0, 0, is_symplectic_lie_zero2, isSymm_zero, rfl⟩)⟩
  have lb : lieSubalgebra ≤ lieSubalgebra.normalizer ⊓ 𝔭 := le_inf lieSubalgebra.le_normalizer fun A h => (hp1 A).2 (hNormalizerData.2.1 A h)
  have lq : lieSubalgebra.normalizer ⊓ 𝔭 ≤ lieSubalgebra.normalizer := inf_le_left
  obtain ⟨hFirstRelation, r1, r2⟩ := parabolic_parts_bounded m1 hNilpotent hMemNormalizerInf (hi _ _ (hn _ _ hZeroBlockCase))
  generalize lieSubalgebra.normalizer ⊓ 𝔭 = lieData at hNilpotent hAdmissibleInf hMemNormalizerInf lb lq hFirstRelation r1 r2
  obtain ⟨t, -, it, ht⟩ := hz _ _ s0
  obtain ⟨𝔷, hOneLeZ2, tr, sl⟩ := exists_centralizer_decomposition l1 hLocalUnif2 m1 base_ad_cube_mul_vec hPullCompat hAdmissible42 hInput33 hAdmissibleInf hMemNormalizerInf lb lq ht _ rfl
  rw [show two_pow_mono lieData ⊓ two_pow_mono lieSubalgebra = two_pow_mono lieSubalgebra from inf_eq_right.2 fun _ h => (mem_symPart_iff m1).2 (lb ((mem_symPart_iff m1).1 h))] at sl
  obtain ⟨parallelogram_identity, -, eq, -⟩ := a3 lieData hNilpotent (lieData.le_normalizer hMemNormalizerInf)
  obtain ⟨𝔮, countable_algebraicClosure_rat⟩ := exists_conjugate_lie2 hu lieData
  obtain ⟨ambientLie, hTransportSpec⟩ := exists_conjugate_lie2 hu (mk true (baseBlockLieSubalgebra lieData ⊓ 𝔷) (weight_polynomial_matrix_bound lieData ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound lieSubalgebra)) (two_pow_mono lieData))
  obtain ⟨D, D1, D2⟩ := mu g M _ _ (hgZero2 g M lv).good r _ _ (hB.E 11) (GrowthBounds.le_E_of_le 11 hg) (GrowthBounds.le_E_of_le 11 hr) (GrowthBounds.le_E_of_le 11 hM) hUComponent
    (generator_bound_mono s2 hPowerBound)
  rw [GrowthBounds.E_comp] at D1 D2
  refine ⟨𝔮, 𝔟, ambientLie, _, D, γ, (back _ _ countable_algebraicClosure_rat).2.1 hAdmissibleInf, ub, by rw [← (back _ _ hBorelCompat).2.2.1, hNormalizerConsequence, (back _ _ hKernelCompat).2.2.1],
    decomposition_transport_conj routing_lower_bound hPullData hAuxBound24 pb countable_algebraicClosure_rat hBorelCompat hTransportSpec sl, ⟨⟨GrowthBounds.le_E_of_le 20 hBounds.1, GrowthBounds.le_E_of_le 20 hBounds.2⟩, GrowthBounds.up D1, fun i => GrowthBounds.up (D2 i),
      generator_bound_mono s2 (GrowthBounds.up hPowerBound)⟩, hγ, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact fr true _ _ _ _ _ (by omega) hFinalBound parallelogram_identity (eq hMemNormalizerInf ▸ countable_algebraicClosure_rat :) (generator_bound_mono hFirstRelation (by omega)) (generator_bound_mono r1 (by omega))
      (generator_bound_mono r2 (by omega))
  · exact fb
  · exact fr true _ _ _ _ _ (by omega) hFinalBound tr hTransportSpec (generator_bound_mono (boundedBasis_of_definingEquations ((definingEquations_of_boundedBasis hFirstRelation).inf2 (centralizer_bounded_equations it hOneLeZ2)))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (generator_bound_mono (boundedBasis_of_definingEquations ((definingEquations_of_boundedBasis r1).inf2 (orthogonal_bounded_equations s1 (logDeriv2 g r ℚ) fun x hx => boundedInt_iff_entries.2 fun i j =>
        (hx.translateWitt.mul (symplectic_form_int_bounded.mul (boundedInt_single i j))).exists_int_trace_le_card_mul))) (Nat.le_add_left _ _)) (generator_bound_mono r2 (by omega))
end MixedShimura2.ParabolicLieAlgebraBounds
