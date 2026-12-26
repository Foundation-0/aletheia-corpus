/- Reading edition
Constructs eightfold symplectic lattice data and uses it to obtain a compatible family
with a period-compatible section and retraction detecting the torsion kernel.
-/

import P.AdditionalResults.S.SymplecticLatticeEquivAndRetract

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem exists_eightfold_symplectic_data {L : AddSubgroup (RatCharSpace n)} (h : L ≤ Torsion5.intLattice n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ Torsion5.intLattice n, m • a ∈ L) : ∃ T l, EightfoldSymplecticData L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ Torsion5.intLattice _, ∑ j, c j • blockProj j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_four_matrix_norm_sq_sub_one m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : RatCharSpace (EightCopies n) →ₗ[ℚ] Fin 4 → RatCharSpace n := LinearMap.pi fun i => blockProj (σ (.inl i))
  let q : RatCharSpace (EightCopies n) →ₗ[ℚ] Fin 4 → RatCharSpace n := LinearMap.pi fun i => blockProj (σ (.inr i))
  have all : ∀ {P : RatCharSpace n → Prop} {a : RatCharSpace (EightCopies n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (blockProj i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have hSurj : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨ratCharOfBlocks fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, hyPolar a b = fourPairing (p a) (p b) + fourPairing (q a) (q b) := fun a b => by
    rw [ratSymp_eq_sum_blocks, ← σ.sum_comp, Fintype.sum_sum_type, four_pairing_apply, four_pairing_apply]
    rfl
  let r := q - fourMatrixAction A ∘ₗ p
  let L' : AddSubgroup (RatCharSpace (EightCopies n)) :=
    { carrier := {a | (∀ i, p a i ∈ dualLattice L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ dualLattice L := fun a p b q => ratSymp_integral_of_mem_lattice (h p) (h q)
  have low : ∀ a, (∀ i, blockProj i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (four_matrix_action_mem A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • blockProj i a ∈ Torsion5.intLattice n := fun a x =>
    all (P := fun y => m • y ∈ Torsion5.intLattice n) (fun i => nsmul_dual_mem_lattice k (x.1 i)) fun i => nsmul_dual_mem_lattice k (by
      have := add_mem (le (x.2 i)) (four_matrix_action_mem A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : StableSelfDualLattice (M := ⊥) 1 m L' := ⟨m0, fun a => (eightfold_graph_self_dual h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := hSurj u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_intLattice_iff_blocks.2 fun i => map_nsmul (blockProj i) m a ▸ up a x i, fun g a a' x y => by
      have := mem_intLattice_iff_blocks.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (blockProj i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : ComplexSubfield) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ AlgNumbers)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_standard_lattice_form
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (blockProj i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - fourMatrixAction A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, four_matrix_action_apply]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - fourMatrixAction A _ i = y (_ - fourMatrixAction A _ i)
  rw [map_sub, four_matrix_action_apply, four_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

theorem exists_triangular_factorization (h : TorsionUniformization A X π) (q : n ≃ EightCopies (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → RatCharSpace n →ₗ[ℚ] _) (l : ℕ)
    (ψ : RatCharSpace (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] RatCharSpace (Fin g)), IsLevelStructure X π W φ l ∧ (∀ γ, FixingAutomorphisms A ε γ → HasCompatibleGaloisLift ε π φ γ) ∧ IsPeriodLinear X.Ω W ψ ∧
      IsPeriodLinear W X.Ω χ ∧ (∀ a ∈ Torsion5.intLattice _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ Torsion5.intLattice _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := exists_eightfold_symplectic_data h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, CellAssignment W ∧ IsPeriodLinear W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_real_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_period_transformation (siegel_blockDiagonal fun _ : Fin 8 => X.hFinMod.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (withTensor a) :)⟩
  obtain ⟨P, J, i, s⟩ := exists_period_complex_structure w
  obtain ⟨P', J', i', s'⟩ := exists_period_complex_structure (siegel_blockDiagonal fun _ : Fin 8 => X.hFinMod.sg)
  have li : IsPeriodLinear _ W T.symm.toLinearMap := (s'.ratio_scalar_descends s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.ratio_scalar_descends s').1 lin z a).symm]
    simp
  have rr : ∀ a, reindexRat q.symm (reindexRat q a) = a := reindex_rat_symm_cancel q.symm
  let φ (i : Fin 8) := (blockProj i ∘ₗ T.toLinearMap) ∘ₗ reindexRat q.symm
  have pi : ∀ i a, φ i (reindexRat q (T.symm a)) = blockProj i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ Torsion5.intLattice _ := fun a o => by
    simpa only [reindex_rat_symm_cancel] using reindex_rat_mem_lattice q (z.low (reindexRat q.symm a) o)
  have up : ∀ a ∈ Torsion5.intLattice _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (reindex_rat_mem_lattice q.symm k) i
  have l1 : IsPeriodLinear (W.submatrix q q) W (reindexRat q.symm) := by
    simpa using period_compat_submatrix_equiv q.symm (W.submatrix q q)
  have iso : EquivariantBasisChanges (W.submatrix q q) X.Ω φ l := ⟨fun i => period_compatible_comp l1 (period_compatible_comp lin (period_compatible_proj i)),
    fun a b => ((ratSymp_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans (rat_pairing_reindex q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a, (∑ j, d j • φ j) (reindexRat q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i₀ a))) = a := fun a => by
    simp [pi, proj_inj_eq_single, Pi.single_apply, d₁]
  have hZero : ∀ a ∈ Torsion5.intLattice _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (reindex_rat_mem_lattice q.symm o)
  refine ⟨W.submatrix q q, φ, l, reindexRat q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, siegel_reindex q w, iso, fun x => ⟨_, fun i => pi i (ratCharOfBlocks x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    period_compatible_comp (period_compatible_comp (period_compatible_inj (W := fun _ : Fin 8 => X.Ω) i₀) li) (period_compat_submatrix_equiv q W), ?_, hZero, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ hZero _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨reindexRat q ∘ₗ T.symm.toLinearMap ∘ₗ blockEndomorphism (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ reindexRat q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, proj_block_map]
      rfl
    · have := reindex_rat_mem_lattice q (k N U d u (reindexRat q.symm a) (by rw [← map_nsmul]; exact reindex_rat_mem_lattice q.symm o))
      rwa [map_sub, reindex_rat_symm_cancel] at this
  · obtain ⟨_, _, _, s₁⟩ := exists_period_complex_structure (siegel_reindex q w)
    obtain ⟨_, _, _, s₂⟩ := exists_period_complex_structure X.hFinMod.sg
    exact (s₁.ratio_scalar_descends s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s₁.ratio_scalar_descends s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, proj_inj_eq_single]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem uniformization_of_period_retraction (h : TorsionUniformization A X π) {W : Matrix n n ℂ} (w : CellAssignment W) {ψ : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace n}
    {χ : RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)} (l₁ : IsPeriodLinear X.Ω W ψ) (l₂ : IsPeriodLinear W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ Torsion5.intLattice _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ Torsion5.intLattice _) {U} {t : Fin g → _} {u : _ →+ KernelTestBounds A e} (hu : IsNormalizedExponential (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, hN0, q⟩, p⟩ := h.hAnalytic2
  have o : ⊤ ≤ (u 0).schemeHom ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (Hypotheses.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (ComplexUniformization.reduction_main x).2.2 _ u _ (ComplexUniformization.holomorphic_at_identity_of_exp hu) (differentiableAt_pi.2 fun i =>
      (hu.holomorphic U' (t' i)).2.differentiableAt ((hu.holomorphic U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨P', hP'⟩ := w.exists_differential_equiv_rat
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have hInv : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => denseRange_withTensor.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (localShiftPoint (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', Transcendence.K.remaining_condition]
    congr 1
  have z0 : ∀ b, j (withTensor b) = 0 ↔ ψ b ∈ Torsion5.intLattice _ := fun b => by
    rw [← p, map_eq_zero_iff _ (map_injective_of_field A e rfl), k]
  have o' : ⊤ ≤ (u' 0).schemeHom ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (Hypotheses.dim A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (ComplexUniformization.reduction_main hu).2.2 _ u' _ (ComplexUniformization.holomorphic_at_identity_of_exp x) (differentiableAt_pi.2 fun i =>
      (x.holomorphic U (t i)).2.differentiableAt ((x.holomorphic U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_, fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, hInv, ha, mulVec_mulVec, mul_nonsing_inv _ hN0.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ := RationalLattice.exists_rational_preimage (PiIExponential.isRat_latticePoint (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q, ← p,
      k' b (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ hN0.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_rational_of_nsmul_mem_lattice one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := RationalLattice.exists_rational_preimage (PiIExponential.isRat_latticePoint (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = withTensor (χ b) := P.injective (by rw [hN', ← o, hInv])
    rw [← hN] at o
    exact (z0 _).2 (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨_, (P'.injective o).trans r⟩)

end diagonalEqualizer.stepFiber

end
