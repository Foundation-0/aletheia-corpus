/- Reading edition
Shows that a lattice squeezed between the integral lattice and its multiples admits
eightfold symplectic data and an integer 4×4 matrix describing membership. Uses this to
establish the period lattice statement.
-/

import P.AbelianHeights.T.ThetaHeightReductionStatements

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module
noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace TorsionUniformizationLevel

variable {n : Type} [Fintype n] [DecidableEq n]

theorem exists_symplectic_data_of_finite_index {L : AddSubgroup (RatCharSpace n)} (h : L ≤ Torsion5.intLattice n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ Torsion5.intLattice n, m • a ∈ L) : ∃ T l, EightfoldSymplecticData L T l ∧ ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ a, a ∈ Torsion5.intLattice (EightCopies n) ↔ ∀ i : Fin 4, PairsIntegrally L (blockProj (i.castAdd 4) (T a)) ∧
        blockProj (i.natAdd 4) (T a) - ∑ j, A i j • blockProj (j.castAdd 4) (T a) ∈ L := by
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
    A, fun a => (t₂ a).symm.trans forall_and.symm⟩
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - fourMatrixAction A _ i = y (_ - fourMatrixAction A _ i)
  rw [map_sub, four_matrix_action_apply, four_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

end TorsionUniformizationLevel

theorem period_lattice_symplectic_frame : TorsionUniformizationLevel := by
  intro K M A e ε g X π h
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, a₀, sh⟩ := TorsionUniformizationLevel.exists_symplectic_data_of_finite_index h.ker.1 m0 hm
  let q : Fin (8 * g) ≃ EightCopies (Fin g) := finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨W, w, lin⟩ : ∃ W, CellAssignment W ∧ IsPeriodLinear W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_real_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_period_transformation (siegel_blockDiagonal fun _ : Fin 8 => X.hFinMod.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (withTensor a) :)⟩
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
  have la : ∀ b, b ∈ Torsion5.intLattice _ ↔ reindexRat q.symm b ∈ Torsion5.intLattice _ := fun b =>
    ⟨reindex_rat_mem_lattice q.symm, fun o => by simpa only [reindex_rat_symm_cancel] using reindex_rat_mem_lattice q o⟩
  refine ⟨W.submatrix q q, φ, l, ⟨h, siegel_reindex q w, iso, fun x => ⟨_, fun i => pi i (ratCharOfBlocks x)⟩, low, up⟩,
    fun γ f => ⟨f, ?_⟩, a₀, fun b => (la b).trans (sh _)⟩
  obtain ⟨c, c0, k⟩ := z.lift h f
  refine ⟨c, c0, fun N U d u => ⟨reindexRat q ∘ₗ T.symm.toLinearMap ∘ₗ blockEndomorphism (fun _ : Fin 8 => U) ∘ₗ
    T.toLinearMap ∘ₗ reindexRat q.symm, fun i a => ?_, fun a o => ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, proj_block_map]
    rfl
  · have := reindex_rat_mem_lattice q (k N U d u (reindexRat q.symm a) (by rw [← map_nsmul]; exact reindex_rat_mem_lattice q.symm o))
    rwa [map_sub, reindex_rat_symm_cancel] at this

end ArithmeticCore.AbelianHeights2.Dual
