/- Reading edition
Constructs arithmetic theta systems from compatible symplectic families, transfers torsion
fixation, and uses a retraction to obtain theta norm control.
-/

import P.Periods.I.InertiaAndThetaRatioNormControl
import P.Periods.T.ThetaSystemTransportAlongIsometries
import P.AdditionalResults.E.EightfoldUniformizationWithRetraction

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Jacobian2 Matrix diagonalEqualizer diagonalEqualizer.stepFiber

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem exists_real_period_map_of_rational (hPos22 : CellAssignment Ω) (hW : CellAssignment W) {φ : ι → RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h)}
    (linear : ∀ i, IsPeriodLinear Ω W (φ i)) (d : ι → ℤ) : ∃ T : V (Fin g) →L[ℝ] V (Fin h),
      IsRationalPeriodMap Ω W T.toLinearMap ∧ ∀ a, T (withTensor a) = withTensor (∑ i, d i • φ i a) := by
  obtain ⟨T, hT⟩ := exists_continuous_real_extension (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ := And.intro (exists_period_complex_structure hPos22) (exists_period_complex_structure hW)
  obtain ⟨M, hM⟩ := (s.ratio_scalar_descends t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s.ratio_scalar_descends t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => denseRange_withTensor.induction_on (p := fun x => remaining_condition W (T x) = M *ᵥ remaining_condition Ω x) x
    (isClosed_eq (by unfold remaining_condition hcLe2; fun_prop) (by unfold remaining_condition hcLe2; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem ArithmeticThetaSystem.exists_pullback_theta_system (X : ArithmeticThetaSystem g k Γ) (hW : CellAssignment W) {φ : ι → RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin g)}
    (linear : ∀ i, IsPeriodLinear W X.Ω (φ i)) (isometry : ∀ a b, ∑ i, hyPolar (φ i a) (φ i b) = hyPolar a b)
    (jet_block_map_eq_top : ∀ x : ι → RatCharSpace (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a, (∀ i, φ i a ∈ X.lattice) → a ∈ intLattice _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ intLattice _, ∀ i, l • φ i a ∈ X.lattice) : ∃ Y : ArithmeticThetaSystem h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (jet_block_map_eq_top x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ := exists_quotient_action_of_family X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) := X.comap7 hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i => map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem theta_norm_control_via_retract (hr : 2 ≤ r) : ExistsIntegralThetaEmbedding r := fun K _ e g k X p _ ι nd hCond cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := exists_eightfold_symplectic_data X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ EightCopies (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := siegel_blockDiagonal fun _ : Fin 8 => X.siegelProof
  obtain ⟨W, w, lin⟩ : ∃ W, CellAssignment W ∧ IsPeriodLinear W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_real_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_period_transformation block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (withTensor a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (exists_period_complex_structure w) (exists_period_complex_structure block)
  have back : IsPeriodLinear _ W T.symm.toLinearMap := (s'.ratio_scalar_descends s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.ratio_scalar_descends s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (blockProj i ∘ₗ T.toLinearMap) ∘ₗ reindexRat q.symm
  let ψ (i : Fin 8) := reindexRat q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (reindexRat q (T.symm a)) = blockProj i a :=
    congrArg (blockProj i) ((congrArg T (reindex_rat_symm_cancel q.symm _)).trans (T.apply_symm_apply a))
  have hPhiPsi (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ intLattice _ := by
    simpa only [reindex_rat_symm_cancel] using reindex_rat_mem_lattice q (z.low (reindexRat q.symm a) o)
  have isometry (a b) : ∑ i, hyPolar (φ i a) (φ i b) = hyPolar a b :=
    ((ratSymp_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans (rat_pairing_reindex q.symm a b)
  have reindex : IsPeriodLinear (W.submatrix q q) W (reindexRat q.symm) := by simpa using period_compat_submatrix_equiv q.symm (W.submatrix q q)
  have down (i) : IsPeriodLinear _ _ (φ i) := period_compatible_comp reindex (period_compatible_comp lin (period_compatible_proj i))
  have up (i) : IsPeriodLinear _ _ (ψ i) := period_compatible_comp (period_compatible_comp (period_compatible_inj (W := fun _ : Fin 8 => X.Ω) i) back) (period_compat_submatrix_equiv q W)
  obtain ⟨Y, hY, fix⟩ := X.exists_pullback_theta_system (siegel_reindex q w) down isometry (fun x => ⟨_, fun i => pi i (ratCharOfBlocks x)⟩) low z.ne
    fun a o i => z.up _ (reindex_rat_mem_lattice q.symm o) i
  obtain ⟨κ, bal⟩ := theta_ratio_norm_control hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (hCond σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, hNMem, hN⟩ := exists_real_period_map_of_rational X.siegelProof (siegel_reindex q w) up (Pi.single i₀ 1)
  obtain ⟨Q', hQMem, hQ'⟩ := exists_real_period_map_of_rational X.siegelProof (siegel_reindex q w) up d
  obtain ⟨Q, hQMem2, hQ⟩ := exists_real_period_map_of_rational (siegel_reindex q w) X.siegelProof down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by simp [hPhiPsi, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨siegel_reindex q w, ⟨hNMem, hQMem, hQMem2⟩,
    fun x => denseRange_withTensor.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ RationalLattice.mem_lattice_iff_eq_shift_point.1 (low _ fun i => part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (reindex_rat_mem_lattice q.symm
      (ofIntPair_mem_intLattice m)), withTensor_ofIntPair m ▸ hQ _⟩, one_ne_zero,
    denseRange_withTensor.induction_on₂ (p := fun x y => sym (N x) (N y) = (1 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a b => ?_,
    fun x y => (denseRange_withTensor.prodMap denseRange_withTensor).induction_on (p := fun x : _ × _ => sym (Q' x.1) x.2 =
      (1 : ℕ) * sym x.1 (Q x.2)) (x, y) (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a => ?_,
    fun x => denseRange_withTensor.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, hPhiPsi, Pi.single_apply, d₁]
  · simp only [hN, sym_withTensor, ← isometry, part]
    simp [Pi.single_apply, ratSymp_eq_bilinear, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', sym_withTensor, ← isometry, part]
    simp [ratSymp_eq_bilinear, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← withTensor_nsmul2]
    rw [← natCast_zsmul]
    simp

end PeriodLatticeRealization
