/- Reading edition
Constructs eightfold symplectic data for a sublattice containing a nonzero multiple of the
integral lattice and derives the associated inclusion and retraction maps.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.E.EightfoldSymplecticRetraction

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Jacobian2 Matrix diagonalEqualizer diagonalEqualizer.stepFiber ArithmeticThetaSystem ConcreteEstimates ConcreteEstimates.EightfoldRetraction2

namespace EightfoldRetraction

section
open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Module
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem exists_eightfold_symplectic_retract {L : AddSubgroup (RatCharSpace n)} (h : L ≤ Torsion5.intLattice n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ Torsion5.intLattice n, m • a ∈ L) : ∃ T l, EightfoldSymplecticData L T l ∧
      (∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ Torsion5.intLattice _, ∑ j, c j • blockProj j (T a) ∈ L) ∧
      ∀ (j : Fin 8) (x : RatCharSpace n), T.symm (inj (m := fun _ : Fin 8 => n) j x) ∈ Torsion5.intLattice _ → x ∈ L := by
  classical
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
    ⟨σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩,
    fun j x hx => ?_⟩
  rotate_left
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - fourMatrixAction A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, four_matrix_action_apply]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  · have hL' : inj (m := fun _ : Fin 8 => n) j x ∈ L' := by
      simpa only [T.apply_symm_apply] using (t₂ _).2 hx
    obtain ⟨i | i, rfl⟩ := σ.surjective j
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = Pi.single i x := by
        funext i'
        simp [p, proj_inj_eq_single, Pi.single_apply]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = 0 := by
        funext i'
        simp [q, proj_inj_eq_single]
      have hx : x ∈ dualLattice L := by simpa [hp] using hL'.1 i
      have hA (i') : A i' i • x ∈ L := by
        have := hL'.2 i'
        simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, hp, hq] at this
        rw [Pi.sub_apply, four_matrix_action_apply] at this
        simpa [Pi.single_apply, -zsmul_eq_mul] using this
      have hs : s • x ∈ L := by
        have hs : s = ∑ i', A i' i * A i' i := by
          simpa [Matrix.mul_apply] using (congrFun (congrFun a₂ i) i).symm
        rw [hs, Finset.sum_smul]
        exact sum_mem fun i' _ => by rw [mul_smul]; exact zsmul_mem (hA i') _
      have hm : (m * m) • x ∈ L := by
        rw [mul_smul]
        exact k _ (nsmul_dual_mem_lattice k hx)
      have one : ((m * m : ℕ) : ℤ) - s = 1 := by push_cast; linarith
      have hm' : ((m * m : ℕ) : ℤ) • x ∈ L := by rw [natCast_zsmul]; exact hm
      have := sub_mem hm' hs
      rwa [← sub_smul, one, one_smul] at this
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = 0 := by
        funext i'
        simp [p, proj_inj_eq_single]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = Pi.single i x := by
        funext i'
        simp [q, proj_inj_eq_single, Pi.single_apply]
      have := hL'.2 i
      simpa [r, hp, hq] using this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - fourMatrixAction A _ i = y (_ - fourMatrixAction A _ i)
  rw [map_sub, four_matrix_action_apply, four_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

end

end EightfoldRetraction

open EightfoldRetraction in
theorem exists_eightfold_retraction : eightfoldRetractionExists := by
  intro g k Γ X
  obtain ⟨T, l, z, ⟨i₀, d, d₁, retract⟩, reflect⟩ := exists_eightfold_symplectic_retract X.le X.ne_zero X.exponent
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
  have sum (a) : ∑ i, ψ i (φ i a) = a := by
    have glue : ∑ i, inj (m := fun _ : Fin 8 => Fin g) i (blockProj i (T (reindexRat q.symm a))) = T (reindexRat q.symm a) := by
      refine Prod.ext (funext fun ⟨j, x⟩ => ?_) (funext fun ⟨j, x⟩ => ?_) <;>
        simp [inj, ratCharOfBlocks, blockProj, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply,
          LinearMap.funLeft_apply]
    change ∑ i, reindexRat q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i (blockProj i (T (reindexRat q.symm a))))) = a
    rw [← map_sum, ← map_sum, glue, T.symm_apply_apply, reindex_rat_symm_cancel]
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : RatCharSpace (Fin g) ⧸ X.lattice) = (φ i a' : RatCharSpace (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (ratCharOfBlocks x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := exists_quotient_action_of_family X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (intLattice _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := exists_lattice_preimage_of_action X z σ (reindex_rat_mem_lattice q.symm o)
      refine ⟨reindexRat q a', reindex_rat_mem_lattice q m, fun i => (h i).trans ?_⟩
      change _ = ((blockProj i (T (reindexRat q.symm (reindexRat q a'))) : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ X.lattice)
      rw [show reindexRat q.symm (reindexRat q a') = a' from reindex_rat_symm_cancel q.symm a']
  have hCoordMap (σ) (a a' : RatCharSpace (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : RatCharSpace (Fin g)) = (l • φ i a' : RatCharSpace (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (reindex_rat_mem_lattice q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.comap7 (siegel_reindex q w) down isometry z.ne (fun a o i => z.up _ (reindex_rat_mem_lattice q.symm o) i) σ
    (u := Φ σ) (hCoordMap σ)
  let Y : ArithmeticThetaSystem (8 * g) 1 Γ := ⟨W.submatrix q q, intLattice _, Φ, siegel_reindex q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  choose N hNSpec11 hN using fun i : Fin 8 => exists_real_period_map_of_rational X.siegelProof (siegel_reindex q w) up (Pi.single i 1)
  choose P _ hP using fun i : Fin 8 => exists_real_period_map_of_rational (siegel_reindex q w) X.siegelProof down (Pi.single i 1)
  obtain ⟨Q, hQMem, hQ⟩ := exists_real_period_map_of_rational (siegel_reindex q w) X.siegelProof down d
  have hN' (i a) : N i (withTensor a) = withTensor (ψ i a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hP' (i a) : P i (withTensor a) = withTensor (φ i a) := by
    rw [hP]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (withTensor a) = withTensor ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' (i : Fin 8) : Hom X Y := ⟨ψ i, (N i).toLinearMap, hN' i, (hNSpec11 i).1, fun a o => low _ fun j => by
    rw [hPhiPsi]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun j => by
      change X.action σ (φ j (ψ i a) : RatCharSpace (Fin g) ⧸ X.lattice) = (φ j (ψ i a') : RatCharSpace (Fin g) ⧸ X.lattice)
      rw [hPhiPsi, hPhiPsi]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', hQMem.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (reindex_rat_mem_lattice q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (reindex_rat_mem_lattice q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : RatCharSpace (Fin (8 * g))) : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : RatCharSpace (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, i₀, fun i => ⟨fun x y => ?_, fun a o => ?_⟩, ⟨d, d₁, fun i x => ?_⟩, fun b => ?_, fun b => ?_⟩
  · refine denseRange_withTensor.induction_on₂ (p := fun x y => sym (N i x) (N i y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', sym_withTensor, sym_withTensor, ← isometry]
    simp [hPhiPsi, apply_ite, ite_apply, ratSymp_eq_bilinear]
  · have m := reindex_rat_mem_lattice q.symm o
    change reindexRat q.symm (reindexRat q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i a))) ∈ _ at m
    exact reflect i a (by rwa [show reindexRat q.symm (reindexRat q _) = _ from reindex_rat_symm_cancel q.symm _] at m)
  · refine denseRange_withTensor.induction_on (p := fun x => Q (N i x) = d i • x) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hN', hQ']
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hPhiPsi, smul_ite, smul_zero]
    ext <;> simp [withTensor]
  · exact ⟨fun i => φ i b, (sum b).symm⟩
  · refine ⟨fun i => P i b, denseRange_withTensor.induction_on (p := fun x => x = ∑ i, N i (P i x)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
    simp only [hP', hN']
    conv_lhs => rw [← sum a]
    ext <;> simp [withTensor, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

end PeriodLatticeRealization.UniformExplicitBoundsForm
