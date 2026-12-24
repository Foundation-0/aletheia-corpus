/- Reading edition
Lifts quotient endomorphisms to rational linear maps, tracks integral pairings under the
Galois action, and builds an eightfold retraction of a polarized datum through symplectic
data.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemsViaRetractions

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Jacobian2 Matrix diagonalEqualizer diagonalEqualizer.stepFiber ArithmeticThetaSystem

namespace EightfoldRetraction2

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem eq_two_mul_int_of_ex_eq_one {t : ℚ} (h : ex (t : ℂ) = 1) : ∃ z : ℤ, t = 2 * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (t : ℂ) = 2 * z := mul_left_cancel₀ hπ (by rw [hz]; ring)
  exact_mod_cast this

theorem exists_linear_lift_of_endomorphism {L : AddSubgroup (RatCharSpace (Fin g))} (u : AddMonoid.End (RatCharSpace (Fin g) ⧸ L)) {N : ℕ}
    (N₀ : N ≠ 0) : ∃ y : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g), ∀ x, N • x ∈ intLattice (Fin g) →
      ((y x : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ L) = u x := by
  let e₁ (i : Fin g) : RatCharSpace (Fin g) := (Pi.single i 1, 0)
  let e₂ (i : Fin g) : RatCharSpace (Fin g) := (0, Pi.single i 1)
  choose w₁ hw₁ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₁ i : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ L))
  choose w₂ hw₂ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₂ i : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ L))
  let y : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g) :=
    { toFun := fun x => ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring_nf }
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := RationalLattice.mem_int_lattice_iff.1 hx
  have h₁ (i) : (N : ℚ) * x.1 i = c.1 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hc) i
  have h₂ (i) : (N : ℚ) * x.2 i = c.2 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hc) i
  have hy : y x = ∑ i, c.1 i • w₁ i + ∑ i, c.2 i • w₂ i := by
    change ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i = _
    simp only [h₁, h₂, Int.cast_smul_eq_zsmul]
  have hsum : ∑ i, c.1 i • e₁ i + ∑ i, c.2 i • e₂ i = N • x := by
    rw [hc]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [e₁, e₂, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -zsmul_eq_mul]
  have hx' : x = ∑ i, c.1 i • ((N : ℚ)⁻¹ • e₁ i) + ∑ i, c.2 i • ((N : ℚ)⁻¹ • e₂ i) := calc
    x = (N : ℚ)⁻¹ • (N • x) := by rw [smul_comm]; exact (nsmul_inv_smul N₀ x).symm
    _ = _ := by
      rw [← hsum, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  conv_rhs => rw [hx']
  simp only [hy, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_add, map_sum,
    map_zsmul, hw₁, hw₂]

theorem smul_mem_int_lattice_of_pairs (X : ArithmeticThetaSystem g k Γ) {x : RatCharSpace (Fin g)} (hx : PairsIntegrally X.lattice x) : k • x ∈ intLattice (Fin g) :=
  mem_intLattice_of_ratSymp_int fun l hl => (hx _ (X.exponent l hl)).elim fun z hz => ⟨-z, by
    rw [ratSymp_antisymm2, ratSymp_nsmul_left, ← ratSymp_nsmul_right, hz]
    push_cast
    ring⟩

theorem pairs_integrally_of_action (X : ArithmeticThetaSystem g k Γ) (σ : Γ) {x x' : RatCharSpace (Fin g)} (hx : PairsIntegrally X.lattice x)
    (e : X.action σ (x : RatCharSpace (Fin g) ⧸ X.lattice) = x') : PairsIntegrally X.lattice x' := by
  intro c hc
  have n₀ : k * k ≠ 0 := mul_ne_zero X.ne_zero X.ne_zero
  have m₀ : 2 * (k * k) ≠ 0 := mul_ne_zero two_ne_zero n₀
  have hn : (k * k) • x ∈ X.lattice := by
    rw [mul_smul]
    exact X.exponent _ (smul_mem_int_lattice_of_pairs X hx)
  obtain ⟨b, hb, hb'⟩ := X.exists_labelSymmetry_preimage σ m₀ (((k * k : ℕ) : ℚ)⁻¹ • c)
  have nb : (k * k) • b ∈ X.lattice := hb' _ (by rw [nsmul_inv_smul n₀]; exact hc)
  have cancel (v : RatCharSpace (Fin g)) : ((2 * (k * k) : ℕ) : ℚ)⁻¹ • (2 * (k * k)) • v = v := by
    rw [smul_comm]
    exact nsmul_inv_smul m₀ v
  have ha : HasLabelSymmetry (X.action σ) (2 * (k * k)) ((2 * (k * k)) • x) ((2 * (k * k)) • x') := by
    rw [HasLabelSymmetry, cancel, cancel, e]
  have key := X.galois_exp_symp n₀ (by rw [smul_comm]; exact nsmul_mem hn _) nb ha hb
  obtain ⟨z, hz⟩ := hx _ nb
  have h₂ : hyPolar ((2 * (k * k)) • x) b = 2 * z := by
    rw [ratSymp_nsmul_left, ← hz, ratSymp_nsmul_right]
    push_cast
    ring
  have h₃ : hyPolar ((2 * (k * k)) • x') (((k * k : ℕ) : ℚ)⁻¹ • c) = 2 * hyPolar x' c := by
    have : ((k * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [ratSymp_nsmul_left, ratSymp_smul_right]
    field_simp
    push_cast
    ring
  rw [h₂, h₃, show ex (((2 * z : ℚ)) : ℂ) = 1 by push_cast; exact QuasiPeriodic.ex_intCast z, map_one] at key
  obtain ⟨z', hz'⟩ := eq_two_mul_int_of_ex_eq_one key.symm
  exact ⟨z', by linarith⟩

theorem exists_lattice_preimage_of_action (X : ArithmeticThetaSystem g k Γ) {T : RatCharSpace (EightCopies (Fin g)) ≃ₗ[ℚ] RatCharSpace (EightCopies (Fin g))} {l : ℕ}
    (z : EightfoldSymplecticData X.lattice T l) (σ : Γ) {a : RatCharSpace (EightCopies (Fin g))} (ha : a ∈ intLattice _) : ∃ a' ∈ intLattice _, ∀ i,
      X.action σ (blockProj i (T a) : RatCharSpace (Fin g) ⧸ X.lattice) = (blockProj i (T a') : RatCharSpace (Fin g) ⧸ X.lattice) := by
  have N₀ : l * (k * k) ≠ 0 := mul_ne_zero z.ne (mul_ne_zero X.ne_zero X.ne_zero)
  obtain ⟨y, hy⟩ := exists_linear_lift_of_endomorphism (X.action σ) N₀
  have low (x) (hx : x ∈ X.lattice) : (l * (k * k)) • x ∈ intLattice _ := nsmul_mem (X.le hx) _
  refine ⟨_, z.keep y (fun x hx => ?_) (fun x hx => ?_) a ha, fun i => ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff _).1 ((hy x (low x hx)).trans ?_)
    rw [(QuotientAddGroup.eq_zero_iff _).2 hx, map_zero]
  · refine pairs_integrally_of_action X σ hx (hy x ?_).symm
    rw [show l * (k * k) = (l * k) * k by ring, mul_smul]
    exact nsmul_mem (smul_mem_int_lattice_of_pairs X hx) _
  · rw [T.apply_symm_apply, proj_block_map]
    refine (hy _ ?_).symm
    rw [mul_comm, mul_smul]
    exact nsmul_mem (X.le (z.up a ha i)) _

end EightfoldRetraction2

open EightfoldRetraction2 in
theorem eightfold_retraction_holds : EightfoldRetraction2 := by
  intro g k Γ X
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
  obtain ⟨N, hNMem, hN⟩ := exists_real_period_map_of_rational X.siegelProof (siegel_reindex q w) up (Pi.single i₀ 1)
  obtain ⟨Q, hQMem, hQ⟩ := exists_real_period_map_of_rational (siegel_reindex q w) X.siegelProof down d
  have hN' (a) : N (withTensor a) = withTensor (ψ i₀ a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (withTensor a) = withTensor ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' : Hom X Y := ⟨ψ i₀, N.toLinearMap, hN', hNMem.1, fun a o => low _ fun i => by
    rw [hPhiPsi]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun i => by
      change X.action σ (φ i (ψ i₀ a) : RatCharSpace (Fin g) ⧸ X.lattice) = (φ i (ψ i₀ a') : RatCharSpace (Fin g) ⧸ X.lattice)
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
  refine ⟨Y, ψ', χ, ⟨fun x y => ?_, fun a o => ?_⟩, fun x => ?_⟩
  · refine denseRange_withTensor.induction_on₂ (p := fun x y => sym (N x) (N y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', sym_withTensor, sym_withTensor, ← isometry]
    simp [hPhiPsi, apply_ite, ite_apply, ratSymp_eq_bilinear]
  · have m := retract _ (reindex_rat_mem_lattice q.symm o)
    have e : ∑ j, d j • φ j (ψ i₀ a) = a := by simp [hPhiPsi, d₁, -zsmul_eq_mul]
    rwa [show ∑ j, d j • blockProj j (T (reindexRat q.symm (ψ i₀ a))) = a from e] at m
  · refine denseRange_withTensor.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_
    rw [hN', hQ']
    simp [LinearMap.sum_apply, hPhiPsi, d₁, -zsmul_eq_mul]

end PeriodLatticeRealization.ConcreteEstimates
