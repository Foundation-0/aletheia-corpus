/- Reading edition
Constructs symplectic projections onto complex invariant subspaces and proves that
discreteness of the complementary lattice image yields a common denominator.
-/

import P.Periods.S.SymplecticProjectionsAndThetaZeroSets

namespace PeriodLatticeRealization

open Transcendence.K Matrix Filter Topology

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

theorem IsHolomorphicAtIdentity.eq_zero_on_complex_direction {k : ℝ} {F : V (Fin g) → ℂ} (hF : IsHolomorphicAtIdentity Ω k F) {v w : V (Fin g)}
    (hw : remaining_condition Ω w = Complex.I • remaining_condition Ω v) (zero : ∀ t : ℝ, F (t • v) = 0) (t : ℝ) : F (t • w) = 0 := by
  obtain ⟨f, hf, h⟩ := hF
  have hAnalyticLine : AnalyticOnNhd ℂ (fun z : ℂ => f (z • remaining_condition Ω v)) Set.univ := fun z _ =>
    (hf.comp (differentiable_id.smul_const _)).analyticAt z
  have real : ∀ s : ℝ, f ((s : ℂ) • remaining_condition Ω v) = 0 := fun s => by
    have := zero s
    rw [h, periodMap_smul] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have lim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (f := fun s : ℝ => (s : ℂ))
      fun s hs => by simpa using hs
  have all := hAnalyticLine.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    (lim.frequently (Frequently.of_forall real))
  rw [h, periodMap_smul, hw, smul_smul, congrFun all (t * Complex.I), mul_zero]

private theorem periodMap_re_apply (a : V (Fin g)) (i : Fin g) : (remaining_condition Ω a i).re = (Ω.map Complex.re *ᵥ a.1 + a.2) i := by
  simp [remaining_condition, hcLe2, mulVec, dotProduct]

private theorem im_coords_eq (a : V (Fin g)) (i : Fin g) : (remaining_condition Ω a i).im = (Ω.map Complex.im *ᵥ a.1) i := by
  simp [remaining_condition, hcLe2, mulVec, dotProduct]

private theorem periodMap_I_coordinates {a b : V (Fin g)} (h : remaining_condition Ω b = Complex.I • remaining_condition Ω a) :
    Ω.map Complex.re *ᵥ b.1 + b.2 = -(Ω.map Complex.im *ᵥ a.1) ∧
      Ω.map Complex.im *ᵥ b.1 = Ω.map Complex.re *ᵥ a.1 + a.2 :=
  ⟨funext fun i => by rw [← periodMap_re_apply, h, Pi.neg_apply, ← im_coords_eq]; simp,
    funext fun i => by rw [← im_coords_eq, h, ← periodMap_re_apply]; simp⟩

private theorem sym_I_eq_imaginary_pairings (h : CellAssignment Ω) {a b x y : V (Fin g)} (hb : remaining_condition Ω b = Complex.I • remaining_condition Ω a)
    (hy : remaining_condition Ω y = Complex.I • remaining_condition Ω x) :
    sym b x = b.1 ⬝ᵥ Ω.map Complex.im *ᵥ y.1 + x.1 ⬝ᵥ Ω.map Complex.im *ᵥ a.1 := by
  have s : (Ω.map Complex.re *ᵥ b.1) ⬝ᵥ x.1 = b.1 ⬝ᵥ Ω.map Complex.re *ᵥ x.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq]
  rw [sym, (periodMap_I_coordinates hy).2, eq_sub_of_add_eq' (periodMap_I_coordinates hb).1, sub_dotProduct, neg_dotProduct, s,
    dotProduct_add, dotProduct_comm x.1]
  ring

private theorem sym_I_swap (h : CellAssignment Ω) {a b x y : V (Fin g)} (hb : remaining_condition Ω b = Complex.I • remaining_condition Ω a)
    (hy : remaining_condition Ω y = Complex.I • remaining_condition Ω x) : sym b x = sym y a := by
  have s : ∀ u v : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ v = v ⬝ᵥ Ω.map Complex.im *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq, dotProduct_comm]
  rw [sym_I_eq_imaginary_pairings h hb hy, sym_I_eq_imaginary_pairings h hy hb, s b.1, s x.1]

private theorem eq_zero_of_sym_I_eq_zero (h : CellAssignment Ω) {a b : V (Fin g)} (hb : remaining_condition Ω b = Complex.I • remaining_condition Ω a)
    (zero : sym b a = 0) : a = 0 := by
  have nonneg : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ Ω.map Complex.im *ᵥ u := fun u => h.2.posSemidef.dotProduct_mulVec_nonneg u
  have eq : ∀ u : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ u ≤ 0 → u = 0 := fun u hu =>
    by_contra fun hNonzero => (h.2.dotProduct_mulVec_pos hNonzero).not_ge hu
  rw [sym_I_eq_imaginary_pairings h hb hb] at zero
  have h₁ := eq a.1 (by linarith [nonneg b.1])
  have h₂ := eq b.1 (by linarith [nonneg a.1])
  have h₃ := (periodMap_I_coordinates hb).2
  rw [h₁, h₂, mulVec_zero, mulVec_zero, zero_add] at h₃
  exact Prod.ext h₁ h₃.symm

private def symplecticForm (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ sym sym_add_left3 sym_smul_left2 sym_add_right3 sym_smul_right2

private theorem bilinForm_apply (a b : V (Fin g)) : symplecticForm g a b = sym a b := rfl

theorem exists_symplectic_projection_onto (h : CellAssignment Ω) (W : Submodule ℝ (V (Fin g)))
    (hW : ∀ v ∈ W, ∀ w, remaining_condition Ω w = Complex.I • remaining_condition Ω v → w ∈ W) : ∃ e, IsSymplecticProjection Ω e ∧ ∀ x, e x = x ↔ x ∈ W := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have hRemainingSmulI : ∀ a, remaining_condition Ω (P.symm (Complex.I • P a)) = Complex.I • remaining_condition Ω a := fun a => by
    rw [← hP, P.apply_symm_apply]
  have refl : (symplecticForm g).IsRefl := fun a b hab => by
    rw [bilinForm_apply] at hab ⊢
    rw [sym_swap, hab, neg_zero]
  have hc : IsCompl W ((symplecticForm g).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx =>
        Subtype.ext (eq_zero_of_sym_I_eq_zero h (hRemainingSmulI x) (hx ⟨_, hW x x.2 _ (hRemainingSmulI x)⟩)))
  have hOrthStableI : ∀ y ∈ (symplecticForm g).orthogonal W, P.symm (Complex.I • P y) ∈ (symplecticForm g).orthogonal W :=
    fun y hy w hw => by
      rw [bilinForm_apply, sym_swap, sym_I_swap h (hRemainingSmulI y) (hRemainingSmulI w), neg_eq_zero]
      exact hy _ (hW w hw _ (hRemainingSmulI w))
  obtain ⟨e, left, right⟩ : ∃ e : V (Fin g) →ₗ[ℝ] V (Fin g), (∀ x ∈ W, e x = x) ∧
      ∀ x ∈ (symplecticForm g).orthogonal W, e x = 0 :=
    ⟨W.projection _ hc, fun x => Submodule.projection_apply_of_mem_left hc,
      fun x => Submodule.projection_apply_of_mem_right hc⟩
  have split : ∀ x, ∃ u ∈ W, ∃ v ∈ (symplecticForm g).orthogonal W, u + v = x := fun x =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have mem : ∀ x, e x ∈ W := fun x => by
    obtain ⟨u, hu, v, hWitness, rfl⟩ := split x
    rwa [map_add, left u hu, right v hWitness, add_zero]
  have comm : ∀ z, P (e (P.symm (Complex.I • z))) = Complex.I • P (e (P.symm z)) := fun z => by
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨u, hu, v, hWitness, rfl⟩ := split x
    rw [P.symm_apply_apply, map_add, smul_add, map_add, map_add, map_add e, left u hu, right v hWitness,
      left _ (hW u hu _ (hRemainingSmulI u)), right _ (hOrthStableI v hWitness), add_zero, add_zero, P.apply_symm_apply]
  let L : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    { toFun := fun z => P (e (P.symm z))
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        have parts : ∀ z : Fin g → ℂ, c • z = c.re • z + c.im • Complex.I • z := fun z => by
          conv_lhs => rw [← c.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, parts, parts, ← comm]
        simp }
  refine ⟨e, ⟨⟨LinearMap.toMatrix' L, fun a => ?_⟩, fun a b => ?_, fun a => left _ (mem a)⟩,
    fun x => ⟨fun hx => hx ▸ mem x, left x⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [L]
  · obtain ⟨u, hu, v, hWitness, rfl⟩ := split a
    obtain ⟨u', hu', v', hv', rfl⟩ := split b
    rw [map_add, map_add, left u hu, right v hWitness, left u' hu', right v' hv', add_zero, add_zero, sym_add_left3,
      sym_add_right3, sym_swap u' v, show sym u v' = 0 from hv' u hu, show sym u' v = 0 from hWitness u' hu',
      neg_zero]

theorem IsSymplecticProjection.id_sub (h : IsSymplecticProjection Ω e) : IsSymplecticProjection Ω (LinearMap.id - e) := by
  obtain ⟨A, hA⟩ := h.linear
  refine ⟨⟨1 - A, fun a => ?_⟩, fun a b => ?_, fun a => by simp [h.idempotent]⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg, periodMap_add, periodMap_neg, hA, sub_mulVec,
      one_mulVec, sub_eq_add_neg]
  · have := h.adjoint a b
    rw [← bilinForm_apply, ← bilinForm_apply] at this ⊢
    simp [this]

private theorem localShiftPoint_sub (l l' : (Fin g → ℤ) × (Fin g → ℤ)) : localShiftPoint (l - l') = localShiftPoint l - localShiftPoint l' := by
  ext <;> simp [localShiftPoint]

private theorem exists_nsmul_near_lattice (w : V (Fin g)) {U : Set (V (Fin g))} (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ l, n • w - localShiftPoint l ∈ U := by
  let F : ℕ → (Fin g → ℤ) × (Fin g → ℤ) := fun n => (fun i => ⌊(n • w).1 i⌋, fun i => ⌊(n • w).2 i⌋)
  have hClosedBall : ∀ n, n • w - localShiftPoint (F n) ∈ Metric.closedBall (0 : V (Fin g)) 1 := fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le,
      fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le⟩
  obtain ⟨x, -, φ, hφ, lim⟩ := (isCompact_closedBall (0 : V (Fin g)) 1).tendsto_subseq hClosedBall
  have := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  rw [sub_self] at this
  obtain ⟨k, hk⟩ := (this.eventually_mem hU).exists
  have lt : φ k < φ (k + 1) := hφ k.lt_succ_self
  refine ⟨φ (k + 1) - φ k, Nat.sub_ne_zero_of_lt lt, F (φ (k + 1)) - F (φ k), ?_⟩
  convert hk using 1
  rw [localShiftPoint_sub, sub_nsmul _ lt.le]
  simp only [Function.comp_apply]
  abel

theorem IsSymplecticProjection.exists_denominator_of_discrete (h : IsSymplecticProjection Ω e)
    (discrete : ∀ K, IsCompact K → {y ∈ K | ∃ l, y = localShiftPoint l - e (localShiftPoint l)}.Finite) :
    ∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (localShiftPoint l) = localShiftPoint l' := by
  classical
  obtain ⟨U, hU, fixed⟩ : ∃ U ∈ 𝓝 (0 : V (Fin g)), ∀ w, e w = w → ∀ l, w - localShiftPoint l ∈ U → e (localShiftPoint l) = localShiftPoint l := by
    have fin := (discrete _ (isCompact_closedBall (0 : V (Fin g)) 1)).subset (Set.sdiff_subset (t := {0}))
    have cont : Continuous fun x => e x - x := e.continuous_of_finiteDimensional.sub continuous_id
    refine ⟨_, cont.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, sub_zero] using inter_mem (Metric.closedBall_mem_nhds (0 : V (Fin g)) one_pos)
        (fin.isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl)), fun w hw l hl => ?_⟩
    rw [Set.mem_preimage, map_sub, hw, sub_sub_sub_cancel_left] at hl
    by_contra hNonzero
    exact hl.2 ⟨⟨hl.1, l, rfl⟩, fun k => hNonzero (sub_eq_zero.1 k).symm⟩
  have span : ∀ y, e y ∈ Submodule.span ℝ {x | e x = x ∧ ∃ l, x = localShiftPoint l} := fun y => by
    refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn, l, hl, hl'⟩ := exists_nsmul_near_lattice (e y) (inter_mem hU (Metric.ball_mem_nhds 0 hε))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨(n : ℝ)⁻¹ • localShiftPoint l, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fixed _ (by rw [map_nsmul, h.idempotent]) l hl, l, rfl⟩), ?_⟩
    rw [mem_ball_zero_iff] at hl'
    rw [dist_eq_norm, ← inv_smul_smul₀ (zero_lt_one.trans_le hn').ne' (e y), ← smul_sub, norm_smul,
      Nat.cast_smul_eq_nsmul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using inv_le_one_of_one_le₀ hn')).trans_lt hl'
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent ℝ {x | e x = x ∧ ∃ l, x = localShiftPoint l}
  have small : ∀ᶠ x in 𝓝 (0 : V (Fin g)), ∀ w ∈ b, |symplecticForm g w x| < 1 :=
    (eventually_all_finite li.setFinite).2 fun w _ =>
      (symplecticForm g w).continuous_of_finiteDimensional.abs.continuousAt.eventually_lt continuousAt_const (by simp)
  have hMultiple : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (localShiftPoint l) = localShiftPoint l' := fun l => by
    obtain ⟨n, hn, l', hl, hl'⟩ := exists_nsmul_near_lattice (e (localShiftPoint l)) (inter_mem hU small)
    refine ⟨n, hn, l', sub_eq_zero.1 ?_⟩
    have fix : e (n • e (localShiftPoint l)) = n • e (localShiftPoint l) := by rw [map_nsmul, h.idempotent]
    have fix' : e (n • e (localShiftPoint l) - localShiftPoint l') = n • e (localShiftPoint l) - localShiftPoint l' := by rw [map_sub, fix, fixed _ fix l' hl]
    have zero : ∀ w ∈ Submodule.span ℝ b, symplecticForm g w (n • e (localShiftPoint l) - localShiftPoint l') = 0 := fun w hw => by
      refine Submodule.span_le (p := LinearMap.ker ((symplecticForm g).flip (n • e (localShiftPoint l) - localShiftPoint l'))).2 (fun w hw => ?_) hw
      obtain ⟨hw₁, k, rfl⟩ := hb hw
      have lt := hl' _ hw
      change symplecticForm g (localShiftPoint k) (n • e (localShiftPoint l) - localShiftPoint l') = 0
      rw [map_sub, map_nsmul, bilinForm_apply, bilinForm_apply, ← h.adjoint, hw₁, PiIExponential.sym_latticePoint, PiIExponential.sym_latticePoint,
        nsmul_eq_mul] at lt ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast lt)
    generalize n • e (localShiftPoint l) - localShiftPoint l' = x at fix' zero
    have key := zero _ (hs ▸ span (x.2, -x.1))
    rw [bilinForm_apply, h.adjoint, fix', sym, neg_dotProduct, sub_neg_eq_add] at key
    have p : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
      (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
  choose n hn m hm using hMultiple
  obtain ⟨s, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ s, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (s : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, PiIExponential.latticePoint_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [PiIExponential.latticePoint_zero]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [PiIExponential.latticePoint_add, PiIExponential.latticePoint_add, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [PiIExponential.latticePoint_zsmul, PiIExponential.latticePoint_zsmul, map_smul, smul_comm, hk]⟩

end PeriodLatticeRealization
