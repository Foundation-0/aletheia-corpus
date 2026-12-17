/- Reading edition
Shows Galois compatibility over a smaller field upgrades to the larger field for chosen
local valuations, and begins assembling the component bounds statement from a
residue-power lifting hypothesis.
-/

import P.PureShimura.P.PadicTransferIntertwiningLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial
open L (harm)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)

theorem main_statement_of_component_inputs {D D' : Datum2} {i : Support2 D D'} {c q : ℕ} {s : BoundedReductionData i c q} (τ : SeparationBoundData s) :
    ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).IsProductDecomp ρ → IsRelated2 (s.L ⊓ i.F) ρ (.refl ℂ) → IsRelated2 s.L ρ (.refl ℂ) := by
  intro l m ρ hRho hRhoAux z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ hRho) (map_eq_of_agree_on_entries s.fl.2.2.1 hRhoAux) (map_eq_of_agree_on_entries s.fl.2.2.2.2.1 hRhoAux)
    fun x => ⟨fun h => by simpa [Function.comp_def] using conj_mem_degreeBlock ρ.symm h, conj_mem_degreeBlock ρ⟩
  obtain ⟨j, hjNe⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.mem_roots_map_of_eval_eq_zero.1.inducedMap c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have hStarMem : star z ∈ s.L := (s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.2.2 starRingAut z hz).1
  have re (y) (m : y ∈ s.L) (e : star y = y) : ρ y = y := hRhoAux y ⟨m, s.fl.2.1 y m e⟩
  have h1 := re _ (add_mem hz hStarMem) (by rw [star_add, star_star, add_comm])
  have h2 := re _ (mul_mem (sub_mem hz hStarMem) (mem j)) (by rw [star_mul', st, star_sub, star_star]; ring)
  rw [map_mul, k, mul_left_inj' hjNe, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

theorem component_bounds_assembly (hE : ResiduePowerLifting) : ComponentBoundsAssembly := by
  refine fun c₁ => ⟨3, fun D D' D₁ i c q q₁ s τ b δ w δ₀ coordWeight hc hTorusRefl hRhoInv co l m β hβ => ?_⟩
  have sp := main_statement_of_component_inputs τ l m
  refine ⟨fun ρ d g => sp ρ d fun z m => g z m.2, ?_⟩
  obtain ⟨nd, a0, -⟩ := τ.pl l m
  generalize τ.v l = v at sp
  have T := τ.htPos2.ty
  have M := τ.htPos2.mem
  have K := s.proj2.1
  have hε := K.fa.2.2.1
  have q0 := b.quarterMin.2.1
  have pd := s.pd v.toVal (by
    rw [← Nat.cast_mul, ← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 nd))
  have ev {y} (h : i.e *ᵥ y = y) : s.ε *ᵥ y = y := by rw [← h, mulVec_mulVec, K.fa.2.1]
  have ex : s.ε *ᵥ τ.x = τ.x := M.2.2.2.2.elim (fun h => by
    rw [eq_add_of_sub_eq h]; simp only [mulVec_add, mulVec_sub, mulVec_mulVec, K.fa.2.1, K.mu.2.1]) ev
  obtain ⟨e₁, t⟩ : ∃ e₁, IsCompatibleIdempotent b v e₁ := exists_padic_lift_matrix b b.conj_mul_eq2.2.2.1 b.rat.2.1
  obtain ⟨e, r, he⟩ := exists_padic_lift_matrix b (v := v) (A₀ := i.e * b.J') (by rw [← Matrix.mul_assoc, K.fa.2.1])
    (definedOver_mul (fun x y => (s.fl.2.2.1 x y).2) b.rat.2.1)
  replace he := t.idem_mul_eq_iff.2 he
  replace r : UniformPowerComparison b v e i.e := r
  have hLift {y₀} (p : s.ε *ᵥ y₀ = y₀) (g : ∀ j, y₀ j ∈ s.L) : ∃ y, exceptionRateNNReal b v y = y₀ ∧ e₁ *ᵥ y = y :=
    (exists_padic_lift_vec b p fun ρ d a => funext fun j => sp ρ d (fun z m => a z m.2) _ (g j)).imp fun y h => ⟨h.1, t.idem_mulVec_eq_iff.2 h.2⟩
  have hRangeMem {y} (h : y ∈ Set.range s.R.z) (j) : y j ∈ s.L := by obtain ⟨k, rfl⟩ := h; exact (s.mem_roots_map_of_eval_eq_zero.1.pr k).2.2.2.1 j
  obtain ⟨st, hL⟩ := s.mem_roots_map_of_eval_eq_zero.1.inducedMap c _ M.1 T.isBounded_iff2.1
  obtain ⟨h, h1, h2⟩ := hLift (ev T.mem.1) hL
  obtain ⟨x, x1, hXSpec⟩ := hLift ex (s.mem_roots_map_of_eval_eq_zero.1.inducedMap 2 _ M.2.1 T.isBounded_iff2.2.1).2
  obtain ⟨E, hEFirst, E2⟩ := hLift (ev T.mem.2.1) (hRangeMem M.2.2.1)
  obtain ⟨E', hOtherFirst, hOtherSecond⟩ := hLift (ev T.mem.2.2.1) (hRangeMem M.2.2.2.1)
  obtain ⟨h', H⟩ := lift b (v := v) (s.L ⊓ i.F) (fun σ => ¬ On2 v i.F σ ∧ On2 v (s.L ⊓ i.F) σ) inf_le_right s.fl.2.2.2.1
    (fun _ _ g => and_congr (onOrbit_congr g).not (onOrbit_congr fun z m => g z m.2)) (fun _ _ d => and_congr (onOrbit_trans_compatible_iff d).not (onOrbit_trans_compatible_iff d))
    (fun _ => And.right) (ev T.mem.1) fun ρ d a => funext fun j => sp ρ d a _ (hL j)
  have j' : HasBoundedDuplicationModel b v h' τ.h (s.L ⊓ i.F) := fun σ => (em _).symm.imp (H σ).2 fun a =>
    a.2.imp fun ρ p => ⟨p.1, p.2, (H σ).1 a ρ p.1 p.2⟩
  have j : HasBoundedDuplicationModel b v h τ.h (s.L ⊓ i.F) := h1 ▸ t.powAct h2 inf_le_right
  have Y := t.hasActiveRole hε (c' := c₁) (h := h) (x := x) (E := E) (E' := E') (by rwa [h1, x1, hEFirst, hOtherFirst]) (by omega) r K.fa.2.1 he h2 hXSpec E2 hOtherSecond
  obtain ⟨t₀, t1, t2, hT0Spec⟩ := tor Y.isBounded_iff2.2.1 (pow_ne_zero (τ.a l) (Nat.cast_ne_zero.2 l.2.ne_zero : ((l.1 : ℕ) : ℚ_[l]) ≠ 0))
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have hOneLePow : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ l1
  have hLeBeta {z : ℝ} (h : z ≤ l.1 ^ q₁.factorization l * (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l)) : z ≤ l.1 ^ β := by
    rw [← pow_add, ← pow_add] at h; exact h.trans (pow_le_pow_right₀ l1 (by omega))
  have hNuInvLe : (v.ν q)⁻¹ ≤ l.1 ^ q₁.factorization l := by
    rw [← map_natCast v.κ, v.nm, ← hPolar q0, ← Int.cast_natCast q]
    exact (norm_intCast_pos_and_inv_le (Int.natCast_dvd_natCast.2 ((mul_assoc q _ _ ▸ dvd_mul_right q _).trans coordWeight)) q0).2
  have hValBound {a c'} (p : a ∈ degreeBlock i.𝔱) (z : residualTerm2 D.L c' a) : logT v.toVal (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l) a := fun k =>
    (bound_sq_of_mem_torus s.R pd.ok.1 pd.rowSchedule.2.2.1 p z k).trans (mul_self_le_mul_self (inv_nonneg.2 (v.ν.nonneg _)) hNuInvLe)
  have hValJ : RationalPeriodMap v.toVal (l.1 ^ q₁.factorization l) b.J' := matBound_of_denominator_conj v q0 b.rat.2.2.2.1 (.refl ℂ)
  have hTSpec := t.idem_mul_eq_iff.2 t.2
  have hDeltaMem : shiftedCoordEval l δ ∈ G D₁.L ℚ_[l] := map_mem_lieGroup2 _ hRhoInv.1
  have hWMem : shiftedCoordEval l w ∈ G D₁.L ℚ_[l] := map_mem_lieGroup2 _ hTorusRefl.1
  have u0 : s.u ≠ 0 := left_ne_zero_of_mul_eq_one s.un.2.1
  obtain ⟨P, hP⟩ := lagrangeInterpolant T.isBounded_iff2.1 co (injOn_zpow u0 s.un.2.2.2) Int.cast
  obtain ⟨Q, hQ⟩ := lagrangeInterpolant T.isBounded_iff2.1 (fun _ _ => mem_weightSpace_iff2.1) Int.cast_injective.injOn (s.u ^ ·)
  have fx' {y} (p : HasBoundedDuplicationModel b v y τ.h (s.L ⊓ i.F)) {k} (g : k ∈ G D₁.L ℚ_[l]) (c : k ∈ genericFiberMap {(shiftedCoordEval l δ).1}) : k ∈ vecStabilizer y :=
    mem_stabilizer_iff3.2 (p.perm_apply_eq_of_fixes_torsion T.mem.2.2.2.2.1 (fun x y => ⟨mul_mem (hL x) (hL y), s.fl.2.1 _ (mul_mem (hL x) (hL y)) (by
      rw [star_mul', show star (τ.h x) = -τ.h x from congrFun st x, show star (τ.h y) = -τ.h y from congrFun st y, neg_mul_neg])⟩) hRhoInv
      (exists_scaled_trace_projection T.isBounded_iff2.1 fun i _ y m => (hP i y m).trans (mem_weightSpace_iff2.1 m).symm) g (mem_centralizer_singleton_iff2.1 c))
  refine ⟨t₀, ⟨e₁, e, h, h', x, E, E', t₀, ⟨⟨by have := pd.ok.1.1; omega, ?_⟩, a0⟩, ⟨Y, j'.isBounded_iff2 hε (boundedWeights_mono T.isBounded_iff2.1 (by omega))⟩,
    ⟨fun y p k => hLeBeta ?_, fun x y => hLeBeta (t.entryBound_of_projected he (by positivity) ?_ x y), fun x y => hLeBeta (t.entryBound_of_projected hTSpec (by positivity) ?_ x y), ?_⟩,
    ⟨t.dist_sq_le_of_segment hε, hTSpec, he, hXSpec, (t.idem_mulVec_eq_of_proj_eq (y := 0) (((H (.refl ℂ)).2 fun a => a.1 ⟨_, compatible_refl2, agree_refl⟩).trans transfer_zero2.symm)).trans (mulVec_zero _)⟩,
    ⟨⟨t1, mem_centralizer_iff7.2 ?_⟩, fun _ => rfl, fun i y p => by rw [t2 i y p, _root_.zpow_mul, zpow_natCast]⟩,
    hWMem, t.eq_of_intertwines_on_fixed (by rw [← mul_assoc, (mem_G_iff.1 hWMem).2 _ (t.dist_sq_le_of_segment hε), mul_assoc, he]) he ((intertwines_of_upper hTorusRefl).mul r) r K.ww.2.1, fun k g =>
      ⟨fun o f => mem_centralizer_singleton_iff2.2 (t.lift_commutes_of_fixes hε hRhoInv (P := Q) (h1 ▸ exists_scaled_trace_projection T.isBounded_iff2.1 fun i _ y m => (hQ i y m).trans (co i y m).symm) g o (mem_stabilizer_iff3.1 f)),
        fun c => ⟨fx' j g c, fx' j' g c⟩, fun _ c => ?_⟩⟩, rfl, ⟨t.1, r, h1, x1⟩, fun σ n =>
    ⟨t.2 σ n, fun a => (H σ).1 ⟨n, _, compatible_refl2, fun z m => a z m.1⟩ _ compatible_refl2 fun z m => a z m.1, j' σ⟩⟩
  · obtain ⟨p, p'⟩ := norm_intCast_pos_and_inv_le (l := l) (a := (2 * c₁).factorial * (killingMatrix2 D₁.L ℤ).det) (Int.natAbs_dvd_natAbs.1 (by
      rw [Int.natAbs_mul]; exact (mul_assoc q _ _ ▸ dvd_mul_left _ q).trans coordWeight)) q0
    rw [hPolar q0] at p'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at p p'
    exact (inv_le_iff_one_le_mul₀ p).1 (p'.trans (pow_le_pow_right₀ l1 (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with rfl | rfl | rfl
    exacts [j.affineLineGrading (by positivity) (hValBound M.1 T.isBounded_iff2.1) k, j'.affineLineGrading (by positivity) (hValBound M.1 T.isBounded_iff2.1) k,
      (t.powAct hXSpec le_rfl).affineLineGrading (by positivity) (x1 ▸ hValBound M.2.1 T.isBounded_iff2.2.1) k]
  · rw [r]; exact RationalPeriodMap.mul (fun x y => (pd.rowSchedule.1 x y).trans hNuInvLe) hValJ (by positivity) (by positivity)
  · rw [t.1]; exact fun x y => (hValJ x y).trans (le_mul_of_one_le_left (by positivity) hOneLePow)
  · rw [inv_mul_cancel]
    exact ⟨fun x y => (entryBound_one x y).trans (one_le_pow₀ l1), fun x y => (entryBound_one x y).trans (one_le_pow₀ l1)⟩
  · rintro _ (rfl | rfl) <;> apply hT0Spec
    · rw [(mem_G_iff.1 hDeltaMem).1, t.perm_apply_eq_of_fixes_torsion hε hDeltaMem (intertwines_of_upper hRhoInv) hXSpec (by rw [x1, co 0 _ T.isBounded_iff2.2.2.1, zpow_zero, one_smul])]
    · rw [(mem_G_iff.1 hWMem).1, t.perm_apply_eq_of_fixes_torsion hε hWMem (intertwines_of_upper hTorusRefl) hXSpec (by rw [x1, mem_stabilizer_iff3.1 (K.ww.2.2.1 _ M.2.1)])]
  · obtain ⟨k₀, g₀, a1, a2⟩ := (hE _ _ _ _ _ b hε).2.2 (.refl ℂ) _ (map_mem_lieGroup2 v.κ g)
    replace a1 : UniformPowerComparison b v k.1 k₀.1 := a1
    have := (K.ww.2.2.2.2.2.2.2 k₀ g₀).2 _ T.mem.2.2.2.2.1 T.mem.1 ⟨mem_centralizer_singleton_iff2.2 (comm_of_idempotent_split ((mem_G_iff.1 g₀).2 _ hε)
      ((mem_G_iff.1 K.ww.1).2 _ hε) a2 (.inr (((intertwines_of_upper hTorusRefl).mul a1).wittVariables (mem_centralizer_singleton_iff2.1 c.1 ▸ a1.mul (intertwines_of_upper hTorusRefl))))),
      mem_stabilizer_iff3.2 (by rw [← h1, ← a1.mul_vec_eq_of_cm_fixed_torsion, mem_stabilizer_iff3.1 c.2])⟩
    exact mem_centralizer_singleton_iff2.2 (t.eq_of_intertwines_on_fixed (by rw [← mul_assoc, he]) (by rw [← mul_assoc, (mem_G_iff.1 g).2 _ (t.dist_sq_le_of_segment hε), mul_assoc, he]) (r.mul a1)
      (a1.mul r) (mem_centralizer_singleton_iff2.1 this))
end PureShimura2.PadicLevelBounds.CellAssignment
