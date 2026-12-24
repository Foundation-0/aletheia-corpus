/- Reading edition
Combines structural properties, the main reduction, modular realizations, unipotent word
translation and nilpotent exponential estimates to establish the large-entry witness
statement.
-/

import P.PureShimura.P.ParabolicSubspaceFromLargeRootSum
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.IntegralBoundedRelation
open Matrix Finset Instances3 ShiftedBaseIndex
open L (harm ad_mul_vec_antisymm ad_smul killing_symm)
open LinearMap (range)
variable {n n' : ℕ} {L : LieLattice2 n} (L' : LieLattice2 n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (Vec2 n K)} (R : RootDecomposition L T)
  (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : Vec2 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}
variable {L' v R e ψ B S}
variable [CharZero K]
variable (h : FrameworkConditions L' v R e ψ B S)
include h
omit h
set_option maxHeartbeats 600000 in
theorem large_entry_witness_of_inputs [PureShimuraBounds2.T.Sc] (structProps : structureProperties) (hNormSmul : PureShimura2.PadicLevelBounds.T.MainReduction3) (fa : PureShimura2.PadicLevelBounds.T.hasModularRealizations) (un : PureShimura2.PadicLevelBounds.T.UnipotentWordTranslation) (hReduce22 : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) : PureShimura2.PadicLevelBounds.T.largeEntryWitnessStatement := by
  intro n n'
  obtain ⟨c₀, hNormSmul⟩ := hNormSmul n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, hNormSmul⟩ := hNormSmul c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, hReduce22⟩ := hReduce22 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨baseConst, d, ok⟩ := b1 pd.ok.1
  replace ok := ok C₃
  have hbLePowSucc : b ≤ b ^ (C₃ + 1) := le_self_pow₀ baseConst C₃.succ_ne_zero
  have hbPowLeSucc : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ baseConst C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have hOneLeB := baseConst.trans hbLePowSucc
  have hBPowMono : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ hOneLeB
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have hBPowLtS : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ hOneLeB).trans_lt hBPowLtS).le
  obtain ⟨k, kl, gp⟩ := exists_cube_gap (Sum.elim (fun k => digitIndex v (ψ *ᵥ R.z k) / digitIndex v (R.z k)) fun k => digitIndex v (ψ *ᵥ R'.z k) / digitIndex v (R'.z k)) s1
  have hPowLeNu : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := ShiftedBaseIndex.card R; have := ShiftedBaseIndex.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have hsLePow : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace hBPowLtS := hBPowLtS.trans_le hsLePow
  have hBLtS : B < S := (le_self_pow₀ hOneLeB (by omega)).trans_lt hBPowLtS
  have S1 := hOneLeB.trans_lt hBLtS
  have hPdSpec := pd.hOrderAux.1.1
  have G : ∀ T T' (R : RootDecomposition L T) (R' : RootDecomposition L T'), isChartPlace L' R v R' c b e e' ψ → (∀ k, S < digitIndex v (ψ *ᵥ R.z k) / digitIndex v (R.z k) →
      S ^ 3 ≤ digitIndex v (ψ *ᵥ R.z k) / digitIndex v (R.z k)) → FrameworkConditions L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (structProps n n' L L' K T R e e' ψ d (b1 pd.ok.2).2.1 pd.hOrderAux.1 pd.hOrderAux.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.BoundedRepresentation v e φ (b ^ C₃) → R.BoundedRepresentation v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans hbPowLeSucc, fun s t r p q => mono45 (a.2 s t r p q) (by gcongr)⟩
    have := hNormSmul L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨hPdSpec, pd.hOrderAux.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.hOrderAux.1.2.2.1, pd.hOrderAux.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => mono45 (pd.rowSchedule.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => mono30 (pd.rowSchedule.2.2.1 k) hbLePowSucc⟩, ⟨hOneLeB, hBLtS, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (digitIndex_pos (R.consequence_of_common_and_shared k).1)).1 (gp k ((lt_div_iff₀ (digitIndex_pos (R.consequence_of_common_and_shared k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (CellAssignment.nu_le_one_of_isIntegral2 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.hOrderAux.1, pd.hOrderAux.2.2, pd.hOrderAux.2.1⟩, pd.rowSchedule.1, pd.rowSchedule.2.1, pd.rowSchedule.2.2.2.1, pd.rowSchedule.2.2.1, pd.rowSchedule.2.2.2.2.2,
    pd.rowSchedule.2.2.2.2.1⟩ fun k => gp (.inr k)
  have hVecSpec : residualTerm2 L c (corootSum v R ψ S) := CellAssignment.boundedWeights_mono corootSum_bounded (by omega)
  have la := mono45 ((hNormSmul L L' K T T' R R' v b e e' ψ pd).2.2 _ hSumMem14 hVecSpec) hbPowLeSucc
  have la' := mono45 la (le_self_pow₀ hOneLeB (Nat.succ_ne_zero 1))
  replace hReduce22 := (hReduce22 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (hSetCond hPdSpec).2 (monoElt hPdSpec ((hSetCond hPdSpec).1 p) ((hSetCond hPdSpec).1 q))
  have hMemRange := (hSetCond hPdSpec).2 h.alpha_mulVec_fixed
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have hLeInvS : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (hBPowMono (by omega)).trans hBPowLtS.le
  have hUnPos := (un n L K v _ ((b1 ok).2.2 1) _ _ S⁻¹ hVecSpec la' sub hMemRange (by positivity) (r1.le.trans (one_le_pow₀ hOneLeB))).2
  have hUnNeg := (un n L K v _ ((b1 ok).2.2 1) _ _ _ (weightsBounded_neg hVecSpec) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem hMemRange)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} hVecSpec la sub hMemRange (sq_nonneg _) (hLeInvS.trans_lt r1) rfl
  clear hNormSmul un G gp structProps
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (hPowLeNu.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, UniformResiduesBelowDepth L v c (range e.mulVecLin) (corootSum v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → logT v s y → logT v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((mono30 (hUnPos u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((hBPowMono (by omega)).trans hBPowLtS.le))
      (by positivity))).add entryBound_one).mul_vec_eq_of_cm_fixed_torsion t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → logT v s y →
      logT v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ subspaceStabilizer L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ logT v B (u.1 *ᵥ corootSum v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, logT v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ corootSum v R ψ S - a') ⬝ᵥ killingMatrix2 L K *ᵥ y = 0) →
        ∃ u u', UniformResiduesBelowDepth L v c (range e.mulVecLin) (corootSum v R ψ S) S⁻¹ u ∧ UniformResiduesBelowDepth L v c (range e.mulVecLin) (-corootSum v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ corootSum v R ψ S := fun Q a1 a2 a3 hQCond => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.isBoundedApproximation_and_finrank_le a1 a3).1, hQCond⟩
    replace p := residues_mono p hLeInvS
    have p' := (hUnPos u p).2.2.1
    have t : u ∈ subspaceStabilizer L (range e.mulVecLin) := ⟨hReduce22 (hUnPos u p).1, fun y m => (hUnPos u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (hUnPos _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : corootSum v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem hMemRange (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := hUnNeg _ ⟨m', h.boundedCoannihilator d m' fun x o => by
      rw [← killing_invariant t.1, mulVec_sub, mulVec_inv_mulVec2]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (sub8 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, residues_mono p' ?_, by rw [segmentProfile, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, mulVec_inv_mulVec2]⟩
    rw [← pow_mul, ← pow_add]
    exact hBPowMono ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear hUnPos hUnNeg fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.projection_zero_of_neg_eigenvector m)
  refine ⟨corootSum v R ψ S, S⁻¹, ⟨hSumMem14, fun z => ((h.mem_iff_cartan_sum_pos.2 β (h.mem_iff_cartan_sum_pos.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((alpha_corootSum β).symm.trans (by
    rw [z, map_zero]))), h.alpha_mulVec_fixed, hVecSpec, fun σ i _ => is_galois_of_algebraic_alg_closed σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 hsLePow _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ hOneLeB)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (ad_preserves_range_and_parabolic hPdSpec a).2) (fun y m s => h'.low (h'.projection_zero_of_neg_eigenvector m))
      (h'.isBoundedApproximation_and_finrank_le inf_le_left lw).2
    have hMulVecMemRange : u.1 *ᵥ corootSum v R ψ S ∈ range e.mulVecLin := t.2.1 _ hMemRange
    have := h'.htPos2 hMulVecMemRange fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (CellAssignment.mem_G_iff.1 t.1).1.monoElt]
      exact (killing_invariant t.1 _ _).trans ((h.corootSum_killing_invariant m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem hMulVecMemRange this.1) (bounded_sub_sum_projections h'.hNormSmul.2.2.2 hOneLeB (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have hRangeInvariant : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (hSetCond hPdSpec).2 (by
    rw [mulVec_mulVec, CellAssignment.mem_centralizer_singleton_iff2.1 (is.1 m).2, ← mulVec_mulVec, (hSetCond hPdSpec).1 p])
  have hgMemG : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact hRangeInvariant g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (ad_preserves_range_and_parabolic hPdSpec a).2 y a', (CellAssignment.mem_G_iff.1 hgMemG).1.monoElt x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (inv_mulVec_mulVec2 g y ▸ (width_mulVec_bounds one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (inv_mulVec_mulVec2 g)) _).finrank_eq.le
  refine f _ (hRangeInvariant g o _ hMemRange) (width_mulVec_bounds one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [segmentProfile, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, inv_mulVec_mulVec2]
  rw [mulVecLin_apply, sub_dotProduct, killing_invariant hgMemG, ← mulVec_inv_mulVec2 u (g.1 *ᵥ y), killing_invariant t.1, ← segmentProfile, sub_eq_zero]
  exact (h.corootSum_killing_invariant m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨hgMemG, hRangeInvariant g o, hRangeInvariant _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) hgMemG, c u g q.ge, c g u q.le⟩
end PureShimura2.PadicLevelBounds.IntegralBoundedRelation
