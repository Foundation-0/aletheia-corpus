/- Reading edition
Combines the trace projection bound, a transcendence variation input, a product formula
bound and structural properties to establish the integral matrix entry bound statement.
-/

import P.PureShimura.A.ArchimedeanTraceBoundPieces
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.Instances3
open Matrix NumberField Finset
open Module (finrank)
open L (harm twistMatrix killing_matrix_transpose ad_complexify ad_neg)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)
section
variable {n m : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 m} {ι κ μ : Type} {F : ComplexSubfield}
end
section
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} (κ : LiftedCellData τ c₁ C C' q₁)
end
theorem integral_entry_bound_holds [PureShimuraBounds2.T.Sc] (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (traceProjectionBound_of_inputs : PureShimura2.PadicLevelBounds.T.TraceProjectionValuationBound) (arithmetic_action_preserves_curve : transcendentalRatioDiscVariation) (rational_norm_bound_holds : productFormulaBound) (hFinal45 : structureProperties) : PureShimura2.PadicLevelBounds.T.BlockAnnihilationCriterion := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := traceProjectionBound_of_inputs c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta hTa hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta hTa
  have mem_roots_map_of_eval_eq_zero := s.mem_roots_map_of_eval_eq_zero.2.1
  have jp := embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (patchState hFinal45 τ (mul25 (mul25 κ.b.rat.2.1 (entriesInField_ratCast (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, compl_proj_fixes_torus s.R' hy, zero_mulVec] using this
  have ar := fun σ => norm_conj_residue_le_and_zero_imp κ arithmetic_action_preserves_curve (a * a'⁻¹) (mul_mem ta.1 (inv_mem hTa.1)).1.1.1 σ j
  by_contra ne
  have x0 : residue_partition_sum_mem κ j (a * a'⁻¹) ≠ 0 := fun z => ne (ext_of_mulVec2 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * hMem8 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, proj_mul_central_mul_proj s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, compl_proj_fixes_torus s.R' (mulVec_mem_toral_of_mem_center s.R' jp.e (compl_proj_mulVec_mem_torus s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.quarterMin.2.1
  have p0 := ta.2.1
  have := s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.1
  have := mem_roots_map_of_eval_eq_zero.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have hRationalPi : ∀ j, entriesInField (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((mem_roots_map_of_eval_eq_zero.pr j).2.2.1 p r))
  have hRationalJ : entriesInField (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have hRationalJPrime : entriesInField (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = residue_partition_sum_mem κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    mul25 (mul25 (mul25 (mul25 (mul25 (mul25 (mul25 (hRationalPi j) hRationalJPrime) (entriesInField_ratCast _)) hRationalJ) (entriesInField_one_sub_sum hRationalPi)) hRationalJPrime) (entriesInField_ratCast _)) hRationalJ p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have hSigmaXi : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (residue_partition_sum_mem κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have hOneLeSum : 1 ≤ q₁ + q₂ + H := by omega
  have := rational_norm_bound_holds _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right hOneLeSum (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.mem_roots_map_of_eval_eq_zero.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := exists_ringEquiv_extend_embedding _ φ
    have := (ar σ).1.trans hH
    simp only [← e, hSigmaXi, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : pairConsistencyIndicator, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (main_statement_of_inputs4 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, hReflBounds]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, hPlaceProp, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (one_le_prime l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.mem_roots_map_of_eval_eq_zero.2.2
    refine prod_embeddings_le_inv _ _ s.mem_roots_map_of_eval_eq_zero.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (residue_partition_sum_mem κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [hSigmaXi, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, secondSeq⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (secondSeq fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := exists_ringEquiv_extend_embedding _ φ
    have hNuPos : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := hNuPos _ q0
    have secondSeq := hNuPos _ p0
    have hValPr := fun j => bounded_map_of_scaled_integral σ main_statement_of_inputs4 (τ.v l).toVal (mem_roots_map_of_eval_eq_zero.pr j).2.1 κ.num.1 q0
    have hValNum := bounded_map_of_scaled_integral σ main_statement_of_inputs4 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have hValRat := bounded_map_of_scaled_integral σ main_statement_of_inputs4 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have hInvBound := one_sub_sum_bounded ((one_le_inv₀ u₁).2 (n1 _)) hValPr
    have G : ∀ a a', κ.HasLocalCellControl q₂ a → κ.HasLocalCellControl q₂ a' → RationalPeriodMap (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (hMem8 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← map_reindex_conj_eq_complexMatrix (τ.v l), map_mul, map_inv, valuation_natCast_eq_padicNorm]
        exact bounded_map_padic_embedding _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := trace_val_le_of_entries ((((((((hValPr j).mul hValRat (by positivity) (by positivity)).mul (G a a' ta hTa) (by positivity) (by positivity)).mul hValNum
      (by positivity) (by positivity)).mul hInvBound (by positivity) (by positivity)).mul hValRat (by positivity) (by positivity)).mul
      (G a' a hTa ta) (by positivity) (by positivity)).mul hValNum (by positivity) (by positivity)) (by positivity)
    rw [← e, hSigmaXi, mul_right_comm, map_mul, map_mul, residue_partition_sum_mem, map_trace2, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [map_mul8, complexMatrix_map_ringEquiv2, map_sub4, map_one10, left_auxiliary_condition_proof, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end PureShimura2.PadicLevelBounds.Instances3
