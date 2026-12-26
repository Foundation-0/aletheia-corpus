/- Reading edition
Defines a shifted chain cost and a local approximation error for exponentially scaled
schemes, proves the error tends to zero, and bounds the chain cost by a scheme defect plus
that error.
-/

module

public import P.Auxiliary.L.LocalEnvelopeTelescopingEstimates
public import P.Auxiliary.C.CompactTransportEntropyBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace IntegerMatrix2
open SubmoduleModel SubmoduleModel.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def rankStructure (x : ρ → PartitionPath CoordSlot) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    PathScheme CoordSlot ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).rescaleTime ξ) fun _ => PartitionPath.zeroPath, extendedShifts n b ξ ϑ⟩

def expNNReal (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem expNNReal_ne_zero (t : ℝ) : expNNReal t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem rel_inf_inf_le {T : Closed2} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.toMeasuredSystem.rel_eq_of_inf_eq ?_) (T.toMeasuredSystem.rel_mono_left inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem rel_joinShiftedUnit_left_eq {T : Closed2} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.joinShiftedUnit φ A) (T.joinShiftedUnit φ B) = T.rel A (T.joinShiftedUnit φ B) := by
  rw [Closed2.joinShiftedUnit, sup_comm]
  exact T.toMeasuredSystem.rel_sup_eq_right_of_le (le_sup_right : _ ≤ B ⊔ _) A
variable {Z : Full2} {x : ρ → PartitionPath CoordSlot} (hx : ∀ j, (x j).IsFinitelyAdapted) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : ColumnChain (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (hTheta13 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem scaledScheme_isStandard (t : ℝ) : (rankStructure x b v (Real.exp t) ϑ).IsStandard PartitionPath.IsFinitelyAdapted := by
  refine ⟨?_, fromCols_one_has_basis_columns v⟩
  rintro (j | i)
  · exact chainClosure_reachable.scale (hx j) (Real.exp_pos t)
  · exact chainClosure_reachable.zero
omit [Fintype ρ] in
include hx in
theorem scaledScheme_filtrations_eq (t : ℝ) :
    (fun i => Z.F ((rankStructure x b v (Real.exp t) ϑ).x i)) = scaledExtendedFiltrations n (fun j => Z.F (x j)) (expNNReal t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.scale_eq_smul chainClosure_reachable Z.model (hx j) (expNNReal_ne_zero t)
  · exact Z.rep.zero
section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)

def shiftedChainCost (D : Z.Local2 ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.placeEmbedding.placeImage (S (i + 1)))
    (D.R.T.joinShiftedUnit ϑ (D.placeEmbedding.placeImage (S i) ⊔ mapVector (fun j => v j i) D.R.T.o))

def localApproxError (D : Z.Local2 ℓ) (x : ρ → PartitionPath CoordSlot) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.truncatedScaledSub (x j) (b j) t) (D.R.T.joinShiftedUnit φ (D.R.upperRay (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_localApproxError_zero (φ : ℝ) : Tendsto (localApproxError D x b φ) atTop (𝓝 0) := by
  unfold localApproxError
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (Closed2.closedInf_antitone_tendsto (fun t => (D.R.T.C Unit).inf_mem base_pow_mem_closed
      (D.R.T.tensorPow_mem _ _ (D.R.mem _ (chainClosure_reachable.scale (hx j) (Real.exp_pos t)))))
      (D.R.antitone_ray_approx chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem tendsto_shiftedChainCost : Tendsto (shiftedChainCost D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.placeEmbedding.placeImage (S (i + 1)))
    (D.placeEmbedding.placeImage (S i) ⊔ mapVector (fun j => v j i) D.R.T.o))) := by
  unfold shiftedChainCost
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (Closed2.tendsto_rel_joinShiftedUnit (D.placeEmbedding.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.placeEmbedding.pure _).1.1
    (mapVector_mem _ base_pow_mem_closed))).congr fun φ => rel_joinShiftedUnit_left_eq φ _ _
include hx h in
theorem rel_inf_unit_low_le_localApproxError (hTheta13 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((columnImageSpan (rankStructure x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.scale2 (-(rankStructure x b v (Real.exp t) ϑ).β i)
        (D.R.U ((rankStructure x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.placeEmbedding.placeImage (S 0)) (fun i : Fin n => mapVector (fun j => v j i) D.R.T.o) ϑ) ≤
        localApproxError D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := base_pow_mem_closed
  set A₁ := columnImageSpan (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.scale2 (Real.exp t * b j) (D.R.U ((x j).rescaleTime (Real.exp t))) with hA₁
  set A₂ := columnImageSpan v fun i : Fin n => D.R.T.scale2 (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.placeEmbedding.placeImage (S 0)) (fun i : Fin n => mapVector (fun j => v j i) D.R.T.o) ϑ
  have hALePow : A₂ ≤ D.R.T.o.pow ρ := le_of_component_bounds fun i => (mapVector_le_pow _ _).trans
    ((Closed2.shift_pow _ ho).symm.le.trans (D.R.T.pow_le_pow_of_le _ (by positivity) _ Closed2.base_pow_mem_closed))
  have hALeL : A₂ ≤ L := le_of_component_bounds fun i => by
    rw [← tensorPow_mapVector _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (columnSpan_fromCols _ _ _).trans ?_
        simp only [hA₁, hA₂, rankStructure, extendedShifts, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.toMeasuredSystem.rel_mono_left (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ hALePow, sup_comm])) _).trans
          (rel_sup_le_add2 _ _ _ _)
    _ = D.R.T.rel (columnImageSpan 1 fun j => D.R.truncatedScaledSub (x j) (b j) t) L := by
        rw [D.R.T.rel_eq_zero_of_le hALeL, add_zero, hA₁, columnSpan_one_inf_pow]
        rfl
    _ ≤ _ := (rel_columnSpan_le_sum _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.toMeasuredSystem.rel_anti_right _ ?_).trans
          ((D.R.T.toMeasuredSystem.rel_map_map _ _ _).trans_le
            (D.R.T.toMeasuredSystem.rel_anti_right _ le_sup_left))
        rw [Closed2.joinShiftedUnit, SubmoduleModel.Sub.map_sup2]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.place_step_eq _ _ (hx j)]
          refine (mapVector_frobeniusLift_le D.placeEmbedding (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.placeEmbedding.placeImage.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            mapVector_le_columnSpan (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [Closed2.pow_unit, Closed2.shift_pow _ ho]
          exact mapVector_le_pow _ _)
include hx h hTheta13 hℓ in
theorem shiftedChainCost_le_gap_add_error (t : ℝ) : shiftedChainCost D v S ϑ ≤
    ENNReal.ofReal (Z.J (rankStructure x b v (Real.exp t) ϑ) - Z.Δ ℓ (rankStructure x b v (Real.exp t) ϑ)) +
      localApproxError D x b (ϑ * (n + 1)) t := by
  have hs : (rankStructure x b v (Real.exp t) ϑ).IsStandard PartitionPath.IsFinitelyAdapted := scaledScheme_isStandard hx t
  obtain ⟨B, hBProp, hB⟩ := exists_tower_bound_with_rel_eq hℓ D hs
  rw [scaledScheme_filtrations_eq hx t] at hBProp
  have hLiftPure : ∀ k, D.R.T.isIntegralSaturated (D.placeEmbedding.placeImage (S k)) := fun k => (D.placeEmbedding.pure _).1
  have hLiftBound : ∀ i : Fin n, mapVector (fun j => v j i) D.R.T.o ≤ D.placeEmbedding.placeImage (S (i + 1)) := fun i => by
    rw [← pow_unit D.R.T.o, ← D.placeEmbedding.lift_top2 Z.rep.mass]
    exact (mapVector_frobeniusLift_le D.placeEmbedding _ _).trans (D.placeEmbedding.placeImage.monotone (h.image_le_of_bound i))
  have hB' : ∀ k ≤ n, D.R.T.scale2 (ϑ * k) (D.placeEmbedding.placeImage (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.pow_le_pow_of_le _ hk₀ _ (hLiftPure k).1).trans (hLiftPure k).2.1)
    have hk₁ := hBProp (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((Closed2.shift_le_shift_iff _ (hLiftPure k).1 (D.placeEmbedding.pure _).1.1).2
      (D.placeEmbedding.placeImage.monotone (h.chain_le_shifted_span (expNNReal_ne_zero t) hTheta13 hk le_rfl))) hk₁
  have hle := sum_rel_le_rel_low hLiftPure (fun i k hik hk => D.placeEmbedding.placeImage.monotone (h.mono hik hk))
    (fun _ => mapVector_mem _ base_pow_mem_closed) hLiftBound hTheta13.le hB'
  exact hle.trans ((D.R.T.toMeasuredSystem.rel_triangle _ _ _).trans
    (add_le_add ((rel_inf_inf_le _ _ _).trans hB.le) (rel_inf_unit_low_le_localApproxError (D := D) hx h hTheta13.le t)))
end Local

include hx h hTheta13 in
theorem exists_transportEntropy_bound (D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ transportPolytope (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FiniteRankModel.size2 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * shiftedChainCost (D ℓ) v S ϑ ≤
        ENNReal.ofReal (transportEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hEventually := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (tendsto_localApproxError_zero (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (hEventually.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (tendsto_dim_step_sub_div_exp (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := rankStructure x b v (Real.exp t) ϑ
  have hs : s.IsStandard PartitionPath.IsFinitelyAdapted := scaledScheme_isStandard hx t
  obtain ⟨sh, w, hSh, hw, hStar⟩ := Z.model.primeDefects.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have hFromCols : ∀ β', integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n (fun j => Z.F (x j)) (expNNReal t))
      (extendedShifts n b (expNNReal t) ϑ) + ∑ i, sh i * (β' i - extendedShifts n b (expNNReal t) ϑ i) ≤
        integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n (fun j => Z.F (x j)) (expNNReal t)) β' := fun β' => by
    have e := hSh β'
    dsimp only at e
    rw [J_eq_integratedStepDimension hs, J_eq_integratedStepDimension (s := s.withShifts β') hs] at e
    rw [← scaledScheme_filtrations_eq hx t]
    exact e
  refine ⟨w, mem_transportPolytope_of_transport hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.left_subgradient_le_shifted_dim (expNNReal_ne_zero t) hTheta13 Z.rep.mass hFromCols j).trans (ht₂ j).le
    · exact (h.right_subgradient_le_dim_increment (expNNReal_ne_zero t) hTheta13 Z.rep.mass hFromCols i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * localApproxError (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.primeDefects.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact shiftedChainCost_le_gap_add_error (D := D ℓ) hx h hTheta13 ℓ.2 t
    _ ≤ ENNReal.ofReal (transportEntropy _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            hStar)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end IntegerMatrix2
end AuxiliaryTheory
