/- Reading edition
Proves closure properties for coefficient spaces, transfers box conditions through powers
and scaling, and assembles an expansion supported on prescribed parity classes.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
import P.AdditionalResults.L.LowestWeightPowerSeriesTerms

set_option autoImplicit false
namespace UniformBounds2.CoefficientSpaceBoxes
open MvPowerSeries Set
section
variable {k F K σ ι : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Fintype ι] (τ : F →ₐ[k] MvPowerSeries σ F) {U U' W : Set K} {s s' : MvPowerSeries σ K}
theorem filteredWindow_mem (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : filteredWindow τ u c ∈ filteredSeriesSet τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem co (u : ι → K) (c : ι → F) (α : σ →₀ ℕ) : coeff α (filteredWindow τ u c) = ∑ i, u i * algebraMap F K (coeff α (τ (c i))) := by
  simp only [filteredWindow, map_sum, coeff_C_mul, coeff_map]
theorem constant_mem_coefficient_space {u : K} (h : u ∈ U) : C u ∈ filteredSeriesSet τ U := by
  have := filteredWindow_mem τ (fun _ : Unit => u) (fun _ => 1) fun _ => h
  rwa [filteredWindow, Fintype.sum_unique, map_one, map_one, mul_one] at this
variable {τ}
theorem mul_mem_coefficient_space (a : s ∈ filteredSeriesSet τ U) (b : s' ∈ filteredSeriesSet τ U') (h : ∀ u ∈ U, ∀ u' ∈ U', u * u' ∈ W) : s * s' ∈ filteredSeriesSet τ W := by
  obtain ⟨n, u, c, p, rfl⟩ := a
  obtain ⟨n', u', c', q, rfl⟩ := b
  refine (congrArg (· ∈ filteredSeriesSet τ W) ?_).mp (filteredWindow_mem τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun i => h _ (p ⟨_, rfl⟩) _ (q ⟨_, rfl⟩))
  simp only [filteredWindow, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
end

variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {U : Submodule k K} {N : ℕ}
theorem box_of_ne_bot (n : U ≠ ⊥) : Box k k (U : Set K) N := by
  obtain ⟨u, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have l : IsUniqueMinWeightCoeff (Empty.elim : Empty → ℕ) (C u) 0 := lowest_weight_term_C n
  exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Algebra.ofId k _, Empty.elim, 0, ⟨⟨empty_isTranscendenceBasis_and_fg.2, empty_isTranscendenceBasis_and_fg.1, fun i => i.elim⟩, constantCoeff_algebra_ofId, fun _ i => i.elim⟩, fun i => i.elim,
    C u, constant_mem_coefficient_space _ m, l⟩
theorem box_pow [CharZero K] (b : Box k F (U : Set K) N) (j N' : ℕ) (h : N' ≤ j * N) : Box k F ((U ^ j :) : Set K) N' := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : IsUniqueMinWeightCoeff ω s γ := l
  obtain ⟨δ, d1, d2⟩ := exists_uniform_le_smul (fun i => (w i).2) h
  have a : ∀ j, ∃ s ∈ filteredSeriesSet τ ((U ^ j :) : Set K), IsUniqueMinWeightCoeff ω s (j • γ) := fun j => by
    induction j with
    | zero => rw [zero_nsmul]; exact ⟨C 1, constant_mem_coefficient_space τ (Submodule.one_le.1 (pow_zero U).ge), lowest_weight_term_C one_ne_zero⟩
    | succ j ih =>
      obtain ⟨s', m', l'⟩ := ih
      rw [succ_nsmul, pow_succ]
      exact ⟨s' * s, mul_mem_coefficient_space m' m fun _ a _ b => Submodule.mul_mem_mul a b, l'.mul l⟩
  obtain ⟨s', m', l'⟩ := low (S := filteredSeriesSet τ ((U ^ j :) : Set K)) (by
    rintro _ ⟨n, u, c, p, rfl⟩ i
    refine ⟨filteredWindow τ u fun a => D i (c a), ⟨n, u, fun a => D i (c a), p, rfl⟩, fun α => ?_⟩
    rw [co, co, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [T.shiftDerivation, map_mul, map_add, map_natCast, map_one, mul_left_comm]) d2 (a j)
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, δ, T, fun i => ⟨(w i).1, d1 i⟩, s', m', l'⟩
theorem box_of_mul (b : Box k F (U : Set K) N) (c : K) (n : c ≠ 0) (U' : Set K) (h : ∀ u ∈ U, c * u ∈ U') : Box k F U' N := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  have l' := (lowest_weight_term_C (ω := ω) n).mul (s' := s) (γ' := γ) l
  rw [zero_add] at l'
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, γ, T, w, C c * s, mul_mem_coefficient_space (constant_mem_coefficient_space τ (mem_singleton c)) m fun _ e u q => by rw [mem_singleton_iff.1 e]; exact h u q, l'⟩

theorem sum_option_split (hFrameCoords : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (hTaylorExpansion : UniformBounds2.TaylorExpansionProperties) : UniformBounds2.BoxStabilityProperties := by
  intro k F K _ _ _ _ _ _ _ _ U N
  have := charZero_of_algebra k K
  refine ⟨box_of_ne_bot, fun b => ⟨box_pow b, box_of_mul b, ?_⟩⟩
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : IsUniqueMinWeightCoeff ω s γ := l
  rintro F' _ _ _ _ _ _ U' ⟨σ', _, _, t', D', τ', ω', γ', T', w', _, ⟨n', u', c', p', rfl⟩, l'⟩
  obtain ⟨M, hM⟩ := exists_gt (Finsupp.weight ω' γ')
  have M0 : 0 < M := (Nat.zero_le _).trans_lt hM
  replace l' : IsUniqueMinWeightCoeff ω' (filteredWindow τ' u' c') γ' := l'
  obtain ⟨n, u, c, p, rfl⟩ := m
  have := charZero_of_algebra k F'
  have fg : FinitelyGeneratedExtension k F' := FinitelyGeneratedExtension.trans T.fg T'.fg
  obtain ⟨E, hESupp, -⟩ := (hFrameCoords k F' fg (σ ⊕ σ') _ (isTranscendenceBasis_sum_elim T.tb T'.tb)).1
  obtain ⟨θ, Θ⟩ := (hTaylorExpansion.1 k F' fg _ _ E hESupp).1
  have r := (rel k F F' _ σ' _ E D' .inr hESupp T'.tohFLe3 (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])).1
  have e1 := coeff_embDomain_taylor .inl (algebraMap F F') (τ := τ) (τ' := θ) (D := fun i => D i) (D' := fun i => E i) T.const Θ.const T.shiftDerivation Θ.shiftDerivation fun i => derivation_algebraMap_of_basis T.tb (D i) (E (.inl i)) fun j =>
    (hESupp.dual (.inl i) (.inl j)).trans (by
      rw [T.dual, apply_ite (algebraMap F F'), map_one, map_zero]
      exact if_congr Sum.inl_injective.eq_iff rfl rfl)
  have e2 : ∀ α f, coeff (Finsupp.embDomain .inr α) (θ f) = coeff α (τ' f) := coeff_embDomain_taylor .inr (RingHom.id F') (τ := τ') (τ' := θ) (D := fun i => D' i) (D' := fun i => E i) T'.const Θ.const T'.shiftDerivation Θ.shiftDerivation r
  choose q a x hx using fun i => Submodule.mem_span_set'.1 (p' ⟨i, rfl⟩)
  have L1 := l.copyIndex .inl (ω' := Sum.elim (fun i => M * ω i) ω') (t := filteredWindow θ u fun i => algebraMap F F' (c i)) M0 (fun _ => rfl)
    (fun α => by
      rw [co, co]
      exact Finset.sum_congr rfl fun i _ => by rw [e1, ← IsScalarTower.algebraMap_apply]) (by
      rintro β (i | i) h z y
      · exact (h ⟨i, rfl⟩).elim
      refine (y ((co _ _ _ _).trans (Finset.sum_eq_zero fun b _ => ?_))).elim
      rw [coeff_eq_zero_of_mul_coeff_add_single (i := .inr i) (fun α => ?_) z, map_zero, mul_zero]
      rw [← Θ.shiftDerivation, show E (.inr i) _ = 0 from (r i _).trans ((D' i).map_algebraMap (c b)), map_zero θ])
  have L2 := l'.copyIndex .inr (ω' := Sum.elim (fun i => M * ω i) ω') (t := filteredWindow θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) fun b => algebraMap F F' (a b.1 b.2) * c' b.1) one_pos
    (fun i => (one_mul (ω' i)).symm) (fun α => by
      rw [co, co, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e2, map_mul τ', τ'.commutes, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_left_comm, mul_assoc]) (by
      rintro β (i | i) h - -
      · exact (one_mul _).trans_lt (hM.trans_le (Nat.le_mul_of_pos_right M (w i).1))
      · exact (h ⟨i, rfl⟩).elim)
  refine ⟨σ ⊕ σ', inferInstance, inferInstance, _, E, θ, Sum.elim (fun i => M * ω i) ω', Finsupp.embDomain .inl γ + Finsupp.embDomain .inr γ', Θ, ?_, _,
    mul_mem_coefficient_space (U := U) (U' := U') (filteredWindow_mem θ u (fun i => algebraMap F F' (c i)) fun i => p ⟨i, rfl⟩)
      (filteredWindow_mem θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) (fun b => algebraMap F F' (a b.1 b.2) * c' b.1) fun b => (x b.1 b.2).2) fun _ a _ b => Submodule.mul_mem_mul a b, L1.mul L2⟩
  rintro (i | i)
  · exact ⟨Nat.mul_pos M0 (w i).1, ((embDomain_sum_apply γ γ').1 i).trans (w i).2⟩
  · exact ⟨(w' i).1, ((embDomain_sum_apply γ γ').2 i).trans (w' i).2⟩
end UniformBounds2.CoefficientSpaceBoxes
