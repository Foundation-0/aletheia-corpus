/- Reading edition
Studies valuation subrings of the fraction field that extend a complex valuation, and
characterises integrality over the subring A by membership in every such compatible
valuation subring.
-/

import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings
import P.PureShimura.E.EtalePowerSeriesDescent

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MatrixGroup.AuxiliaryBounds.termModel
open Polynomial PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.termModel} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem mem_ideal_of_const_valuation_lt_one {c : AlgNumbers} (h : V.valuation (c : ℂ) < 1) (a : m.A V K) (e : a.1 = algebraMap AlgNumbers T.R c) : a ∈ m.toFamily2 V K :=
  Ideal.subset_span ⟨c, h, e⟩
theorem coeff_torusConjugate_mem_B (h : f ∈ m.B V A) (j : ℕ) : (T.indicatorWeight f).coeff j ∈ m.B V A := by
  refine m.mem_integral_iff.2 ⟨coeff_torusCoaction_mem_invariants (m.mem_integral_iff.1 h).1 j, ?_⟩
  letI := Polynomial.algebra (m.A V ⊤) T.R
  refine isIntegral_iff_isIntegral_coeff.1 (isIntegral_trans (A := integralClosure (m.A V ⊤)[X] T.R[X]) _
    ((m.mem_integral_iff.1 h).2.map_of_comp_eq (((T.indicatorWeight : T.R →+* T.R[X]).comp (m.A V ⊤).subtype).codRestrict _ fun a => ?_) (T.indicatorWeight : T.R →+* T.R[X]) rfl)) j
  exact isIntegral_iff_isIntegral_coeff.2 fun n => isIntegral_algebraMap (x := (⟨_, m.coeff_torusCoaction_mem_A a.2 n⟩ : m.A V ⊤))
theorem exists_prime_of_point_in_valuation {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∃ y : Ideal (m.B V A), y.IsPrime ∧ ∀ b, b ∈ y ↔ V.valuation (T.ev x b.1) < 1 :=
  exists_prime_of_valuation ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype) V fun b => m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) V (m.ev_mem_of_coords_mem h) (m.mem_integral_iff.1 b.2).2
namespace IsAdaptedValuation2
variable (u : m.IsAdaptedValuation2 V w)
include u
theorem int (i : IsIntegral (m.A V ⊤) f) : T.ι f ∈ w := m.mem_of_isIntegral T.ι w (fun a h => (u ⟨a, h⟩).1) i
theorem eq_one_of_unit {a : m.A V ⊤} (h : a ∉ m.toFamily2 V ⊤) : w.valuation (T.ι a.1) = 1 := (valuation_eq_one_iff6 w (u a).1).2 (mt (u a).2.1 h)
theorem constantLift (c : AlgNumbers) : T.ι (algebraMap AlgNumbers T.R c) ∈ w ↔ (c : ℂ) ∈ V := by
  refine ⟨fun h => by_contra fun n => ?_, fun h => (u ⟨_, m.algebraMap_mem5 h⟩).1⟩
  have l : V.valuation ((c⁻¹ : AlgNumbers) : ℂ) < 1 := (valuation_lt_one_iff5 V).2 (.inr (by simpa using n))
  have := (valuation_lt_one_iff5 w).1 ((u ⟨_, m.algebraMap_mem5 ((V.valuation_le_one_iff _).1 l.le)⟩).2.2 (mem_ideal_of_const_valuation_lt_one l _ rfl))
  rw [← RingHom.comp_apply, map_eq_zero, map_inv₀, inv_inv, inv_eq_zero] at this
  exact this.elim (fun z => n (by simp [z])) fun z => z h
theorem valuation_const_lt_one_iff (c : AlgNumbers) : w.valuation (T.ι (algebraMap AlgNumbers T.R c)) < 1 ↔ V.valuation (c : ℂ) < 1 := by
  rw [valuation_lt_one_iff5, valuation_lt_one_iff5, ← RingHom.comp_apply, map_eq_zero, ← map_inv₀, RingHom.comp_apply, u.constantLift]; simp
theorem comap2 (a : g ∈ m.Γ) : m.IsAdaptedValuation2 V (w.comap (T.ext (T.ρ g).toRingEquiv).toRingHom) := fun b => by
  rw [valuation_comap_lt_one_iff2, ValuationSubring.mem_comap, show (T.ext (T.ρ g).toRingEquiv).toRingHom (T.ι b.1) = T.ι b.1 from
    (ext_iota _ _).trans (congrArg T.ι (m.mem_invariants_of_mem_A b.2 g a))]
  exact u b
theorem lieCenter (A : Subgroup T.G) : ∃ q : Ideal (m.B V A), q.IsPrime ∧ ∀ b, b ∈ q ↔ w.valuation (T.ι b.1) < 1 :=
  exists_prime_of_valuation (T.ι.comp (m.B V A).subtype) w fun b => u.int (m.mem_integral_iff.1 b.2).2
end IsAdaptedValuation2

namespace Good
variable (h : m.Good V K π s p)
include h
theorem exists_smul_eq2 (a : f ∈ T.fixedPoints m.Γ) : ∃ (c : AlgNumbers) (b : m.A V ⊤), b ∉ m.toFamily2 V ⊤ ∧ f = c • b.1 := by
  obtain ⟨S, li, e⟩ := h.theta_congruence_up_to_sign
  replace e := e ⊤ le_top
  have k : ∀ b ∈ m.A V ⊤, b ∈ Submodule.span AlgNumbers S := fun b r => Submodule.span_induction (p := fun b _ => b ∈ Submodule.span AlgNumbers S)
    (fun _ => (Submodule.subset_span ·)) (zero_mem _) (fun _ _ _ _ => add_mem) (by
      rintro ⟨_, c, q, rfl⟩ x _ r; exact (Algebra.smul_def c x).subst (motive := (· ∈ _)) (Submodule.smul_mem _ c r)) ((e b).1 r)
  have f1 : f ∈ Submodule.span AlgNumbers S := Submodule.span_le.2 (fun b r => k b ((Submonoid.closure_le (S := (m.A V ⊤).toSubmonoid)).2
    (Set.range_subset_iff.2 (m.z_mem2 V)) r)) ((Algebra.adjoin_eq_span AlgNumbers _).le ((m.full f).1 a))
  obtain ⟨r, hr⟩ := (LinearIndependent.repr li).exists_extend
  have r1 : ∀ x ∈ Submodule.span AlgNumbers S, Finsupp.linearCombination AlgNumbers (fun i : S => i.1) (r x) = x := fun x q =>
    (congrArg _ (LinearMap.congr_fun hr ⟨x, by simpa using q⟩)).trans (LinearIndependent.linearCombination_repr li _)
  have r2 : ∀ b ∈ m.A V ⊤, ∀ i, (r b i : ℂ) ∈ V := fun b q => Submodule.span_induction (p := fun b _ => ∀ i, (r b i : ℂ) ∈ V)
    (fun x q i => by
      classical
      rw [show r x = Finsupp.single ⟨x, q⟩ 1 from li ((r1 x (Submodule.subset_span q)).trans (by simp)), Finsupp.single_apply]
      split_ifs; exacts [V.one_mem, V.zero_mem]) (by simp) (fun _ _ _ _ a b i => by simpa using add_mem (a i) (b i)) (by
      rintro ⟨_, c, q, rfl⟩ x _ a i
      rw [Subring.smul_def, smul_eq_mul, ← Algebra.smul_def, map_smul]; exact mul_mem q.1 (a i)) ((e b).1 q)
  have hValuationMulLtOne : ∀ b ∈ m.toFamily2 V ⊤, ∀ (t : m.A V ⊤) i, V.valuation (r (b.1 * t.1) i : ℂ) < 1 := fun b q => by
    induction q using Submodule.span_induction with
    | mem b q =>
      obtain ⟨c, q, e⟩ := q
      intro t i
      rw [e, ← Algebra.smul_def, map_smul]
      exact (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le q ((V.valuation_le_one_iff _).2 (r2 _ t.2 i)))
    | zero => simp
    | add a b _ _ i j => exact fun t n => by simpa [add_mul] using Valuation.map_add_lt _ (i t n) (j t n)
    | smul a b _ i => exact fun t n => by simpa [mul_assoc, mul_left_comm] using i (a * t) n
  by_cases z : r f = 0
  · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 h.paired_common_condition_proof.ne_top, by rw [← r1 f f1, z, map_zero, zero_smul]⟩
  obtain ⟨i, hi, hMax2⟩ := (r f).support.exists_max_image (fun i => V.valuation (r f i : ℂ)) (Finsupp.support_nonempty_iff.2 z)
  have n := Finsupp.mem_support_iff.1 hi
  refine ⟨r f i, ⟨(r f i)⁻¹ • f, ?_⟩, fun q => ?_, (smul_inv_smul₀ n f).symm⟩
  · rw [← congrArg ((r f i)⁻¹ • ·) (r1 f f1), Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    refine sum_mem fun j q => ?_
    rw [smul_smul, Algebra.smul_def]
    refine mul_mem (m.algebraMap_mem5 ((V.valuation_le_one_iff _).1 ?_)) ((e _).2 (Submodule.subset_span j.2))
    simpa using inv_mul_le_one_of_le₀ (hMax2 j q) zero_le
  · simpa [n] using hValuationMulLtOne _ q 1 i
theorem exists_adapted_valuation : ∃ w, m.IsAdaptedValuation2 V w := haveI := h.paired_common_condition_proof; exists_valuationSubring_of_prime (f := T.ι.comp (m.A V ⊤).subtype) (iota_injective.comp Subtype.val_injective) (m.toFamily2 V ⊤)
theorem exists_valuation_eq2 (u : m.IsAdaptedValuation2 V w) (a : f ∈ T.fixedPoints m.Γ) : ∃ c : AlgNumbers, w.valuation (T.ι f) = w.valuation (T.ι (algebraMap AlgNumbers T.R c)) ∧
    ((c : ℂ) ∈ V → f ∈ m.A V ⊤) := by
  obtain ⟨c, b, n, rfl⟩ := h.exists_smul_eq2 a
  rw [Algebra.smul_def]
  exact ⟨c, by rw [map_mul, map_mul, u.eq_one_of_unit n, mul_one], fun k => mul_mem (m.algebraMap_mem5 k) b.2⟩
theorem mem_hom_iff_intertwines (u : m.IsAdaptedValuation2 V w) (a : f ∈ T.fixedPoints m.Γ) (i : T.ι f ∈ w) : f ∈ m.A V ⊤ :=
  let ⟨c, e, k⟩ := h.exists_valuation_eq2 u a; k ((u.constantLift c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 i)))
theorem binaryEncode (k : ∀ w, m.IsAdaptedValuation2 V w → T.ι f ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨w, u⟩ := h.exists_adapted_valuation
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  exact isIntegral_of_monic_coeffs_mem2 _ a (fun n => h.mem_hom_iff_intertwines u (c n).1 ((c n).2 (w.toSubring.comap T.ι) fun g r =>
    (ext_iota (T.ρ g).toRingEquiv f).subst (motive := (· ∈ w)) (k _ (u.comap2 r)))) b
theorem val (u : m.IsAdaptedValuation2 V w) (y : T.Ω) : ∃ c : AlgNumbers, w.valuation y = w.valuation (T.ι (algebraMap AlgNumbers T.R c)) := by
  let κ := T.ι.comp (algebraMap AlgNumbers T.R)
  suffices k : ∀ f, ∃ c, w.valuation (T.ι f) = w.valuation (κ c) by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    obtain ⟨c, e⟩ := k a
    obtain ⟨d, e'⟩ := k b
    exact ⟨c / d, by rw [map_div₀, e, e', ← map_div₀, ← map_div₀]; rfl⟩
  intro f
  by_cases z : f = 0
  · exact ⟨0, by simp [z]⟩
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  obtain ⟨i, j, l, n, e⟩ := hSumEq6 w (fun i => T.ι (P.coeff i * f ^ i)) (by rw [← map_sum, ← eval_eq_sum_range, b, map_zero])
    ⟨_, Nat.lt_succ_self _, by simpa [a] using fun q => absurd q z⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
  obtain ⟨d, e1, -⟩ := h.exists_valuation_eq2 u (c i).1
  obtain ⟨d', e2, -⟩ := h.exists_valuation_eq2 u (c (i + (r + 1))).1
  obtain ⟨t, hTPow⟩ := IsAlgClosed.exists_pow_nat_eq (d / d') r.succ_pos
  have n' := e ▸ (map_ne_zero w.valuation).2 n
  simp only [map_mul, map_pow, e1, e2, add_assoc, pow_add _ i, mul_left_comm _ (_ ^ i), mul_comm _ (_ ^ i)] at e n'
  refine ⟨t, (pow_left_inj₀ zero_le zero_le r.succ_ne_zero).1 ?_⟩
  rw [← map_pow _ (κ t), ← map_pow κ, hTPow, map_div₀, map_div₀,
    eq_div_iff (show w.valuation (κ d') ≠ 0 from left_ne_zero_of_mul (right_ne_zero_of_mul n')), mul_comm]
  exact (mul_left_cancel₀ (left_ne_zero_of_mul n') e).symm
theorem compare_of_coordinate_dependence (le : A ≤ m.Γ) (u : m.IsAdaptedValuation2 V w) {a b : T.R} (ha : a ∈ T.fixedPoints A) (hb : b ∈ T.fixedPoints A) (exists_injective_family_of_distinct_fibers : b ≠ 0)
    (t : T.ι a / T.ι b ∈ w) : ∃ s ∈ m.B V A, ∃ r ∈ m.B V A, w.valuation (T.ι s) = 1 ∧ s * a = r * b := by
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (C b * Polynomial.X - C a)
  have ne : ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    (Polynomial.map_ne_zero_iff (T.ρ (g i)).injective).2 fun z => exists_injective_family_of_distinct_fibers (by simpa using congrArg (coeff · 1) z)
  have hMapNeZero := (map_ne_zero_iff _ iota_injective).2 exists_injective_family_of_distinct_fibers
  have hProductEvalZero : (∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R)).eval₂ T.ι (T.ι a / T.ι b) = 0 := by
    rw [eval₂_finset_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e, mul_div_cancel₀ _ hMapNeZero])]
  generalize ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) = P at k ne hProductEvalZero
  obtain ⟨j, hj, hMax2⟩ := P.support.exists_max_image (fun n => w.valuation (T.ι (P.coeff n))) (support_nonempty.2 ne)
  obtain ⟨c, e1, -⟩ := h.exists_valuation_eq2 u (k j)
  have c0 := e1 ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ iota_injective).2 (mem_support_iff.1 hj))
  have v : ∀ n, w.valuation (T.ι (c⁻¹ • P.coeff n)) = (w.valuation (T.ι (algebraMap AlgNumbers T.R c)))⁻¹ * w.valuation (T.ι (P.coeff n)) :=
    fun n => by rw [Algebra.smul_def, map_mul, map_mul, ← RingHom.comp_apply, map_inv₀, map_inv₀]; rfl
  obtain ⟨s, s1, s2, hSCondition, hSMulCondition⟩ := AsympMonotone.T.compare_of_coordinate_dependence w ((m.A V ⊤).map T.ι) (by rintro _ ⟨x, q, rfl⟩; exact (u ⟨x, q⟩).1) t (P.natDegree + 1)
    (fun n => T.ι (c⁻¹ • P.coeff n)) (fun n => ⟨_, h.mem_hom_iff_intertwines u ((IsTrivialOn m.Γ).smul_mem (k n) _) ((w.valuation_le_one_iff _).1 (by
      by_cases q : n ∈ P.support
      · rw [v]; exact inv_mul_le_one_of_le₀ (e1 ▸ hMax2 n q) zero_le
      · simp [notMem_support_iff.1 q])), rfl⟩) (by
      simp only [Algebra.smul_def, map_mul, mul_assoc, ← Finset.mul_sum]; rw [← eval₂_eq_sum_range, hProductEvalZero, mul_zero])
    ⟨j, Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj), by rw [v, e1, inv_mul_cancel₀ c0]⟩
  have key : ∀ y ∈ Subring.closure (insert (T.ι a / T.ι b) ((m.A V ⊤).map T.ι : Set T.Ω)), IsIntegral ((m.A V ⊤).map T.ι) y →
      ∃ r ∈ m.B V A, T.ι r = y := fun y q i => by
    have i' : IsIntegral (m.A V ⊤) y := isIntegral_of_valuation fun O o => mem_valuation_subring_of_integral3 i O (by rintro ⟨_, x, q, rfl⟩; exact o ⟨x, q⟩)
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := T.R) i'.tower_top
    refine ⟨r, m.mem_integral_iff.2 ⟨fun g o => iota_injective ((ext_iota (T.ρ g).toRingEquiv r).symm.trans ((Subring.closure_le
      (t := (T.ext (T.ρ g).toRingEquiv).toRingHom.eqLocus (.id _))).2 ?_ q)), isIntegral_algebraMap_iff.1 i'⟩, rfl⟩
    rintro _ (rfl | ⟨x, q, rfl⟩)
    · exact (map_div₀ _ _ _).trans (congrArg₂ _ ((ext_iota _ _).trans (congrArg _ (ha g o))) ((ext_iota _ _).trans (congrArg _ (hb g o))))
    · exact (ext_iota _ _).trans (congrArg _ (m.mem_invariants_of_mem_A q g (le o)))
  obtain ⟨s, hSMem, rfl⟩ := key s s1 hSCondition
  obtain ⟨r, r1, r2⟩ := key _ (mul_mem s1 (Subring.subset_closure (.inl rfl))) hSMulCondition
  exact ⟨s, hSMem, r, r1, s2, iota_injective (by rw [map_mul, map_mul, r2, mul_assoc, div_mul_cancel₀ _ hMapNeZero])⟩
theorem inv2 (a : f ∈ T.fixedPoints m.Γ) (i : IsIntegral (m.A V ⊤) f) : f ∈ m.A V ⊤ := let ⟨_, u⟩ := h.exists_adapted_valuation; h.mem_hom_iff_intertwines u a (u.int i)
theorem den (hp : p.Prime) (f : T.R) : ∃ n : ℕ, IsIntegral (m.A V ⊤) (p ^ n * f) := by
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  choose N k using fun n => show ∃ N : ℕ, (p : T.R) ^ N * P.coeff n ∈ m.A V ⊤ by
    obtain ⟨d, t, -, e⟩ := h.exists_smul_eq2 (c n).1
    obtain ⟨N, q⟩ := exists_pow_mul_mem7 V hp h.exists_poly_derivation_extends.1 (mem_algebraicClosure_iff.1 d.2)
    exact ⟨N, by simpa [e, Algebra.smul_def, mul_assoc] using mul_mem (m.algebraMap_mem5 (c := p ^ N * d) (by simpa using q)) t.2⟩
  refine ⟨∑ n ∈ Finset.range P.natDegree, N n, isIntegral_of_monic_coeffs_mem2 _ ((monic_scaleRoots_iff _).2 a) (fun n => ?_) (by
    rw [scaleRoots_eval_mul, b, mul_zero])⟩
  rw [coeff_scaleRoots]
  rcases lt_trichotomy n P.natDegree with l | rfl | l
  · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 l)).trans
      (Nat.le_mul_of_pos_right (∑ n ∈ Finset.range P.natDegree, N n) (Nat.sub_pos_of_lt l)))
    rw [← pow_mul, e, pow_add, ← mul_assoc, mul_comm (P.coeff n)]
    exact mul_mem (k n) (pow_mem (natCast_mem _ p) r)
  · simp [a]
  · simp [coeff_eq_zero_of_natDegree_lt l]
end Good

end PureShimura2.MatrixGroup.AuxiliaryBounds.termModel
