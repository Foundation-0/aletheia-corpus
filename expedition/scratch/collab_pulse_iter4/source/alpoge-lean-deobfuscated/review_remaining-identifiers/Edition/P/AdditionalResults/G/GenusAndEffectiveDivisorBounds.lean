/- Reading edition
Derives genus-dependent divisor dimension bounds, functions with prescribed vanishing,
single-pole functions and a constraint on pole weights from an independent family
estimate.
-/

import P.AdditionalResults.C.CurveHeightAndSpecializationInputs

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms.GenusDivisorEstimates
open IntermediateField ArithmeticBackground Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem degree_eq_sum_of_support_subset2 (X : IndexSet k E →₀ ℕ) {T : Finset (IndexSet k E)} (h : X.support ⊆ T) : (X.degree : ℤ) = ∑ v ∈ T, (X v : ℤ) := by
  rw [show X.degree = ∑ v ∈ X.support, X v from rfl, Finset.sum_subset h fun v _ m => Finsupp.notMem_support_iff.1 m, Nat.cast_sum]
theorem uniformizer_zpow_order_ge (v : IndexSet k E) (n : ℤ) : v.OrderGE (v.uniformizer ^ n) n := v.ordGe_iff.2 (Or.inr (by simp))
variable [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k E]
theorem exists_ne_zero_of_degree_lt_card {n : ℕ} {f : Fin n → E} (li : LinearIndependent k f) {a : IndexSet k E → ℤ} (h : ∀ i (v : IndexSet k E), v.OrderGE (f i) (a v)) (D : IndexSet k E →₀ ℕ) (l : D.degree < n) :
    ∃ g ≠ (0 : E), ∀ v : IndexSet k E, v.OrderGE g (D v + a v) := by
  choose α hα using fun (v : IndexSet k E) i => v.exists_common_frame_coordinates (D v) (f i * v.uniformizer ^ (-a v)) (((h i v).mul (uniformizer_zpow_order_ge v _)).mono (add_neg_cancel _).ge)
  have hNotLinIndep : ¬ LinearIndependent k fun i (p : Σ v : D.support, Fin (D v)) => α p.1 i p.2 := fun q => by
    have c := q.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at c
    simp only [Fintype.card_fin] at c
    rw [Finset.sum_coe_sort D.support fun v => D v] at c
    exact l.not_ge c
  obtain ⟨c, z, i₀, c0⟩ := Fintype.not_linearIndependent_iff.1 hNotLinIndep
  refine ⟨∑ i, c i • f i, fun q => c0 (Fintype.linearIndependent_iff.1 li c q i₀), fun v => ?_⟩
  have z' : ∀ j, ∑ i, c i * α v i j = 0 := fun j => by
    have := congrFun z ⟨⟨v, Finsupp.mem_support_iff.2 j.pos.ne'⟩, j⟩
    simpa using this
  have e : ∑ i, c i • f i = (∑ i, c i • (f i * v.uniformizer ^ (-a v) - ∑ j, α v i j • v.uniformizer ^ (j : ℕ))) * v.uniformizer ^ a v := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z', zero_smul, Finset.sum_const_zero, sub_zero, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← zpow_add₀ v.uniformizer_ne_zero3, neg_add_cancel,
      zpow_zero, mul_one]
  rw [e]
  exact (IndexSet.OrderGE.sum2 fun i _ => (hα v i).smul _).mul (uniformizer_zpow_order_ge v _)
theorem neg2 {f : E} (hfNe6 : f ≠ 0) {D D' : IndexSet k E →₀ ℕ} (h : ∀ v : IndexSet k E, v.OrderGE f (D' v + -D v)) : D'.degree ≤ D.degree := by
  classical
  let T := (finite_ord_ne_zero (k := k) f).toFinset ∪ (D.support ∪ D'.support)
  have a := finsum_ord_eq_zero (k := k) f
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v m => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 m)] at a
  have b : ∑ v ∈ T, ((D' v : ℤ) + -D v) ≤ ∑ v ∈ T, v.ord2 f := Finset.sum_le_sum fun v _ => (v.ordGe_iff_le_ord hfNe6).1 (h v)
  rw [a, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← degree_eq_sum_of_support_subset2 D (Finset.subset_union_left.trans Finset.subset_union_right),
    ← degree_eq_sum_of_support_subset2 D' (Finset.subset_union_right.trans Finset.subset_union_right)] at b
  omega
theorem top (D : IndexSet k E →₀ ℕ) (n : ℕ) (f : Fin n → E) (li : LinearIndependent k f) (h : ∀ i (v : IndexSet k E), v.OrderGE (f i) (-D v)) : n ≤ D.degree + 1 := by
  obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := E)
  obtain ⟨T, -, s⟩ := exists_zero_places_sum_eq_degree (k := k) t
  obtain ⟨v, -⟩ := Finset.nonempty_of_sum_ne_zero (s.trans_ne (Nat.cast_ne_zero.2 (index_weight_pos_of_transcendental ht).ne'))
  have e : (D + Finsupp.single v 1).degree = D.degree + 1 := by simp
  refine not_lt.1 fun l => ?_
  obtain ⟨g, hgProp, q⟩ := exists_ne_zero_of_degree_lt_card li h (D + Finsupp.single v 1) (e.trans_lt l)
  have := neg2 hgProp q
  omega
theorem exists_pole_bound_of_regular_away {t u : E} (h : ∀ v : IndexSet k E, v.OrderGE t 0 → v.OrderGE u 0) : ∃ d, HasPoleBound k t u d := by
  refine ⟨∑ v ∈ (finite_ord_ne_zero (k := k) u).toFinset, (v.ord2 u).natAbs, fun v => ?_⟩
  rcases le_or_gt 0 (v.ord2 t) with l | l
  · rw [min_eq_right l, mul_zero]
    exact h v (v.ordGe_iff.2 (Or.inr l))
  have a : (v.ord2 u).natAbs ≤ ∑ v ∈ (finite_ord_ne_zero (k := k) u).toFinset, (v.ord2 u).natAbs := by
    by_cases q : v.ord2 u = 0
    · rw [q]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun v : IndexSet k E => (v.ord2 u).natAbs) (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 q)
  generalize ∑ v ∈ (finite_ord_ne_zero (k := k) u).toFinset, (v.ord2 u).natAbs = d at a ⊢
  have b : (d : ℤ) * v.ord2 t ≤ d * -1 := mul_le_mul_of_nonneg_left (by omega) d.cast_nonneg
  rw [min_eq_left l.le]
  exact (v.ordGe_ord_self u).mono (by omega)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_linear_independent_with_pole_bounds {t : E} (ht : Transcendental k t) : ∃ (ω : Fin (indexWeight k t) → E) (d : Fin (indexWeight k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ ∀ j, HasPoleBound k t (ω j) (d j) := by
  have := finiteDimensional_adjoin_transcendental2 ht
  have h : ∀ u : E, ∃ (y : k⟮t⟯ˣ) (d : ℕ), HasPoleBound k t (y • u) d := fun u => by
    obtain ⟨y, hyNeZero, q⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {t}) k⟮t⟯ E).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
    exact ⟨Units.mk0 (algebraMap (Algebra.adjoin k {t}) k⟮t⟯ y) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hyNeZero), exists_pole_bound_of_regular_away fun v m => v.ordGe_zero_of_integral m q⟩
  choose y d h using h
  let b := Module.finBasis k⟮t⟯ E
  exact ⟨_, fun j => d (b j), b.linearIndependent.units_smul fun j => y (b j), fun j => h (b j)⟩

theorem genus_estimates_of_divisor_lower_bound (divisor_lower_bound_of_pole_basis : PartialHomomorphisms.DivisorLowerBoundFromPoleBasis) : PartialHomomorphisms.GenusDivisorEstimates2 := by
  intro k E _ _ _ _ _ _
  have key : ∀ t : E, Transcendental k t → ∀ (ω : Fin (indexWeight k t) → E) (d : Fin (indexWeight k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, HasPoleBound k t (ω j) (d j)) → indexWeight k t ≤ ∑ j, d j + 1 ∧
      ∑ j, d j + 1 - indexWeight k t ∈ {g | ∀ D : IndexSet k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : IndexSet k E), v.OrderGE (f i) (-D v)} := fun t ht ω d li l => by
    have r := divisor_lower_bound_of_pole_basis k E t ht ω d li l
    obtain ⟨f, a, b⟩ := r 0
    have c := top 0 _ f a b
    refine ⟨by omega, fun D => ?_⟩
    rw [show D.degree + 1 - (∑ j, d j + 1 - indexWeight k t) = D.degree + indexWeight k t - ∑ j, d j by omega]
    exact r D
  obtain ⟨t₀, h₀, -⟩ := OneVariableFunctionField.out (k := k) (Φ := E)
  obtain ⟨witness, d₀, a₀, b₀⟩ := exists_linear_independent_with_pole_bounds h₀
  have one : ∀ D : IndexSet k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - genus2 k E) → E, LinearIndependent k f ∧ ∀ i (v : IndexSet k E), v.OrderGE (f i) (-D v) :=
    Nat.sInf_mem ⟨_, (key t₀ h₀ witness d₀ a₀ b₀).2⟩
  refine ⟨fun D => ⟨one D, top D, fun D' l => ?_⟩, fun v => ?_, fun t ht ω d li l => ?_⟩
  · obtain ⟨f, a, b⟩ := one D
    exact (exists_ne_zero_of_degree_lt_card a b D' (by omega)).imp fun g h => ⟨h.1, fun v => (h.2 v).mono (sub_eq_add_neg _ _).le⟩
  · obtain ⟨f, a, b⟩ := one (Finsupp.single v (genus2 k E + 1))
    have c : ∀ i, ∀ w : IndexSet k E, w ≠ v → w.OrderGE (f i) 0 := fun i w q => (b i w).mono (by simp [q])
    obtain ⟨i, q⟩ : ∃ i, ¬ v.OrderGE (f i) 0 := not_forall.1 fun h => by
      have := top 0 _ f a fun i w => (show w.OrderGE (f i) 0 from (eq_or_ne w v).elim (fun e => e ▸ h i) (c i w)).mono (by simp)
      simp only [Finsupp.degree_single, map_zero] at this
      omega
    obtain ⟨hfNe6, q⟩ := not_or.1 (v.ordGe_iff.not.1 q)
    have s := finsum_neg_part_ord_eq_degree (k := k) (f i)
    rw [finsum_eq_single _ v fun w m => max_eq_right (neg_nonpos.2 ((w.ordGe_iff_le_ord hfNe6).1 (c i w m)))] at s
    have u := (v.ordGe_iff_le_ord hfNe6).1 (b i v)
    rw [Finsupp.single_eq_same] at u
    exact ⟨f i, ⟨not_le.1 q, c i⟩, by omega⟩
  · obtain ⟨a, b⟩ := key t ht ω d li l
    have c : genus2 k E ≤ _ := Nat.sInf_le b
    omega
end PartialHomomorphisms.GenusDivisorEstimates
