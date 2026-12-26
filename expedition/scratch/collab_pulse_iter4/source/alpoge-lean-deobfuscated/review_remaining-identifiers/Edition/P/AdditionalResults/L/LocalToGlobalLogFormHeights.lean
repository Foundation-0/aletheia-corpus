/- Reading edition
Combines finite valuation witnesses, valuation lifting and a logarithmic Jacobian sum
estimate to bound specialized function heights by exceptional place counts, coefficient
heights and genus terms.
-/

import P.AdditionalResults.C.CurveHeightAndSpecializationInputs

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms.LogFormHeightTransfer
open ArithmeticBackground BoundContext UniformBounds2 Set Filter
section points
variable {R E ι : Type} [Field R] [Field E] {G G' : Finset R} {p : R → E}
theorem mono (h : CoordinateFamily ℤ G p) (s : G' ⊆ G) : CoordinateFamily ℤ G' p := by
  obtain ⟨φ, e⟩ := h
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.2 s))), fun a => ?_⟩
  rw [AlgHom.comp_apply, e, Subalgebra.coe_inclusion]
def adjoinInvSubmonoid (G : Finset R) : Submonoid R where
  carrier := {g | g ∈ Algebra.adjoin ℤ (G : Set R) ∧ g⁻¹ ∈ Algebra.adjoin ℤ (G : Set R)}
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [mul_inv]; exact mul_mem h.2 h'.2⟩
  one_mem' := ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩
theorem hom (h : CoordinateFamily ℤ G p) : p 0 = 0 ∧ p 1 = 1 ∧ (∀ a ∈ adjoinInvSubmonoid G, ∀ b ∈ adjoinInvSubmonoid G, p (a * b) = p a * p b) ∧ (∀ a ∈ adjoinInvSubmonoid G, ∀ n : ℕ, p (a ^ n) = p a ^ n) ∧ ∀ a ∈ adjoinInvSubmonoid G, a ≠ 0 → p a ≠ 0 := by
  obtain ⟨φ, e⟩ := h
  have m : ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ b ∈ Algebra.adjoin ℤ (G : Set R), p (a * b) = p a * p b := fun a ha b hb =>
    (e (⟨a, ha⟩ * ⟨b, hb⟩)).symm.trans ((map_mul φ _ _).trans (congrArg₂ (· * ·) (e _) (e _)))
  have o : p 1 = 1 := (e 1).symm.trans (map_one φ)
  exact ⟨(e 0).symm.trans (map_zero φ), o, fun a ha b hb => m a ha.1 b hb.1, fun a ha n => (e (⟨a, ha.1⟩ ^ n)).symm.trans ((map_pow φ _ _).trans (congrArg (· ^ n) (e _))),
    fun a ha n => left_ne_zero_of_mul_eq_one (b := p a⁻¹) (by rw [← m a ha.1 _ ha.2, mul_inv_cancel₀ n, o])⟩
theorem exists_superset_with_inverses {Z : Set R} (h : Z.Finite) (G₀ : Finset R) : ∃ G, G₀ ⊆ G ∧ ∀ a ∈ Z, a ∈ adjoinInvSubmonoid G := by
  classical
  exact ⟨G₀ ∪ (h.toFinset ∪ h.toFinset.image (·⁻¹)), Finset.subset_union_left, fun a m => ⟨Algebra.subset_adjoin (by simp [m]), Algebra.subset_adjoin (by simp [m])⟩⟩
theorem exists_valuation_subring_preserving_order (hOrderComparison2 : WeightedOrderComparison) (h : CoordinateFamily ℤ G p) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ) : ∃ O : ValuationSubring R,
    ∀ a ∈ adjoinInvSubmonoid G, ∀ b ∈ adjoinInvSubmonoid G, O.valuation a ≤ O.valuation b ↔ w (p a) ≤ w (p b) := by
  obtain ⟨O, e⟩ := hOrderComparison2 R E G p w.valuationSubring h
  obtain ⟨z, -, -, -, n⟩ := hom h
  refine ⟨O, fun a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | hMem142
  · rw [z, map_zero, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero]
    exact ⟨fun u => u ▸ z, fun u => by_contra fun v => n a ha v u⟩
  · exact (e a ha.1 b hb.1 (n b hb hMem142)).trans (w.isEquiv_valuation_valuationSubring _ _).symm
theorem exists_finset_determining_valuation_order {Z : Set R} (h : Z.Finite) : ∃ Y : Finset R, ∀ O O' : ValuationSubring R, (∀ y ∈ Y, y ∈ O ↔ y ∈ O') →
    ∀ a ∈ Z, ∀ b ∈ Z, O.valuation a ≤ O.valuation b ↔ O'.valuation a ≤ O'.valuation b := by
  refine ⟨(h.image2 (· / ·) h).toFinset, fun O O' e a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | hMem142
  · simp
  have r : ∀ O : ValuationSubring R, O.valuation a ≤ O.valuation b ↔ a / b ∈ O := fun O => by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hMem142))]
  rw [r, r, e _ ((Finite.mem_toFinset _).2 (mem_image2_of_mem ha hb))]
theorem exists_valuation_eq_coordinate_value [Fintype ι] [Nonempty ι] (O : ValuationSubring R) (y : ι → R) : ∃ i, maxValuation2 O y = O.valuation (y i) :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty _).imp fun _ h => h.2
theorem embedInterval (hCompact2 : ValuationCompactnessAndBounds) {Ω B σ κ : Type} [Field Ω] [CharZero Ω] [Algebra Ω R] [Finite ι] [Finite σ] [Fintype κ] (J : Set ι) (x : ι → R) (u : B → σ → R) (F : R) (W : B → κ → R)
    (h : ∀ O, Over Ω O → ∃ β, (IsAdapted J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧ ∃ l, O.valuation F ≤ O.valuation (W β l)) : ∃ (U : Finset B) (T : Finset Ω),
      ∀ O : ValuationSubring R, ∃ β ∈ U, ((∀ c ∈ T, algebraMap Ω R c ∈ O) → IsAdapted J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧
        ∃ c, (c = 1 ∨ c ∈ T) ∧ ∃ l, O.valuation F ≤ O.valuation (algebraMap Ω R c * W β l) := by
  classical
  obtain ⟨U, T, a⟩ := (hCompact2 Ω R).1 B _ (fun β => (exists_finset_determining_valuation_order ((((finite_range x).union (finite_range (u β))).union (finite_range (W β))).insert F |>.insert 1)).imp fun Y e O O' y q =>
    ⟨fun o j => by
      have := q.1 (o.imp fun i w => ⟨w.1, fun l => (e O O' y _ (by simp) _ (by simp)).2 (w.2 l)⟩) j
      rw [← map_one O.valuation] at this
      rw [← map_one O'.valuation]
      exact le_antisymm ((e O O' y _ (by simp) _ (by simp)).1 this.le) ((e O O' y _ (by simp) _ (by simp)).1 this.ge),
    q.2.imp fun l w => (e O O' y _ (by simp) _ (by simp)).1 w⟩) h
  obtain ⟨T', b⟩ := (hCompact2 Ω R).2 (U × κ) (fun q => W q.1 q.2) F fun O o => by
    obtain ⟨β, m, -, l, w⟩ := a O fun c _ => o c
    exact w.trans (Finset.le_sup (f := fun q : U × κ => O.valuation (W q.1 q.2)) (Finset.mem_univ (⟨β, m⟩, l)))
  obtain ⟨β₀, m₀, -, l₀, -⟩ := a ⊤ fun _ _ => ValuationSubring.mem_top _
  have : Nonempty (U × κ) := ⟨⟨β₀, m₀⟩, l₀⟩
  refine ⟨U, T ∪ T', fun O => ?_⟩
  by_cases o : ∀ c ∈ T, algebraMap Ω R c ∈ O
  · obtain ⟨β, m, q, l, w⟩ := a O o
    exact ⟨β, m, fun _ => q, 1, .inl rfl, l, by rwa [map_one, one_mul]⟩
  obtain ⟨q, e⟩ := exists_valuation_eq_coordinate_value O fun q : U × κ => W q.1 q.2
  obtain ⟨c, c1, c2⟩ : ∃ c, (c = 1 ∨ c ∈ T ∪ T') ∧ UniformBounds2.ht (fun c : T' => algebraMap Ω R c) O ≤ O.valuation (algebraMap Ω R c) := by
    rcases le_total (maxValuation2 O fun c : T' => algebraMap Ω R c) 1 with w | w
    · exact ⟨1, .inl rfl, by rw [map_one, map_one]; exact max_le le_rfl w⟩
    obtain ⟨c, -⟩ := (Finset.le_sup_iff (zero_lt_one' O.ValueGroup)).1 w
    have : Nonempty T' := ⟨c⟩
    obtain ⟨c, e⟩ := exists_valuation_eq_coordinate_value O fun c : T' => algebraMap Ω R c
    exact ⟨c, .inr (Finset.mem_union_right _ c.2), max_le (w.trans e.le) e.le⟩
  exact ⟨q.1, q.1.2, fun w => (o fun c m => w c (Finset.mem_union_left _ m)).elim, c, c1, q.2, (b O).trans (by rw [map_mul, e]; exact mul_le_mul_left c2 _)⟩
end points
section HeightBounds16
variable {k E B σ ι α β τ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [OneVariableFunctionField k E] [Fintype ι] [Fintype α] [Fintype β]
theorem eventually_finsum_eq_sum {f : τ → ℤ} (h : (Function.support f).Finite) : ∀ᶠ S : Finset τ in atTop, ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  (eventually_ge_atTop h.toFinset).mono fun _ hS => finsum_eq_sum_of_support_subset f fun _ hxSupp => hS (h.mem_toFinset.2 hxSupp)
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k E] in
theorem order_bound_of_valuation_product_le (v : IndexSet k E) {F x₀ c j : E} {a : α → E} {x : ι → E} {l : α} {i : ι} {A m : ℕ} (hFNeZero4 : F ≠ 0) (x0 : x₀ ≠ 0) (hAPos10 : 0 < A)
    (h : v.val (F ^ A * x₀) ≤ v.val (c * ((a l * j ^ m) ^ A * x i))) : v.ord2 c + (A * (v.placeOrder3 a + m * v.ord2 j) + v.placeOrder3 x) ≤ A * v.ord2 F + v.ord2 x₀ := by
  have n := mul_ne_zero (pow_ne_zero A hFNeZero4) x0
  have n' : c * ((a l * j ^ m) ^ A * x i) ≠ 0 := fun z => n (by rwa [z, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨n1, hHeightNonneg22⟩ := mul_ne_zero_iff.1 n'
  obtain ⟨hANe, hBNe⟩ := mul_ne_zero_iff.1 hHeightNonneg22
  obtain ⟨hPeriod, hMonoLeft⟩ := mul_ne_zero_iff.1 (ne_zero_pow hAPos10.ne' hANe)
  rw [v.val_eq_measure n, v.val_eq_measure n', WithZero.exp_le_exp, neg_le_neg_iff, v.order_mul6 n1 hHeightNonneg22, v.order_mul6 hANe hBNe, v.order_mul6 (pow_ne_zero A hFNeZero4) x0, v.order_pow_mul, v.order_pow_mul, v.order_mul6 hPeriod hMonoLeft, v.order_pow_mul] at h
  have a1 := mul_le_mul_of_nonneg_left ((v.ordGe_iff_le_ord hPeriod).1 (v.ordGe_minOrd a l)) (Int.natCast_nonneg A)
  have a2 := (v.ordGe_iff_le_ord hBNe).1 (v.ordGe_minOrd x i)
  linarith
theorem height_bound_of_local_estimates2 [Finite B] [Finite σ] {J : Set ι} {x : ι → E} {j₀ : ι} (hj : j₀ ∈ J) (x0 : x j₀ ≠ 0) (f : β → E) (a : α → E) (j : B → E) (u : B → σ → E) (T : Finset τ) (c : τ → E)
    (A m : ℕ) (b : IndexSet k E → B) (h : ∀ v : IndexSet k E, ((∀ t ∈ T, 0 ≤ v.ord2 (c t)) → IsAdapted J v.val x → ∀ i, v.ord2 (u (b v) i) = 0) ∧
      A * (v.placeOrder3 a + m * v.ord2 (j (b v))) + v.placeOrder3 x ≤ A * v.placeOrder3 f + v.ord2 (x j₀) + ∑ t ∈ T, max (-v.ord2 (c t)) 0) :
    A * ArithmeticBackground.ht k f ≤ A * ArithmeticBackground.ht k a + A * m * ∑ᶠ v, adjustedPoleOrder (j (b v)) (u (b v)) v + ArithmeticBackground.ht k x + (A * m + 1) * ∑ t ∈ T, (indexWeight k (c t) : ℤ) + A * m * count2 k J x := by
  classical
  have f1 : (Function.support fun v => adjustedPoleOrder (j (b v)) (u (b v)) v).Finite :=
    (finite_iUnion fun β => (finite_ord_ne_zero (k := k) (j β)).union (finite_iUnion fun i => finite_ord_ne_zero (k := k) (u β i))).subset fun v m => mem_iUnion.2 ⟨b v, by
      by_contra n
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_not] at n
      exact m (by simp only [adjustedPoleOrder, n.1, n.2, ↓reduceIte, neg_zero, sub_zero])⟩
  have f2 : {v : IndexSet k E | ¬ IsAdapted J v.val x}.Finite := Finite.subset (hasFiniteSupport_ord_sub_minOrd (k := k) x (x j₀)) fun v m z =>
    m ⟨j₀, hj, fun i => by rw [v.val_eq_measure x0, sub_eq_zero.1 z]; exact v.ordGe_minOrd x i⟩
  obtain ⟨S, ⟨s1, s2⟩, ⟨hHomF, hHomA⟩, hHomRest⟩ := (((eventually_finsum_eq_sum (hasFiniteSupport_ord_sub_minOrd (k := k) f 1)).and (eventually_finsum_eq_sum (hasFiniteSupport_ord_sub_minOrd (k := k) a 1))).and (((eventually_finsum_eq_sum f1).and (eventually_finsum_eq_sum (hasFiniteSupport_ord_sub_minOrd (k := k) x (x j₀)))).and
    ((eventually_all_finset T).2 fun t _ => eventually_finsum_eq_sum (hasFiniteSupport_neg_part (k := k) (c t))))).exists
  have e : ∑ t ∈ T, (indexWeight k (c t) : ℤ) = ∑ v ∈ S, ∑ t ∈ T, max (-v.ord2 (c t)) 0 := (Finset.sum_congr rfl fun t m => (finsum_neg_part_ord_eq_degree (c t)).symm.trans (hHomRest t m)).trans Finset.sum_comm
  have q : (∑ v ∈ S, if ¬ IsAdapted J v.val x then 1 else 0 : ℤ) ≤ count2 k J x := by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    exact Int.ofNat_le.2 (ncard_le_ncard (fun v m => (Finset.mem_filter.1 m).2) f2)
  have p : (0 : ℤ) ≤ A * m := by positivity
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left q p) _)
  rw [height_eq_finsum_ord_sub f 1, height_eq_finsum_ord_sub a 1, height_eq_finsum_ord_sub x (x j₀), s1, s2, hHomF, hHomA, e]
  simp only [Finset.mul_sum S, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hStepAux5 : ∀ t ∈ T, 0 ≤ max (-v.ord2 (c t)) 0 := fun _ _ => le_max_right _ _
  have g : -v.ord2 (j (b v)) ≤ adjustedPoleOrder (j (b v)) (u (b v)) v + ∑ t ∈ T, max (-v.ord2 (c t)) 0 + if ¬ IsAdapted J v.val x then 1 else 0 := by
    have := Finset.sum_nonneg hStepAux5
    unfold adjustedPoleOrder
    split_ifs with y y' <;> try omega
    obtain ⟨t, m, w⟩ : ∃ t ∈ T, v.ord2 (c t) < 0 := by
      by_contra! n
      exact y.elim fun i z => z ((h v).1 n (by tauto) i)
    have := Finset.single_le_sum hStepAux5 m
    omega
  have := mul_le_mul_of_nonneg_left g p
  have := (h v).2
  rw [v.order_one6]
  linarith
end HeightBounds16
theorem fin {A m C C' g h h' n : ℕ} {f a x l : ℤ} {ε z : ℝ} (hAPos10 : 0 < A) (m0 : 0 < m) (e : 1 ≤ ε * A) (x0 : 0 ≤ x) (hh : h' ≤ h) (c : m * C + m + 1 ≤ C')
    (h1 : A * f ≤ A * a + A * m * l + x + (A * m + 1) * (h : ℤ) + A * m * n) (h2 : (l : ℝ) ≤ ε / m * z + C * (g + h')) : (f : ℝ) ≤ m * n + a + ε * (x + z) + C' * (g + h) := by
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast hAPos10
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have h1 : (A * f : ℝ) ≤ A * a + A * m * l + x + (A * m + 1) * h + A * m * n := by exact_mod_cast h1
  have hh : (h' : ℝ) ≤ h := by exact_mod_cast hh
  have c : (m * C + m + 1 : ℝ) ≤ C' := by exact_mod_cast c
  have h3 : (m * l : ℝ) ≤ ε * z + m * C * (g + h) := by
    have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hh _) C.cast_nonneg) _)) m1.le
    rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ m1.ne', ← mul_assoc] at this
  have h4 := mul_le_mul_of_nonneg_right e (Int.cast_nonneg (R := ℝ) x0)
  have h5 := mul_le_mul_of_nonneg_right A1 h.cast_nonneg
  have hMulLe := mul_le_mul_of_nonneg_left h3 A.cast_nonneg
  have h7 := mul_le_mul_of_nonneg_right c (add_nonneg g.cast_nonneg h.cast_nonneg)
  have hProdNonneg : (0 : ℝ) ≤ (m + 1) * g := by positivity
  have hFLe : (f : ℝ) ≤ a + (ε * z + m * C * (g + h)) + ε * x + (m + 1) * h + m * n := le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le A1)
  linarith

theorem log_form_height_bound_of_local_bounds (hLocalJac : PartialHomomorphisms.LocalLogJacobianWitness) (hCompact2 : PartialHomomorphisms.ValuationCompactnessAndBounds) (hOrderComparison2 : PartialHomomorphisms.WeightedOrderComparison) (hCurveJac : PartialHomomorphisms.CurveLogJacobianBound) : PartialHomomorphisms.LogFormSpecializationHeightBound := by
  classical
  intro Ω R _ _ _ _ n z D co ι α _ _ J x j₀ hj x0 m m0 a a0 s f hf ε e0
  obtain ⟨A, hA⟩ := exists_nat_gt ε⁻¹
  have hAPos10 : 0 < A := Nat.cast_pos.1 ((inv_pos.2 e0).trans hA)
  have : Nonempty α := (Function.ne_iff.1 a0).nonempty
  have : Nonempty ι := ⟨j₀⟩
  choose U T hU using fun i => embedInterval (Ω := Ω) hCompact2 J x (fun β : {u : Fin n → R // logJacobianDet2 D u ≠ 0} => β.1) (f i ^ A * x j₀)
    (fun β (q : α × ι) => (a q.1 * logJacobianDet2 D β.1 ^ m) ^ A * x q.2) fun O o => by
      obtain ⟨u, u0, u1, huProp⟩ := hLocalJac Ω R n z D co ι α J x j₀ hj x0 m m0 a a0 (f i) (hf i) A hAPos10 O o
      obtain ⟨l, e⟩ := exists_valuation_eq_coordinate_value O a
      obtain ⟨l', e'⟩ := exists_valuation_eq_coordinate_value O x
      exact ⟨⟨u, u0⟩, u1, (l, l'), huProp.trans_eq (by simp only [e, e', map_mul, map_pow])⟩
  obtain ⟨G₀, T₀, C, H⟩ := hCurveJac Ω R n z D co (Σ i, U i) (fun β => β.2.1.1) (fun β => β.2.1.2) (ε / m) (by positivity)
  obtain ⟨T', t0, t1⟩ : ∃ T' : Finset Ω, T₀ ⊆ T' ∧ ∀ i, T i ⊆ T' :=
    ⟨T₀ ∪ Finset.univ.biUnion T, Finset.subset_union_left, fun i => (Finset.subset_biUnion_of_mem T (Finset.mem_univ i)).trans Finset.subset_union_right⟩
  obtain ⟨G, hStepAux5, g1⟩ := exists_superset_with_inverses (((finite_range x).union ((finite_range a).union (finite_range f))).union ((T'.finite_toSet.image (algebraMap Ω R)).union
    ((finite_range fun β : Σ i, U i => logJacobianDet2 D β.2.1.1).union (finite_range fun q : (Σ i, U i) × Fin n => q.1.2.1.1 q.2)))) G₀
  have hxGood : ∀ i, x i ∈ adjoinInvSubmonoid G := fun i => g1 _ (.inl (.inl ⟨i, rfl⟩))
  have ga : ∀ i, a i ∈ adjoinInvSubmonoid G := fun i => g1 _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have hfGood : ∀ i, f i ∈ adjoinInvSubmonoid G := fun i => g1 _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have gc : ∀ c ∈ T', algebraMap Ω R c ∈ adjoinInvSubmonoid G := fun c m => g1 _ (.inr (.inl ⟨c, m, rfl⟩))
  have gj : ∀ i, ∀ β ∈ U i, logJacobianDet2 D β.1 ∈ adjoinInvSubmonoid G := fun i β m => g1 _ (.inr (.inr (.inl ⟨⟨i, β, m⟩, rfl⟩)))
  have hBetaGood : ∀ i, ∀ β ∈ U i, ∀ j, β.1 j ∈ adjoinInvSubmonoid G := fun i β m j => g1 _ (.inr (.inr (.inr ⟨(⟨i, β, m⟩, j), rfl⟩)))
  refine ⟨G, T', m * C + m + 1, fun k E _ _ _ _ _ _ p hp => ?_⟩
  obtain ⟨-, p1, pm, pp, hpProp⟩ := hom hp
  have n1 := ht_nonneg (k := k) (p ∘ x)
  rcases eq_or_ne (p ∘ f) 0 with hZero42 | hZero42
  · have n1 : (0 : ℝ) ≤ ArithmeticBackground.ht k (p ∘ x) := Int.cast_nonneg n1
    have hHeightNonneg22 : (0 : ℝ) ≤ ArithmeticBackground.ht k (p ∘ a) := Int.cast_nonneg (ht_nonneg _)
    simp only [hZero42, ArithmeticBackground.ht, minOrd_zero, neg_zero, finsum_zero, Int.cast_zero] at n1 hHeightNonneg22 ⊢
    positivity
  have : ∀ v : IndexSet k E, ∃ β : Σ i, U i, ((∀ t ∈ T', 0 ≤ v.ord2 (p (algebraMap Ω R t))) → IsAdapted J v.val (p ∘ x) → ∀ i, v.ord2 (p (β.2.1.1 i)) = 0) ∧
      A * (v.placeOrder3 (p ∘ a) + m * v.ord2 (p (logJacobianDet2 D β.2.1.1))) + v.placeOrder3 (p ∘ x) ≤ A * v.placeOrder3 (p ∘ f) + v.ord2 (p (x j₀)) + ∑ t ∈ T', max (-v.ord2 (p (algebraMap Ω R t))) 0 := fun v => by
    obtain ⟨i, i0, hiVal⟩ := v.exists_coord_attaining_minOrd hZero42
    obtain ⟨O, e⟩ := exists_valuation_subring_preserving_order hOrderComparison2 hp v.val
    obtain ⟨β, hMem142, hBetaProp, c, c1, q, w⟩ := hU i O
    refine ⟨⟨i, β, hMem142⟩, fun y o j => ?_, ?_⟩
    · have := hBetaProp (fun c m => by
        rw [← O.valuation_le_one_iff, ← map_one O.valuation, e _ (gc c (t1 i m)) _ (one_mem _), p1, map_one]
        exact v.ordGe_zero_iff.1 (v.ordGe_iff.2 (.inr (y c (t1 i m))))) (o.imp fun l w => ⟨w.1, fun l' => (e _ (hxGood l') _ (hxGood l)).2 (w.2 l')⟩) j
      rw [← map_one O.valuation] at this
      have := le_antisymm ((e _ (hBetaGood i β hMem142 j) _ (one_mem _)).1 this.le) ((e _ (one_mem _) _ (hBetaGood i β hMem142 j)).1 this.ge)
      rw [IndexSet.ord2, this, p1, map_one, WithZero.log_one, neg_zero]
    have c2 : algebraMap Ω R c ∈ adjoinInvSubmonoid G := c1.elim (fun u => by rw [u, map_one]; exact one_mem _) fun u => gc c (t1 i u)
    have hNegValLe : -v.ord2 (p (algebraMap Ω R c)) ≤ ∑ t ∈ T', max (-v.ord2 (p (algebraMap Ω R t))) 0 := c1.elim
      (fun u => by rw [u, map_one, p1, v.order_one6]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _) fun u => (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun t => max (-v.ord2 (p (algebraMap Ω R t))) 0) (fun _ _ => le_max_right _ _) (t1 i u))
    have hPowMem := pow_mem (gj i β hMem142) m
    have hMulMem := mul_mem (ga q.1) hPowMem
    have hProdMem := mul_mem (pow_mem hMulMem A) (hxGood q.2)
    have w := (e _ (mul_mem (pow_mem (hfGood i) A) (hxGood j₀)) _ (mul_mem c2 hProdMem)).1 w
    rw [pm _ (pow_mem (hfGood i) A) _ (hxGood j₀), pp _ (hfGood i), pm _ c2 _ hProdMem, pm _ (pow_mem hMulMem A) _ (hxGood q.2), pp _ hMulMem, pm _ (ga q.1) _ hPowMem, pp _ (gj i β hMem142)] at w
    have := order_bound_of_valuation_product_le v (a := p ∘ a) (x := p ∘ x) i0 (hpProp _ (hxGood j₀) x0) hAPos10 w
    rw [← hiVal]
    dsimp only at this ⊢
    linarith
  choose b hb using this
  have h1 := height_bound_of_local_estimates2 hj (x := p ∘ x) (hpProp _ (hxGood j₀) x0) (p ∘ f) (p ∘ a) (fun β : Σ i, U i => p (logJacobianDet2 D β.2.1.1)) (fun β => p ∘ β.2.1.1) T' (fun t => p (algebraMap Ω R t)) A m b hb
  rw [← Nat.cast_sum] at h1
  exact fin hAPos10 m0 ((inv_le_iff_one_le_mul₀' e0).1 hA.le) n1 (Finset.sum_le_sum_of_subset t0) le_rfl h1 (H k E p (mono hp hStepAux5) b)
end PartialHomomorphisms.LogFormHeightTransfer
