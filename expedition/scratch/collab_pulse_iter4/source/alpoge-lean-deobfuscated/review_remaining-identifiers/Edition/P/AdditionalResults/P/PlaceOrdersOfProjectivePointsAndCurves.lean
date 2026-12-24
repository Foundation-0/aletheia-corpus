/- Reading edition
Develops vanishing orders of homogeneous forms at places of function fields, bounds counts
of vanishing places by degree times height, and attaches to each generic plane point a
prime curve equation of degree equal to its height.
-/

import P.AdditionalResults.P.PlaceRestrictionAndProductFormula
import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration

namespace ArithmeticBackground
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

section
variable {Φ : Type} [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι]
def IndexSet.norm (v : IndexSet k Φ) (y : ι → Φ) : ι → Φ := v.uniformizer ^ (-v.placeOrder3 y) • y
def IndexSet.VanishesToOrder (v : IndexSet k Φ) (y : ι → Φ) (A : MvPolynomial ι k) (n : ℤ) : Prop := v.OrderGE (aeval (v.norm y) A) n
def IndexSet.orthogonalCore (v : IndexSet k Φ) (y : ι → Φ) (x : ι → k) : Prop :=
  x ≠ 0 ∧ ∃ c : Φ, ∀ i, v.OrderGE (c * y i - algebraMap k Φ (x i)) 1

variable {v : IndexSet k Φ} {y : ι → Φ} {A B : MvPolynomial ι k} {m n : ℤ}
theorem IndexSet.ordGe_mul_iff {c u : Φ} (hc : c ≠ 0) : v.OrderGE (c * u) n ↔ v.OrderGE u (n - v.ord2 c) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.ordGe_iff_le_ord (mul_ne_zero hc hu), v.ordGe_iff_le_ord hu, v.order_mul6 hc hu]; omega
theorem IndexSet.minOrd_eq_of_attained {i : ι} (h : ∀ j, v.OrderGE (y j) n) (hi : ¬ v.OrderGE (y i) (n + 1)) : v.placeOrder3 y = n := by
  obtain ⟨j, h1, h2⟩ := v.exists_coord_attaining_minOrd (y := y) fun e => hi (by simp [e])
  have := (v.ordGe_iff_le_ord h1).1 (h j)
  have : ¬ n + 1 ≤ v.placeOrder3 y := fun e => hi ((v.ordGe_minOrd y i).mono e)
  omega
theorem IndexSet.norm_coord_integral (v : IndexSet k Φ) (y : ι → Φ) (i : ι) : v.OrderGE (v.norm y i) 0 :=
  (IndexSet.ordGe_mul_iff (zpow_ne_zero _ v.uniformizer_ne_zero3)).2 (by simpa using v.ordGe_minOrd y i)
omit [Fintype ι] in
theorem IndexSet.aeval_close_of_coords_close {x : ι → k} (h : ∀ i, v.OrderGE (y i - algebraMap k Φ (x i)) 1) (A : MvPolynomial ι k) :
    v.OrderGE (aeval y A - algebraMap k Φ (eval x A)) 1 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using hp.add hq
  | mul_X p i hp =>
    have h0 : v.OrderGE (y i) 0 := by simpa using ((h i).mono zero_le_one).add (v.ordGe_zero_algebraMap (x i))
    have h1 := ((hp.mul h0).mono (m := 1) (by norm_num)).add ((h i).smul (eval x p))
    convert h1 using 1
    simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]
    ring
omit [Fintype ι] in
theorem proportional_of_linear_kernel {x x' : ι → k} (hx : x ≠ 0)
    (h : ∀ A : MvPolynomial ι k, A.IsHomogeneous 1 → eval x A = 0 → eval x' A = 0) : ∃ c : k, x' = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨x' i / x i, funext fun j => ?_⟩
  have h1 := h (C (x i) * X j - C (x j) * X i) ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
    (by simp [mul_comm])
  simp only [map_sub, map_mul, eval_C, eval_X] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h1
omit [Fintype ι] in
theorem algHom_aeval {L : Type} [CommRing L] [Algebra k L] (φ : Φ →ₐ[k] L) (y : ι → Φ) (A : MvPolynomial ι k) :
    φ (aeval y A) = aeval (fun i => φ (y i)) A := comp_aeval_apply y φ A
omit [Fintype ι] in
theorem exists_homogenization2 (G : MvPolynomial ι k) (b : ι) {D : ℕ} (hD : G.totalDegree ≤ D) : ∃ A : MvPolynomial ι k,
    A.IsHomogeneous D ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : ι → L), y b = 1 → aeval y A = aeval y G :=
  ⟨∑ n ∈ Finset.range (G.totalDegree + 1), X b ^ (D - n) * homogeneousComponent n G,
    IsHomogeneous.sum _ _ _ fun n hn => by
      have := (isHomogeneous_X_pow (R := k) b (D - n)).mul (homogeneousComponent_isHomogeneous n G)
      rwa [Nat.sub_add_cancel (by have := Finset.mem_range.1 hn; omega)] at this, fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp [hy]⟩
omit [Fintype ι] in
theorem exists_prime_factor_vanishing (y : ι → Φ) (A : MvPolynomial ι k) (h0 : A ≠ 0) (h : aeval y A = 0) :
    ∃ H, Prime H ∧ H ∣ A ∧ aeval y H = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ x hx => exact absurd h (hx.map _).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨p, hp, dvd_mul_right _ _, h⟩) fun h =>
      (ih ha h).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
theorem IndexSet.vanishesToOrder_zero (v : IndexSet k Φ) (y : ι → Φ) (A : MvPolynomial ι k) : v.VanishesToOrder y A 0 := IndexSet.OrderGE.aeval (v.norm_coord_integral y) A
theorem IndexSet.VanishesToOrder.mono (h : v.VanishesToOrder y A n) (hm : m ≤ n) : v.VanishesToOrder y A m := IndexSet.OrderGE.mono h hm
theorem IndexSet.VanishesToOrder.mul (hA : v.VanishesToOrder y A m) (hB : v.VanishesToOrder y B n) : v.VanishesToOrder y (A * B) (m + n) := by
  simpa only [IndexSet.VanishesToOrder, map_mul] using IndexSet.OrderGE.mul hA hB
theorem IndexSet.VanishesToOrder.of_dvd3 (hA : v.VanishesToOrder y A n) (h : A ∣ B) : v.VanishesToOrder y B n := by
  obtain ⟨D, rfl⟩ := h
  simpa using hA.mul (v.vanishesToOrder_zero y D)
theorem IndexSet.VanishesToOrder.of_const_mul_error (h : v.VanishesToOrder y (A * B) (m + n)) (hA : ¬ v.VanishesToOrder y A (m + 1)) : v.VanishesToOrder y B n := by
  rw [IndexSet.VanishesToOrder, map_mul] at h
  exact h.of_const_mul_error hA
theorem IndexSet.VanishesToOrder.of_pow_order_one {r : ℕ} (h : v.VanishesToOrder y (A ^ r) 1) : v.VanishesToOrder y A 1 := by
  by_contra h0
  induction r with
  | zero => simp [IndexSet.VanishesToOrder, IndexSet.ordGe_iff] at h
  | succ r ih => exact ih (IndexSet.VanishesToOrder.of_const_mul_error (m := 0) (by rwa [← pow_succ', zero_add]) (by rwa [zero_add]))
theorem IndexSet.vanishes_iff_zero_or_le_order {r : ℕ} (hA : A.IsHomogeneous r) : v.VanishesToOrder y A n ↔ v.OrderGE (aeval y A) (r * v.placeOrder3 y + n) := by
  rw [IndexSet.VanishesToOrder, IndexSet.norm, aeval_smul_of_is_homogeneous hA, IndexSet.ordGe_mul_iff (pow_ne_zero _ (zpow_ne_zero _ v.uniformizer_ne_zero3)),
    show n - _ = r * v.placeOrder3 y + n by simp; ring]
theorem IndexSet.orthogonalCore.vanishes_iff_zero_or_le_order {x : ι → k} (h : v.orthogonalCore y x) {r : ℕ} (hA : A.IsHomogeneous r) :
    v.VanishesToOrder y A 1 ↔ eval x A = 0 := by
  obtain ⟨hx, c, hc⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ j, v.OrderGE ((c • y) j) 0 := fun j => by simpa using ((hc j).mono zero_le_one).add (v.ordGe_zero_algebraMap (x j))
  have h2 : ¬ v.OrderGE ((c • y) i) (0 + 1) := fun h =>
    hi (v.ordGe_one_algebraMap_iff.1 (by simpa using IndexSet.OrderGE.sub2 (n := 1) h (hc i)))
  have h3 : c ≠ 0 := by rintro rfl; simp at h2
  have h4 : y ≠ 0 := by rintro rfl; simp at h2
  have h5 := (v.minOrd_smul h4 h3).symm.trans (IndexSet.minOrd_eq_of_attained h1 h2)
  have hMul := IndexSet.aeval_close_of_coords_close (y := c • y) hc A
  rw [IndexSet.vanishes_iff_zero_or_le_order hA, show r * v.placeOrder3 y + 1 = 1 - v.ord2 (c ^ r) by rw [IndexSet.order_pow_mul]; linear_combination r * h5,
    ← IndexSet.ordGe_mul_iff (pow_ne_zero _ h3), ← aeval_smul_of_is_homogeneous hA, ← v.ordGe_one_algebraMap_iff]
  exact ⟨fun h => by simpa using h.sub2 hMul, fun h => by simpa using hMul.add h⟩
theorem IndexSet.orthogonalCore.unique2 {x x' : ι → k} (h : v.orthogonalCore y x) (h' : v.orthogonalCore y x') : ∃ c : k, x' = c • x := proportional_of_linear_kernel h.1 fun _ hA h0 => (h'.vanishes_iff_zero_or_le_order hA).1 ((h.vanishes_iff_zero_or_le_order hA).2 h0)
variable [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ]
theorem IndexSet.exists_lift_of_ne_zero (v : IndexSet k Φ) (hy : y ≠ 0) : ∃ x, v.orthogonalCore y x := by
  choose x hx using fun i => v.exists_const_order_sub_ge_one (v.norm_coord_integral y i)
  refine ⟨x, ?_, _, hx⟩
  rintro rfl
  obtain ⟨i, h1, h2⟩ := v.exists_coord_attaining_minOrd hy
  have h3 := hx i
  rw [Pi.zero_apply, map_zero, sub_zero, IndexSet.norm, Pi.smul_apply, smul_eq_mul,
    IndexSet.ordGe_mul_iff (zpow_ne_zero _ v.uniformizer_ne_zero3), v.ordGe_iff_le_ord h1, h2] at h3
  simp at h3
theorem support_neg_finite (y : ι → Φ) : (Function.support fun v : IndexSet k Φ => -v.placeOrder3 y).Finite :=
  (finite_minOrd_ne_zero y).subset fun _ hWitness => neg_ne_zero.1 hWitness
theorem sum_orders_le_degree_mul_height {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (IndexSet k Φ)) (n : IndexSet k Φ → ℤ)
    (hS : ∀ v ∈ S, v.VanishesToOrder y A (n v)) : ∑ v ∈ S, n v ≤ r * ht k y := by
  classical
  have h1 : ∀ (v : IndexSet k Φ) (m : ℤ), v.VanishesToOrder y A m → m ≤ v.ord2 (aeval y A) + r * -v.placeOrder3 y := fun v m h => by
    linarith [(v.ordGe_iff_le_ord h0).1 ((IndexSet.vanishes_iff_zero_or_le_order hA).1 h)]
  have e1 := finsum_ord_eq_zero (k := k) (aeval y A)
  set T := S ∪ ((finite_ord_ne_zero (k := k) (aeval y A)).toFinset ∪ (support_neg_finite (k := k) y).toFinset) with hT
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v hWitness => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hWitness)))] at e1
  rw [ht, finsum_eq_sum_of_support_subset (s := T) _ fun v hWitness => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hWitness))), Finset.mul_sum]
  refine ((Finset.sum_le_sum fun v hWitness => h1 v _ (hS v hWitness)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T) Finset.subset_union_left fun v _ _ => h1 v 0 (v.vanishesToOrder_zero y A))).trans_eq ?_
  rw [Finset.sum_add_distrib, e1, zero_add]
theorem minOrd_map_eq_degree_mul {N : ℕ} (f : HomogeneousSelfMap k N) {y : Fin (N + 1) → Φ} (hy : y ≠ 0) (v : IndexSet k Φ) :
    v.placeOrder3 (f.map_mem2 y) = f.d * v.placeOrder3 y := by
  obtain ⟨x, hx⟩ := v.exists_lift_of_ne_zero hy
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (f.hSolutions x h)
  exact IndexSet.minOrd_eq_of_attained (i := i) (fun j => ((IndexSet.vanishes_iff_zero_or_le_order (f.hom j)).1 (v.vanishesToOrder_zero y _)).mono (add_zero _).ge)
    fun h => hi ((hx.vanishes_iff_zero_or_le_order (f.hom i)).1 ((IndexSet.vanishes_iff_zero_or_le_order (f.hom i)).2 h))
theorem minOrd_comp_eq_ramIndex_mul {L : Type} [Field L] [Algebra k L] [OneVariableFunctionField k L] (φ : Φ →ₐ[k] L) (w : IndexSet k L) (hy : y ≠ 0) :
    w.placeOrder3 (fun i => φ (y i)) = ramificationBound φ w * (upper_companion φ w).placeOrder3 y := by
  obtain ⟨i, h1, h2⟩ := (upper_companion φ w).exists_coord_attaining_minOrd hy
  refine IndexSet.minOrd_eq_of_attained (i := i) (fun j => (ordGe_map_iff φ w _ _).2 (IndexSet.ordGe_minOrd _ y j)) fun h => ?_
  rw [w.ordGe_iff_le_ord ((map_ne_zero φ).2 h1), order_map, h2] at h
  omega
theorem card_vanishing_places_le {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (IndexSet k Φ))
    (hS : ∀ v ∈ S, v.VanishesToOrder y A 1) : (S.card : ℤ) ≤ r * ht k y := by
  simpa using sum_orders_le_degree_mul_height hA h0 S (fun _ => 1) hS
theorem finite_vanishing_places {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) : {v : IndexSet k Φ | v.VanishesToOrder y A 1}.Finite := by
  by_contra h
  obtain ⟨S, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h ((r * ht k y).toNat + 1)
  have := card_vanishing_places_le hA h0 S fun v hWitness => h1 hWitness
  omega
end

structure CoordinateFamily (k : Type) [Field k] (N : ℕ) : Type 1 where
  Φ : Type
  [field : Field Φ]
  [algebra : Algebra k Φ]
  [wittAlgebra : OneVariableFunctionField k Φ]
  y : Fin (N + 1) → Φ
  b : Fin (N + 1)
  one : y b = 1
  gen : adjoin k (Set.range y) = ⊤

attribute [instance] CoordinateFamily.field CoordinateFamily.algebra CoordinateFamily.wittAlgebra

theorem CoordinateFamily.coords_ne_zero2 {N : ℕ} (P : CoordinateFamily k N) : P.y ≠ 0 := fun h => one_ne_zero (P.one.symm.trans (congrFun h _))
structure Over {N : ℕ} (f : HomogeneousSelfMap k N) (P' P : CoordinateFamily k N) where
  φ : P.Φ →ₐ[k] P'.Φ
  c : P'.Φ
  eq : ∀ i, φ (P.y i) = c * f.map_mem2 P'.y i

variable [IsAlgClosed k] [CharZero k]

namespace Over
variable {N : ℕ} {f g : HomogeneousSelfMap k N} {P'' P' P : CoordinateFamily k N}
def comp (o' : Over f P'' P') (o : Over g P' P) : Over (f.comp2 g) P'' P where
  φ := o'.φ.comp o.φ
  c := o'.φ o.c * o'.c ^ g.d
  eq := fun i => by
    have h : (fun j => o'.φ (P'.y j)) = o'.c • f.map_mem2 P''.y := funext o'.eq
    rw [AlgHom.comp_apply, o.eq, map_mul, HomogeneousSelfMap.map_mem2, algHom_aeval, h, aeval_smul_of_is_homogeneous (g.hom i), HomogeneousSelfMap.comp_eval2, mul_assoc]
    rfl
variable (o : Over f P' P)
omit [IsAlgClosed k] [CharZero k] in
theorem map_coords_eq_smul : (fun i => o.φ (P.y i)) = o.c • f.map_mem2 P'.y := funext o.eq
omit [IsAlgClosed k] [CharZero k] in
theorem scale_ne_zero : o.c ≠ 0 := fun h => by simpa [P.one, h] using o.eq P.b
theorem vanishesToOrder_pull_iff {A : ArithmeticCompatibleForms k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : IndexSet k P'.Φ) (n : ℤ) :
    w.VanishesToOrder P'.y (f.pull A) n ↔ w.OrderGE (o.φ (aeval ((upper_companion o.φ w).norm P.y) A)) n := by
  have h1 := minOrd_comp_eq_ramIndex_mul o.φ w P.coords_ne_zero2
  rw [o.map_coords_eq_smul, w.minOrd_smul (f.eval_ne_zero P'.coords_ne_zero2) o.scale_ne_zero, minOrd_map_eq_degree_mul f P'.coords_ne_zero2] at h1
  rw [IndexSet.vanishes_iff_zero_or_le_order (f.pull_is_homogeneous hA), f.aeval_pull, IndexSet.norm, aeval_smul_of_is_homogeneous hA, map_mul,
    IndexSet.ordGe_mul_iff ((map_ne_zero _).2 (pow_ne_zero _ (zpow_ne_zero _ (IndexSet.uniformizer_ne_zero3 _)))), algHom_aeval, o.map_coords_eq_smul,
    aeval_smul_of_is_homogeneous hA, IndexSet.ordGe_mul_iff (pow_ne_zero _ o.scale_ne_zero), order_map]
  refine iff_of_eq (congrArg _ ?_)
  simp only [IndexSet.order_pow_mul, IndexSet.order_zpow2, IndexSet.ord_uniformizer, Nat.cast_mul]
  linear_combination r * h1
theorem ht_eq_logHouse : growthRate o.φ * ht k P.y = f.d * ht k P'.y := by
  rw [← ht_map_eq_growth_rate_mul, o.map_coords_eq_smul, height_smul _ o.scale_ne_zero, ht, ht]
  simp only [minOrd_map_eq_degree_mul f P'.coords_ne_zero2, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (f.d : ℤ)).map_finsum (support_neg_finite P'.y)).symm
include o in
theorem homogeneous_aeval_eq_zero_iff {A : ArithmeticCompatibleForms k N} {r : ℕ} (hA : A.IsHomogeneous r) :
    aeval P'.y (f.pull A) = 0 ↔ aeval P.y A = 0 := by
  rw [← map_eq_zero o.φ, algHom_aeval, o.map_coords_eq_smul, aeval_smul_of_is_homogeneous hA, f.aeval_pull,
    mul_eq_zero_iff_left (pow_ne_zero _ o.scale_ne_zero)]
theorem vanishes_iff_zero_or_le_order {A : ArithmeticCompatibleForms k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : IndexSet k P'.Φ) (n : ℤ) :
    w.VanishesToOrder P'.y (f.pull A) (ramificationBound o.φ w * n) ↔ (upper_companion o.φ w).VanishesToOrder P.y A n := (o.vanishesToOrder_pull_iff hA w _).trans (ordGe_map_iff _ _ _ _)
theorem vanishes_pull_iff_lower {A : ArithmeticCompatibleForms k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : IndexSet k P'.Φ) :
    w.VanishesToOrder P'.y (f.pull A) 1 ↔ (upper_companion o.φ w).VanishesToOrder P.y A 1 := (o.vanishesToOrder_pull_iff hA w _).trans (ordGe_one_map_iff _ _ _)
theorem orthogonal_core_map {w : IndexSet k P'.Φ} {x : Fin (N + 1) → k} (h : w.orthogonalCore P'.y x) :
    (upper_companion o.φ w).orthogonalCore P.y (f.map_mem2 x) := by
  obtain ⟨z, hz⟩ := (upper_companion o.φ w).exists_lift_of_ne_zero P.coords_ne_zero2
  obtain ⟨c, hc⟩ := proportional_of_linear_kernel (x' := f.map_mem2 x) hz.1 fun A hA h0 => (f.aeval_pull x A).symm.trans
    ((h.vanishes_iff_zero_or_le_order (f.pull_is_homogeneous hA)).1 ((o.vanishes_pull_iff_lower hA w).2 ((hz.vanishes_iff_zero_or_le_order hA).2 h0)))
  obtain ⟨-, a, ha⟩ := hz
  refine ⟨f.eval_ne_zero h.1, c • a, fun i => ?_⟩
  simpa [hc, Algebra.smul_def, mul_sub, mul_assoc] using (ha i).smul c
end Over

namespace CoordinateFamily
theorem exists_transcendental_coord {N : ℕ} (P : CoordinateFamily k N) : ∃ i, Transcendental k (P.y i) := by
  by_contra h
  obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := P.Φ)
  have h1 : adjoin k (Set.range P.y) ≤ ⊥ := adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => by
    by_contra h2
    exact h ⟨i, ArithmeticBackground.transcendental_iff_ne_algebra_map.2 fun c hc => h2 (IntermediateField.mem_bot.2 ⟨c, hc.symm⟩)⟩)
  rw [P.gen] at h1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (IntermediateField.mem_top (x := t)))
  exact ArithmeticBackground.transcendental_iff_ne_algebra_map.1 ht c hc.symm
variable (P : CoordinateFamily k 2)
theorem exists_relation_not_divisible {β : ArithmeticCompatibleForms k 2} {e : ℕ} (he : ht k P.y = e) (hβ : CoordDual β) (h : e < β.totalDegree) :
    ∃ (A : ArithmeticCompatibleForms k 2) (r : ℕ), A.IsHomogeneous r ∧ aeval P.y A = 0 ∧ ¬ β ∣ A := by
  obtain ⟨v⟩ : Nonempty (IndexSet k P.Φ) := by
    obtain ⟨i, hi⟩ := P.exists_transcendental_coord
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := finsum_pos_part_ord_eq_degree (k := k) (P.y i)
    rw [finsum_of_isEmpty] at h1
    exact (index_weight_pos_of_transcendental hi).ne (by exact_mod_cast h1)
  obtain ⟨A, a1, a2⟩ := exists_independent_forms_mod hβ (β.totalDegree * e + 2)
  obtain ⟨c, c0, hc⟩ := exists_combination_high_order (fun i => aeval (v.norm P.y) (A i)) {v}
    ((β.totalDegree * e + 2 + β.totalDegree) * e + 1) (fun w hw i => by
      rw [Finset.mem_singleton.1 hw]; exact v.vanishesToOrder_zero _ _) (by
      rw [Finset.card_singleton, Fintype.card_fin]
      have := Nat.mul_le_mul_right (β.totalDegree * e + 2) (show e + 1 ≤ _ from h)
      linarith)
  have hA := IsHomogeneous.sum Finset.univ (fun i => c i • A i) _ fun i _ =>
    (homogeneousSubmodule _ k _).smul_mem (c i) (a1 i)
  refine ⟨_, _, hA, by_contra fun h0 => ?_, fun h => c0 (a2 c h)⟩
  have h1 := sum_orders_le_degree_mul_height hA h0 {v} (fun _ => ((β.totalDegree * e + 2 + β.totalDegree) * e + 1 : ℕ)) fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    simpa only [IndexSet.VanishesToOrder, map_sum, map_smul] using hc v (Finset.mem_singleton_self v)
  rw [Finset.sum_singleton, he] at h1
  push_cast at h1
  linarith
theorem ht_le_total_degree_of_aeval_eq_zero {H : ArithmeticCompatibleForms k 2} (hH : CoordDual H) (h0 : aeval P.y H = 0) : ht k P.y ≤ H.totalDegree := by
  classical
  obtain ⟨c, -, hc⟩ := exists_linear_combination_realizing_ht (k := k) P.y P.one
  have hT : (∑ i, C (c i) * X i : ArithmeticCompatibleForms k 2).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have eT : aeval P.y (∑ i, C (c i) * X i : ArithmeticCompatibleForms k 2) = ∑ i, c i • P.y i := by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : ArithmeticCompatibleForms k 2) = T at hT eT
  generalize ∑ i, c i • P.y i = t at hc eT
  rw [← hc, Nat.cast_le]
  by_contra hlt
  have ht : Transcendental k t := ArithmeticBackground.transcendental_iff_ne_algebra_map.2 fun a ha => by
    have h1 := finsum_pos_part_ord_eq_degree (k := k) t
    conv_lhs at h1 => simp [ha]
    omega
  obtain ⟨ω, -, hω⟩ := exists_integral_linear_independent_powers ht
  have h1 : ∀ j, ∃ a b : ArithmeticCompatibleForms k 2, aeval P.y b ≠ 0 ∧ aeval P.y a = ω j * aeval P.y b := fun j => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff k P.y (ω j)).1 (P.gen ▸ IntermediateField.mem_top)
    by_cases hb : aeval P.y b = 0
    · exact ⟨0, 1, by simp, by simp [h, hb]⟩
    · exact ⟨a, b, hb, by rw [h, div_mul_cancel₀ _ hb]⟩
  choose a b base_specialization hab using h1
  choose A a1 a2 using fun j => exists_homogenization2 (a j * ∏ l ∈ Finset.univ.erase j, b l) P.b
    (Finset.le_sup (f := fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) (Finset.mem_univ j))
  generalize Finset.univ.sup (fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) = D at a1
  have eA : ∀ j, aeval P.y (A j) = ω j * ∏ l, aeval P.y (b l) := fun j => by
    rw [a2 j _ _ P.one, map_mul, hab, map_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun l => aeval P.y (b l)) (Finset.mem_univ j)]
  obtain ⟨n, hn⟩ : ∃ n, n = H.totalDegree * (D + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨z, z0, U, hU⟩ := exists_dependence_mod_form hH (n + D)
    (fun p : Fin n × Fin (indexWeight k t) => T ^ (p.1 : ℕ) * X P.b ^ (n - p.1) * A p.2) (fun p => by
      have := ((hT.pow p.1).mul (isHomogeneous_X_pow P.b (n - p.1))).mul (a1 p.2)
      rwa [one_mul, Nat.add_sub_cancel' p.1.2.le] at this) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := Nat.mul_le_mul_left n (show H.totalDegree + 1 ≤ indexWeight k t by omega)
      linarith)
  have h2 := congrArg (aeval P.y) hU
  simp only [map_sum, map_smul, map_mul, map_pow, aeval_X, P.one, one_pow, mul_one, eT, eA, h0, zero_mul] at h2
  refine z0 (funext (Fintype.linearIndependent_iff.1 (hω.comp (Prod.map (Fin.val : Fin n → ℕ) id)
    (Fin.val_injective.prodMap Function.injective_id)) z (mul_right_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => base_specialization l) ?_)))
  rw [Finset.sum_mul, zero_mul, ← h2]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_assoc]
theorem exists_prime_equation_of_degree_ht : ∃ H : ArithmeticCompatibleForms k 2, CoordDual H ∧ Prime H ∧ (H.totalDegree : ℤ) = ht k P.y ∧
    ∀ (A : ArithmeticCompatibleForms k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (ht_nonneg (k := k) P.y)
  obtain ⟨hHom, hSpec⟩ := CoordDual.of_homogeneous_ne_zero (isHomogeneous_X_pow (R := k) (0 : Fin 3) (e + 1))
    (pow_ne_zero _ (X_ne_zero _))
  obtain ⟨A, r, a1, a2, a3⟩ := P.exists_relation_not_divisible he hHom (by omega)
  have a0 : A ≠ 0 := fun h => a3 (h ▸ dvd_zero _)
  obtain ⟨H, h1, h2, h3⟩ := exists_prime_factor_vanishing P.y A a0 a2
  have hH := (CoordDual.of_homogeneous_ne_zero a1 a0).1.of_dvd3 h2
  have key : ∀ (A : ArithmeticCompatibleForms k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := fun A r hA =>
    ⟨fun h => by_contra fun hn => by
      obtain ⟨j, hj⟩ := P.exists_transcendental_coord
      obtain ⟨ρ, U, V, g1, g2⟩ := elim hH (CoordDual.of_homogeneous_ne_zero hA fun h => hn (h ▸ dvd_zero _)).1
        (h1.irreducible.isRelPrime_iff_not_dvd.2 hn) P.b j fun e => hj (by rw [← e, P.one]; exact isAlgebraic_one)
      exact hj ⟨ρ, g1, by rw [g2 _ P.y P.one, h3, h]; simp⟩, by rintro ⟨D, rfl⟩; simp [h3]⟩
  refine ⟨H, hH, h1, le_antisymm ?_ (P.ht_le_total_degree_of_aeval_eq_zero hH h3), key⟩
  by_contra hlt
  obtain ⟨A, r, a1, a2, a3⟩ := P.exists_relation_not_divisible he hH (by omega)
  exact a3 ((key A r a1).1 a2)
def H : ArithmeticCompatibleForms k 2 := P.exists_prime_equation_of_degree_ht.choose
def e : ℕ := P.H.totalDegree
theorem curveEq_isForm : CoordDual P.H := P.exists_prime_equation_of_degree_ht.choose_spec.1
theorem curveEq_prime : Prime P.H := P.exists_prime_equation_of_degree_ht.choose_spec.2.1
theorem evalExpand : (P.e : ℤ) = ht k P.y := P.exists_prime_equation_of_degree_ht.choose_spec.2.2.1
theorem homogeneous_aeval_eq_zero_iff {A : ArithmeticCompatibleForms k 2} {r : ℕ} (hA : A.IsHomogeneous r) : aeval P.y A = 0 ↔ P.H ∣ A :=
  P.exists_prime_equation_of_degree_ht.choose_spec.2.2.2 A r hA
theorem degree_pos4 : 0 < P.e := Nat.pos_of_ne_zero fun h => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 h
  have h2 := P.curveEq_prime
  rw [h1] at h2
  exact h2.not_unit ((isUnit_iff_ne_zero.2 fun h0 => h2.ne_zero (by rw [h0, map_zero])).map C)
theorem aeval_ne_zero_of_total_degree_lt {A : ArithmeticCompatibleForms k 2} (hA : CoordDual A) (h : A.totalDegree < P.e) : aeval P.y A ≠ 0 := fun h0 =>
  h.not_ge (totalDegree_le_of_dvd_of_isDomain ((P.homogeneous_aeval_eq_zero_iff hA.2).1 h0) hA.1)
theorem exists_place {x : Fin 3 → k} (hx : x ≠ 0) (h : eval x P.H = 0) : ∃ v : IndexSet k P.Φ, v.orthogonalCore P.y x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  have hz : ∀ (A : ArithmeticCompatibleForms k 2) (r : ℕ), A.IsHomogeneous r → aeval P.y A = 0 → aeval x A = 0 := fun A r hA h0 => by
    obtain ⟨D, rfl⟩ := (P.homogeneous_aeval_eq_zero_iff hA).1 h0
    rw [map_mul, show aeval x P.H = 0 from h, zero_mul]
  have hy : P.y i ≠ 0 := fun h0 => hi (by simpa using hz (X i) 1 (isHomogeneous_X k i) (by simpa using h0))
  obtain ⟨v, hWitness⟩ := exists_place_specializing ((P.y i)⁻¹ • P.y) ((x i)⁻¹ • x) (by
    by_contra hc
    have h1 : ∀ j, IsAlgebraic k ((P.y i)⁻¹ * P.y j) := fun j => by_contra fun h => hc ⟨j, h⟩
    obtain ⟨j, hj⟩ := P.exists_transcendental_coord
    have h2 := (h1 P.b).inv.mul (h1 j)
    rw [P.one, mul_one, inv_inv, mul_inv_cancel_left₀ hy] at h2
    exact hj h2) fun G hG => by
      obtain ⟨A, a1, a2⟩ := exists_homogenization2 G i le_rfl
      rw [← a2 _ _ (inv_mul_cancel₀ hy), aeval_smul_of_is_homogeneous a1, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hy))] at hG
      exact (a2 k ((x i)⁻¹ • x) (inv_mul_cancel₀ hi)).symm.trans (by rw [aeval_smul_of_is_homogeneous a1, hz A _ a1 hG, mul_zero])
  refine ⟨v, hx, x i • (P.y i)⁻¹, fun j => ?_⟩
  have h1 := (hWitness j).smul (x i)
  rwa [smul_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← smul_mul_assoc,
    Algebra.smul_def (x i) (algebraMap _ _ _), ← map_mul, mul_inv_cancel_left₀ hi] at h1
end CoordinateFamily

namespace Over
variable {f : HomogeneousSelfMap k 2} {P' P : CoordinateFamily k 2} (o : Over f P' P)
include o
theorem curveEq_dvd_pull : P'.H ∣ f.pull P.H := (P'.homogeneous_aeval_eq_zero_iff (f.pull_is_homogeneous P.curveEq_isForm.2)).1
  ((o.homogeneous_aeval_eq_zero_iff P.curveEq_isForm.2).2 ((P.homogeneous_aeval_eq_zero_iff P.curveEq_isForm.2).2 dvd_rfl))
theorem source_degree_le_degree_mul_target_degree : P'.e ≤ f.d * P.e := (totalDegree_le_of_dvd_of_isDomain o.curveEq_dvd_pull (f.pull_form_and_total_degree P.curveEq_isForm).1.1).trans_eq (f.pull_form_and_total_degree P.curveEq_isForm).2
theorem growth_rate_mul_degree_eq_degree_mul_degree : growthRate o.φ * P.e = f.d * P'.e := by
  have h := o.ht_eq_logHouse
  rw [← P.evalExpand, ← P'.evalExpand] at h
  exact_mod_cast h
theorem growthRate_le : growthRate o.φ ≤ f.d ^ 2 := Nat.le_of_mul_le_mul_right
  (o.growth_rate_mul_degree_eq_degree_mul_degree.trans_le ((Nat.mul_le_mul_left _ o.source_degree_le_degree_mul_target_degree).trans_eq (by ring))) P.degree_pos4
end Over

end
end ArithmeticBackground
