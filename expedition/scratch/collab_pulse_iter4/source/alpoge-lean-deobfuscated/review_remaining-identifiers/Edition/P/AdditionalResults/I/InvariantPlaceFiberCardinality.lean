/- Reading edition
Studies poles of regular functions on curve function fields, distinguishing cases with or
without simple-pole functions, and bounds the number of Galois-invariant places in a fiber
of a covering map.
-/

import P.AdditionalResults.R.ResidueCongruenceCalculusAtPlaces
import P.AdditionalResults.G.GaloisDescentForCurveParameters
import P.AdditionalResults.D.DynamicalHeightAndTorsionBounds
set_option autoImplicit false

namespace SupplementaryConditions.C
open ArithmeticBackground MvPolynomial TwoEmbeddingInterpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def PreperiodicCountBound (K : Type) [Field K] (de B : ℕ) : Prop :=
  ∀ (f : HomogeneousMap2 K de) (T : Finset (Option K)), (∀ x ∈ T, isPreperiodic3 f x) → T.card ≤ B
omit [NumberField K] in
theorem card_le_of_invariant_finite {de B : ℕ} (pp : PreperiodicCountBound K de B) (f : HomogeneousMap2 K de) {A : Set (Option K)} (hA : A.Finite)
    (h : ∀ x ∈ A, ∃ x' ∈ A, ∃ c : K, f.act2 (projCoords x) = c • projCoords x') (V : Finset (PrimeFieldClosure K))
    (hV : ∀ c ∈ V, ∃ a, some a ∈ A ∧ algebraMap K _ a = c) : V.card ≤ B := by
  classical
  choose! g g1 c g2 using h
  have c0 : ∀ x ∈ A, c x ≠ 0 := fun x hx e => by
    have h1 := g2 x hx
    rw [e, zero_smul] at h1
    have h2 : ∀ F, eval (projCoords x) F = 0 → aeval (up (projCoords x)) F = 0 := fun F s =>
      (algHom_aeval (Algebra.ofId K (PrimeFieldClosure K)) _ F).symm.trans ((map_eq_zero _).2 s)
    refine (f.hTrivialZero (up (projCoords x)) fun s => ?_).elim (· (h2 _ (congrFun h1 0))) (· (h2 _ (congrFun h1 1)))
    rcases x with _ | x
    exacts [one_ne_zero ((map_eq_zero _).1 (congrFun s 0)), one_ne_zero ((map_eq_zero _).1 (congrFun s 1))]
  have it : ∀ x ∈ A, ∀ n, g^[n] x ∈ A ∧ ∃ s : K, s ≠ 0 ∧ f.act2^[n] (projCoords x) = s • projCoords (g^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact ⟨hx, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a, s, s0, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨g1 _ a, s ^ de * c _, mul_ne_zero (pow_ne_zero _ s0) (c0 _ a), ?_⟩
      rw [mul_smul, ← g2 _ a]
      exact _root_.funext (Fin.forall_fin_two.2 ⟨aeval_smul_of_is_homogeneous f.homogeneousLeft s _, aeval_smul_of_is_homogeneous f.homogeneousRight s _⟩)
  choose! a a1 a2 using hV
  rw [← Finset.card_image_of_injOn (f := fun c => some (a c)) (s := V) fun c hc c' hc' e => by
    rw [← a2 c hc, Option.some.inj e, a2 c' hc']]
  refine pp f _ fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨m, n, lt, e⟩ := hA.exists_lt_map_eq_of_forall_mem fun n => (it _ (a1 b hb) n).1
  obtain ⟨s, s0, e1⟩ := (it _ (a1 b hb) m).2
  obtain ⟨t, t0, e2⟩ := (it _ (a1 b hb) n).2
  exact ⟨m, n, lt, t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [e1, e2, e, mul_smul, inv_smul_smul₀ s0]⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
theorem exists_minimal_pole_element (P : CoordinateFamily k 2) (O : IndexSet k P.Φ) : ∃ x, MinimalPoleFunction O x :=
  let ⟨_, h⟩ := exists_place_not_mem {O}
  (exists_prime_valuation_of_not_integral P (Finset.notMem_singleton.1 h)).imp fun _ e => e.1
theorem exists_regular_with_pole_order (P : CoordinateFamily k 2) (O : IndexSet k P.Φ) (l : ℕ) (h : 1 - (l : ℤ) < ratIndicator k P.Φ) : ∃ a, weightedSimplex O a ∧ O.ord2 a = -l :=
  let ⟨_, hx⟩ := exists_minimal_pole_element P O
  by_contra fun n => (ratIndicator_le_one_sub hx fun a _ r e => n ⟨a, r, e⟩).not_gt h
def NoSimplePole (P : CoordinateFamily k 2) : Prop := ∀ (O : IndexSet k P.Φ) a, weightedSimplex O a → O.ord2 a ≠ -1
theorem ratIndicator_eq_two_of_not {P : CoordinateFamily k 2} (h : ¬ NoSimplePole P) : ratIndicator k P.Φ = 2 := by
  by_contra n
  exact h fun O a r e => n (invariant_eq_two_of_simple_pole ⟨r, by omega, fun _ _ _ => by omega⟩ e)
theorem exists_simple_pole_of_not_reduced {P : CoordinateFamily k 2} (h : ¬ NoSimplePole P) (O : IndexSet k P.Φ) : ∃ x, MinimalPoleFunction O x ∧ O.ord2 x = -1 :=
  let ⟨a, r, e⟩ := exists_regular_with_pole_order P O 1 (by rw [ratIndicator_eq_two_of_not h]; norm_num)
  ⟨a, ⟨r, by omega, fun _ _ _ => by omega⟩, e⟩
theorem exists_degree_one_function {P : CoordinateFamily k 2} (h : ¬ NoSimplePole P) {v₀ v₁ : IndexSet k P.Φ} (ne : v₀ ≠ v₁) : ∃ u, MinimalPoleFunction v₁ u ∧ v₁.ord2 u = -1 ∧
    v₀.ord2 u = 1 ∧ ∀ v, v ≠ v₀ → v ≠ v₁ → v.ord2 u = 0 := by
  classical
  obtain ⟨x, h1, h2⟩ := exists_simple_pole_of_not_reduced h v₁
  obtain ⟨c, hc⟩ := v₀.exists_const_order_sub_ge_one (h1.reg _ ne)
  obtain ⟨a1, a2, a0⟩ := h1.sub2 c
  obtain ⟨T, t1, t2⟩ := exists_zero_places_sum_eq_degree (k := k) (x - algebraMap k _ c)
  rw [v₀.ordGe_iff_le_ord a0] at hc
  rw [a1.reg.compatible_pairing_sum_formula, a2, h2] at t2
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v₀).2 hc)
  refine ⟨_, a1, a2.trans h2, by omega, fun v b b' => ((dominatesIterates_iff_le_of_nonpos v le_rfl).1 (a1.reg v b')).eq_or_lt.elim Eq.symm fun l => ?_⟩
  have := Finset.add_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 l) ((t1 v₀).2 hc) b
  omega
theorem cubic_deriv_ne_zero_of_root {P : CoordinateFamily k 2} (n : NoSimplePole P) {O : IndexSet k P.Φ} {x y : P.Φ} {p q r : k} (hx : MinimalPoleFunction O x) (h2 : O.ord2 x = -2)
    (h3 : O.ord2 y = -3) (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (a : k)
    (hRootEq4 : a ^ 3 + p * a ^ 2 + q * a + r = 0) : 3 * a ^ 2 + 2 * p * a + q ≠ 0 := fun hDerivNe19 => by
  have hNeZero62 : y ≠ 0 := fun e => by simp [e] at h3
  have hMapEq := congrArg (algebraMap k P.Φ) hRootEq4
  have hMapRelEq := congrArg (algebraMap k P.Φ) hDerivNe19
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hMapEq hMapRelEq
  obtain ⟨-, hSubProp, hSubCond⟩ := hx.sub2 a
  have id : (y / (x - algebraMap k P.Φ a)) ^ 2 = x - algebraMap k P.Φ (-p - 2 * a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hSubCond)]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination e + hMapEq + (x - algebraMap k P.Φ a) * hMapRelEq
  refine n O (y / (x - algebraMap k P.Φ a)) (fun u hu => (dominatesIterates_iff_le_of_nonpos u le_rfl).2 ?_) (by rw [O.order_div2 hNeZero62 hSubCond]; omega)
  have := (dominatesIterates_iff_le_of_nonpos u le_rfl).1 ((hx.sub2 (-p - 2 * a)).1.reg u hu)
  rw [← id, u.order_pow_mul] at this
  omega
theorem eq_smul_of_valuations_eq {Φ : Type} [Field Φ] [Algebra k Φ] [OneVariableFunctionField k Φ] {a b : Φ} (O : IndexSet k Φ) (a0 : a ≠ 0) (base_specialization : b ≠ 0)
    (h : ∀ v, v ≠ O → v.ord2 a = v.ord2 b) : ∃ c : k, c ≠ 0 ∧ a = algebraMap k Φ c * b := by
  have h1 : weightedSimplex O (a / b) := fun v hWitness => (dominatesIterates_iff_le_of_nonpos v le_rfl).2 (by rw [v.order_div2 a0 base_specialization, h v hWitness, sub_self])
  have h2 := weightedSimplex.le (O := O) (a := b / a) fun v hWitness => (dominatesIterates_iff_le_of_nonpos v le_rfl).2 (by rw [v.order_div2 base_specialization a0, h v hWitness, sub_self])
  obtain ⟨c, e⟩ := h1.const (by rw [O.order_div2 base_specialization a0] at h2; rw [O.order_div2 a0 base_specialization]; omega)
  exact ⟨c, fun s => div_ne_zero a0 base_specialization (by rw [e, s, map_zero]), by rw [← e, div_mul_cancel₀ _ base_specialization]⟩
end

variable {P P' : CoordinateFamily (PrimeFieldClosure K) 2} {f : ArithmeticBackground.HomogeneousSelfMap (PrimeFieldClosure K) 2}
theorem Invariant2.reg2 {O : IndexSet (PrimeFieldClosure K) P.Φ} (hO : Invariant2 P O) {σ : PrimeFieldClosure K ≃ₐ[K] PrimeFieldClosure K} {τ : P.Φ →+* P.Φ} (t : AuxiliaryBounds P σ τ) {y : P.Φ}
    (h : weightedSimplex O y) : weightedSimplex O (τ y) := fun v hWitness => h (t.bracket2 v) fun e => hWitness (IndexSet.eq_of_regular_imp_regular fun u hu => by
  obtain ⟨u, rfl⟩ := t.surjective4 u
  rw [hO.dominatesIterates_map_iff t, ← e]
  exact hu)

theorem weierstrass_coeffs_galois_fixed (d : sectionDefect P') (n' : NoSimplePole P') {O : IndexSet (PrimeFieldClosure K) P'.Φ} {x y : P'.Φ} {p q r : PrimeFieldClosure K} (hOrderGood : Invariant2 P' O)
    (hx : FiniteCoords P' O x) (h2 : O.ord2 x = -2) (hy : weightedSimplex O y) (h3 : O.ord2 y = -3)
    (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (σ : PrimeFieldClosure K ≃ₐ[K] PrimeFieldClosure K) :
    σ p - p = 0 ∧ σ q - q = 0 ∧ σ r - r = 0 := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have hNeZero62 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨τ, t⟩ := d σ
  have e' := congrArg τ e
  simp only [map_add, map_mul, map_pow, t.1, hx.2 σ τ t] at e'
  have k1_2 : (τ y - y) * (τ y + y) = algebraMap _ _ (σ p - p) * x ^ 2 + ((σ q - q) • x + algebraMap _ _ (σ r - r)) := by
    simp only [Algebra.smul_def, map_sub]
    linear_combination e' - e
  generalize σ p - p = p', σ q - q = q', σ r - r = r' at k1_2
  have hCardLt3 : O.OrderGE (q' • x + algebraMap _ _ r') (-2) := ((h2 ▸ O.ordGe_ord_self x).smul q').add ((O.ordGe_zero_algebraMap r').mono (by omega))
  have hTwoBranch : p' ≠ 0 → O.ord2 ((τ y - y) * (τ y + y)) = -4 := fun s => by
    have s1 := O.order_mul6 ((map_ne_zero (algebraMap _ P'.Φ)).2 s) (pow_ne_zero 2 x0)
    rw [O.order_algebra_map, O.order_pow_mul, h2] at s1
    rw [k1_2, (order_add_eq_of_higher_order (mul_ne_zero ((map_ne_zero _).2 s) (pow_ne_zero 2 x0)) (hCardLt3.mono (by omega))).2]
    omega
  have hProductZero2 : (τ y - y) * (τ y + y) = 0 := by_contra fun s => by
    have r1 : weightedSimplex O (τ y - y) := fun v hWitness => (hOrderGood.reg2 t hy v hWitness).sub2 (hy v hWitness)
    have r2 : weightedSimplex O (τ y + y) := fun v hWitness => (hOrderGood.reg2 t hy v hWitness).add (hy v hWitness)
    have hyAtNegThree : O.OrderGE y (-3) := h3 ▸ O.ordGe_ord_self y
    have g1 := (dominatesIterates_iff_le_of_nonpos O (by omega)).1 (((hOrderGood.dominatesIterates_map_iff t _ _).2 hyAtNegThree).sub2 hyAtNegThree)
    have g2 := (dominatesIterates_iff_le_of_nonpos O (by omega)).1 (((hOrderGood.dominatesIterates_map_iff t _ _).2 hyAtNegThree).add hyAtNegThree)
    have hNotBothAtNegTwo : ¬ (O.OrderGE (τ y - y) (-2) ∧ O.OrderGE (τ y + y) (-2)) := fun z => by
      have hRootEq4 := (z.2.sub2 z.1).smul (2 : PrimeFieldClosure K)⁻¹
      rw [add_sub_sub_cancel, ← two_smul (PrimeFieldClosure K), inv_smul_smul₀ two_ne_zero, O.ordGe_iff_le_ord hNeZero62] at hRootEq4
      omega
    rw [dominatesIterates_iff_le_of_nonpos O (by omega), dominatesIterates_iff_le_of_nonpos O (by omega)] at hNotBothAtNegTwo
    have hMulProp := O.order_mul6 (left_ne_zero_of_mul s) (right_ne_zero_of_mul s)
    have := n' O _ r1
    have := n' O _ r2
    have := r1.le
    have := r2.le
    by_cases z : p' = 0
    · rw [z, map_zero, zero_mul, zero_add] at k1_2
      rw [← k1_2, O.ordGe_iff_le_ord s] at hCardLt3
      omega
    · have := hTwoBranch z
      omega
  have hCoeffZero36 : p' = 0 := by_contra fun s => by simpa [hProductZero2] using hTwoBranch s
  rw [hProductZero2, hCoeffZero36, map_zero, zero_mul, zero_add] at k1_2
  have hConstZero4 : q' = 0 := by_contra fun s => by simpa [← k1_2] using (hx.1.affine_transform s r').1.neg
  exact ⟨hCoeffZero36, hConstZero4, by simpa [hConstZero4] using k1_2.symm⟩

theorem exists_doubling_map (p q r : K) (h : ∀ a : PrimeFieldClosure K, a ^ 3 + algebraMap K _ p * a ^ 2 + algebraMap K _ q * a + algebraMap K _ r = 0 →
    3 * a ^ 2 + 2 * algebraMap K _ p * a + algebraMap K _ q ≠ 0) : ∃ ψ : HomogeneousMap2 K 4, ψ.act2 ![1, 0] = ![1, 0] ∧
      ∀ a, ψ.act2 ![a, 1] = ![(3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (p + 2 * a),
        4 * (a ^ 3 + p * a ^ 2 + q * a + r)] := by
  have hm := fun (c : K) (i j : ℕ) => ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)).C_mul c
  refine ⟨⟨_, _, (((hm 1 4 0).add (hm (-2 * q) 2 2)).add (hm (-8 * r) 1 3)).add (hm (q ^ 2 - 4 * p * r) 0 4),
    (((hm 4 3 1).add (hm (4 * p) 2 2)).add (hm (4 * q) 1 3)).add (hm (4 * r) 0 4), fun v v0 => ?_⟩,
    by simp [HomogeneousMap2.act2], fun a => ?_⟩
  · by_contra z
    simp only [not_or, not_not, map_add, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, map_neg, map_sub, map_one] at z
    have v1 : v 1 ≠ 0 := fun s => v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [s] using z.1, s⟩))
    obtain ⟨a, ha⟩ : ∃ a, v 0 = a * v 1 := ⟨_, (div_mul_cancel₀ _ v1).symm⟩
    rw [ha] at z
    exact h a (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : PrimeFieldClosure K) ≠ 0) (pow_ne_zero 4 v1)) (by linear_combination z.2))
      ((pow_eq_zero_iff two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 v1)
        (by linear_combination z.1 + (algebraMap K (PrimeFieldClosure K) p + 2 * a) * z.2)))
  · simp only [HomogeneousMap2.act2, map_add, map_mul (eval _), eval_C, map_pow (eval _), eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · congr 1
      ring

theorem card_invariant_fiber_le_of_reduced {B : ℕ} (pp : PreperiodicCountBound K 4 B) (o : Over f P' P) (d : sectionDefect P') (n' : NoSimplePole P') (n : NoSimplePole P)
    (hχ : 0 ≤ ratIndicator (PrimeFieldClosure K) P'.Φ) (w : IndexSet (PrimeFieldClosure K) P.Φ) (S : Finset (IndexSet (PrimeFieldClosure K) P'.Φ))
    (hS : ∀ v ∈ S, Invariant2 P' v ∧ upper_companion o.φ v = w) : S.card ≤ 2 * (B + 1) + 1 := by
  classical
  by_contra hundred_le_lam
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨hOrderGood, rfl⟩ := hS O hO
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := O)
  obtain ⟨x₀, x1, hxPole⟩ := exists_regular_with_pole_order P' O 2 (by omega)
  obtain ⟨y₀, hyReg, y2⟩ := exists_regular_with_pole_order P' O 3 (by omega)
  obtain ⟨x, hx, hxSpec⟩ := exists_regular_of_order_bound hOrderGood ⟨x1, by omega, fun a s s' => by have := n' O a s; omega⟩ hxPole.ge (S.erase O)
    (Finset.notMem_erase _ _) (by omega) fun v hWitness => (hS v (Finset.mem_of_mem_erase hWitness)).1
  have h2 : O.ord2 x = -2 := by have := n' O x hx.1.reg; have := hx.1.neg; omega
  obtain ⟨y, p, q, r, hy, h3, e⟩ := exists_weierstrass_equation hx.1 h2 hyReg y2
  have fx := weierstrass_coeffs_galois_fixed d n' hOrderGood hx h2 hy h3 e
  obtain ⟨p, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) p).2 fun σ => sub_eq_zero.1 (fx σ).1
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) q).2 fun σ => sub_eq_zero.1 (fx σ).2.1
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).2 fun σ => sub_eq_zero.1 (fx σ).2.2
  obtain ⟨ψ, hPsiProp, hPsiSpec⟩ := exists_doubling_map p q r (cubic_deriv_ne_zero_of_root n' hx.1 h2 h3 e)
  obtain ⟨z, hz⟩ := exists_minimal_pole_element P (upper_companion o.φ O)
  obtain ⟨V, hPointNonzero, hPointMem14⟩ := hx.1.alg_closed_points_very_dense hxSpec (S.erase O) (Finset.notMem_erase _ _)
    (n := B) (by omega)
  obtain ⟨A, hA, hAFinite⟩ : ∃ A : Set K, (∀ a, a ∈ A ↔ ∃ v, upper_companion o.φ v = upper_companion o.φ O ∧ consistentBlockSum v x (algebraMap K _ a)) ∧ A.Finite :=
    ⟨{a | ∃ v, upper_companion o.φ v = upper_companion o.φ O ∧ consistentBlockSum v x (algebraMap K _ a)}, fun _ => Iff.rfl,
      ((finite_upper_companion_fiber o.φ (upper_companion o.φ O)).biUnion fun v _ => Set.Subsingleton.finite
        (s := {a : K | consistentBlockSum v x (algebraMap K _ a)}) fun c a c' b => (algebraMap K (PrimeFieldClosure K)).injective
          (consistentBlockSum.eq (v := v) (a := x) a b)).subset fun a ⟨v, s, t⟩ => Set.mem_iUnion₂.2 ⟨v, s, t⟩⟩
  refine hPointNonzero.not_ge (card_le_of_invariant_finite pp ψ ((hAFinite.image some).insert none) ?_ V fun c hc => ?_)
  · rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨none, .inl rfl, 1, hPsiProp.trans (one_smul _ _).symm⟩
    by_cases c0 : a ^ 3 + p * a ^ 2 + q * a + r = 0
    · exact ⟨none, .inl rfl, (3 * a ^ 2 + 2 * p * a + q) ^ 2, (hPsiSpec a).trans (by simp [c0, projCoords])⟩
    have hFourMulNeZero := mul_ne_zero (by norm_num : (4 : K) ≠ 0) c0
    obtain ⟨v, hv', ha'⟩ := (hA a).1 ha
    obtain ⟨h, Q, a', k1_2, hCardLt3, hTwoBranch, hProductZero2, hCoeffZero36, hConstZero4⟩ := exists_doubling_point n' hx.1 h2 hy h3 e ha' fun s => c0
      ((algebraMap K (PrimeFieldClosure K)).injective (by simpa only [map_add, map_mul, map_pow, map_zero] using s))
    have hzProp := companion_eq_of_pole_bound o.φ k1_2 (z := z) (by rw [hv']; exact hz)
      (by have := n _ z hz.reg; have := hz.neg; rw [hv']; omega) hv'.symm hTwoBranch hProductZero2
    obtain ⟨b, hb⟩ : ∃ b, 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 :=
      ⟨(3 * a ^ 2 + 2 * p * a + q) ^ 2 / (4 * (a ^ 3 + p * a ^ 2 + q * a + r)) - 2 * a - p, by
        rw [sub_add_cancel, sub_add_cancel, mul_div_cancel₀ _ hFourMulNeZero]⟩
    obtain rfl : a' = algebraMap K _ b := by
      have s := congrArg (algebraMap K (PrimeFieldClosure K)) hb
      have s0 := (map_ne_zero (algebraMap K (PrimeFieldClosure K))).2 hFourMulNeZero
      simp only [map_add, map_mul, map_pow, map_ofNat] at s s0
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ s0 (hConstZero4.trans s.symm)))
    refine ⟨some b, .inr ⟨b, (hA b).2 ⟨Q, hzProp.trans hv', hCoeffZero36⟩, rfl⟩,
      4 * (a ^ 3 + p * a ^ 2 + q * a + r), (hPsiSpec a).trans ?_⟩
    rw [← hb]
    simp [projCoords]
    ring
  · obtain ⟨v, hWitness, s⟩ := hPointMem14 c hc
    obtain ⟨a, b⟩ := hS v (Finset.mem_of_mem_erase hWitness)
    obtain ⟨c, rfl⟩ := hx.val d a s
    exact ⟨c, .inr ⟨c, (hA c).2 ⟨v, b, s⟩, rfl⟩, rfl⟩

theorem card_invariant_fiber_le_of_not_reduced {B : ℕ} (pp : PreperiodicCountBound K 2 B) (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (PrimeFieldClosure K)) F) (o : Over f P' P)
    (d' : sectionDefect P') (d : sectionDefect P) (n' : ¬ NoSimplePole P') (n : ¬ NoSimplePole P) {v₀ v₁ : IndexSet (PrimeFieldClosure K) P'.Φ} (ne : v₀ ≠ v₁)
    (h₀ : ∀ v, upper_companion o.φ v = upper_companion o.φ v₀ → v = v₀) (h₁ : ∀ v, upper_companion o.φ v = upper_companion o.φ v₁ → v = v₁) (w : IndexSet (PrimeFieldClosure K) P.Φ)
    (S : Finset (IndexSet (PrimeFieldClosure K) P'.Φ)) (hS : ∀ v ∈ S, Invariant2 P' v ∧ upper_companion o.φ v = w) :
    S.card ≤ 2 * B + 1 := by
  classical
  by_contra hundred_le_lam
  have off : ∀ {s}, (∀ v, upper_companion o.φ v = upper_companion o.φ s → v = s) → s ∉ S ∧ ramificationBound o.φ s = growthRate o.φ := fun {s} h =>
    ⟨fun hs => hundred_le_lam ((Finset.card_le_one.2 fun a ha b hb => (h a ((hS a ha).2.trans (hS s hs).2.symm)).trans
      (h b ((hS b hb).2.trans (hS s hs).2.symm)).symm).trans (by omega)), by
      rw [← sum_step_index_eq_sum_range o.φ (upper_companion o.φ s), Finset.sum_eq_single_of_mem s (mem_jetLead.2 rfl)
        fun v hWitness e => absurd (h v (mem_jetLead.1 hWitness)) e]⟩
  have e2 : 2 ≤ growthRate o.φ := by
    have a := Finset.card_le_card (show S ⊆ stableLead o.φ w from fun v hWitness => mem_jetLead.2 (hS v hWitness).2)
    have b := Finset.card_nsmul_le_sum (stableLead o.φ w) (ramificationBound o.φ) 1 fun v _ => ramIndex_pos _ v
    rw [sum_step_index_eq_sum_range, smul_eq_mul] at b
    omega
  have un : ∀ v, v ≠ v₀ → v ≠ v₁ → ramificationBound o.φ v = 1 := fun v a b => by
    have s := sum_ramification_le_canonical o.φ {v, v₀, v₁}
    have := ramIndex_pos o.φ v
    rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair ne, (off h₀).2, (off h₁).2, ratIndicator_eq_two_of_not n, ratIndicator_eq_two_of_not n'] at s
    omega
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have n0 := fun v hWitness => ne_of_mem_of_not_mem (a := v) hWitness (off h₀).1
  have n1 := fun v hWitness => ne_of_mem_of_not_mem (a := v) hWitness (off h₁).1
  obtain ⟨u, u1, hTransBound, twoCoordinateWittTriple, u4, huSpec⟩ : ∃ u, MinimalPoleFunction v₁ u ∧ v₁.ord2 u = -1 ∧ v₀.ord2 u = 1 ∧
      (∀ v, v ≠ v₀ → v ≠ v₁ → v.ord2 u = 0) ∧ consistentBlockSum O u 1 := by
    obtain ⟨u, u1, hTransBound, twoCoordinateWittTriple, u4⟩ := exists_degree_one_function n' ne
    have u0 : u ≠ 0 := fun e => by simp [e] at hTransBound
    obtain ⟨c, hc : consistentBlockSum O u c⟩ := O.exists_const_order_sub_ge_one (u1.reg O (n1 O hO))
    have c0 : c ≠ 0 := fun e => by
      rw [e, consistentBlockSum_zero_iff, O.ordGe_iff_le_ord u0, u4 O (n0 O hO) (n1 O hO)] at hc
      omega
    have s : ∀ v : IndexSet (PrimeFieldClosure K) P'.Φ, v.ord2 (algebraMap _ _ c⁻¹ * u) = v.ord2 u := fun v => by
      rw [v.order_mul6 ((map_ne_zero _).2 (inv_ne_zero c0)) u0, v.order_algebra_map, zero_add]
    exact ⟨_, by simpa only [Algebra.smul_def, map_zero, add_zero] using (u1.affine_transform (inv_ne_zero c0) 0).1, (s _).trans hTransBound,
      (s _).trans twoCoordinateWittTriple, fun v a b => (s v).trans (u4 v a b), inv_mul_cancel₀ c0 ▸ (consistentBlockSum_algebraMap O c⁻¹).mul hc⟩
  have u0 : u ≠ 0 := fun e => by simp [e] at hTransBound
  obtain ⟨z, hRootEq4, hDerivNe19, hzCond, hzSpec⟩ := exists_degree_one_function n fun e => ne (h₁ _ e)
  obtain ⟨c, c0, hc⟩ := eq_smul_of_valuations_eq v₁ ((map_ne_zero o.φ).2 fun e => by simp [e] at hDerivNe19 : o.φ z ≠ 0)
    (pow_ne_zero (growthRate o.φ) u0) fun v b => by
      rw [order_map, v.order_pow_mul]
      by_cases a : v = v₀
      · rw [a, hzCond, twoCoordinateWittTriple, (off h₀).2]
      · rw [hzSpec _ (mt (h₀ v) a) (mt (h₁ v) b), u4 v a b, mul_zero, mul_zero]
  have hPowEqOne : ∀ v ∈ S, ∀ ζ, consistentBlockSum v u ζ → ζ ^ growthRate o.φ = 1 := fun v hWitness ζ s => by
    have a := (consistentBlockSum_algebraMap O c).mul (huSpec.pow (growthRate o.φ))
    rw [← hc, consistentBlockSum, ← o.φ.commutes, ← map_sub, ordGe_one_map_iff, (hS O hO).2, ← (hS v hWitness).2, ← ordGe_one_map_iff, map_sub,
      o.φ.commutes, hc, one_pow] at a
    exact mul_left_cancel₀ c0 (((consistentBlockSum_algebraMap v c).mul (s.pow _)).eq a)
  have hTauUOrInv : ∀ σ τ', AuxiliaryBounds P' σ τ' → τ' u = u ∨ τ' u * u = 1 := fun σ τ' t' => by
    obtain ⟨τ, t⟩ := d σ
    have t0 := (map_ne_zero τ').2 u0
    have a : ∀ v, v ≠ v₀ → v ≠ v₁ → v.ord2 (τ' u) = 0 := fun v a b => by
      obtain ⟨s, hs⟩ := t.surjective4 (upper_companion o.φ v).uniformizer
      have s1 : v.ord2 (τ' (o.φ s)) = _ := order_map o.φ (t'.bracket2 v) s
      rw [map_phi_comm hf o t' t, hs, order_map, un v a b, IndexSet.ord_uniformizer] at s1
      have s2 : ramificationBound o.φ (t'.bracket2 v) = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) s1.symm
      exact u4 (t'.bracket2 v) (fun e => by rw [e, (off h₀).2] at s2; omega) fun e => by rw [e, (off h₁).2] at s2; omega
    have b : consistentBlockSum O (τ' u) 1 := by
      have s := ((hS O hO).1.dominatesIterates_map_iff t' _ _).2 huSpec
      rwa [map_sub, t'.1, map_one σ] at s
    have one : ∀ {s s' : P'.Φ}, consistentBlockSum O s 1 → consistentBlockSum O s' 1 → v₀.ord2 s = v₀.ord2 s' →
        (∀ v, v ≠ v₀ → v ≠ v₁ → v.ord2 s = v.ord2 s') → s = s' := fun p p' q q' => by
      obtain ⟨c, -, e⟩ := eq_smul_of_valuations_eq v₁ (p.scaleParameter one_ne_zero).1 (p'.scaleParameter one_ne_zero).1 fun v hWitness =>
        (eq_or_ne v v₀).elim (fun e => e ▸ q) fun e => q' v e hWitness
      have := (e ▸ p).eq ((consistentBlockSum_algebraMap O c).mul p')
      rw [e, ← mul_one c, ← this, map_one, one_mul]
    have e1 : consistentBlockSum O 1 1 := by simp [consistentBlockSum]
    by_cases x₀ : t'.bracket2 v₀ = v₀
    · exact .inl (one b huSpec (congrArg (IndexSet.ord2 · u) x₀) fun v p q => (a v p q).trans (u4 v p q).symm)
    by_cases x₁ : t'.bracket2 v₀ = v₁
    · refine .inr (one (by simpa using b.mul huSpec) e1 ?_ fun v p q => by rw [v.order_mul6 t0 u0, a v p q, u4 v p q]; simp)
      rw [v₀.order_mul6 t0 u0, show v₀.ord2 (τ' u) = _ from congrArg (IndexSet.ord2 · u) x₁, hTransBound, twoCoordinateWittTriple]; simp
    · have s := one b e1 ((u4 _ x₀ x₁).trans v₀.order_one6.symm) fun v p q => (a v p q).trans v.order_one6.symm
      simp [(map_eq_one_iff τ' τ'.injective).1 s] at hTransBound
  have hm := fun (c : K) (i : Fin 2) => (isHomogeneous_X_pow (R := K) i 2).C_mul c
  let ψ : HomogeneousMap2 K 2 := ⟨_, _, (hm 1 0).add (hm (-2) 1), hm 1 1, fun v v0 => by
    by_contra z
    rw [not_or, not_not, not_not] at z
    have v1 : v 1 = 0 := by simpa using z.2
    exact v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [v1] using z.1, v1⟩))⟩
  obtain ⟨V, hPointNonzero, hPointMem14⟩ := u1.alg_closed_points_very_dense (m := 1) hTransBound.ge S (off h₁).1 (n := 2 * B) (by omega)
  have z0 : ∀ {ζ : PrimeFieldClosure K}, ζ ^ growthRate o.φ = 1 → ζ ≠ 0 := fun s e => by simp [e, zero_pow (extDegree_pos o.φ).ne'] at s
  have hVNeZero : ∀ ζ ∈ V, ζ ≠ 0 := fun ζ h => let ⟨v, a, b⟩ := hPointMem14 ζ h; z0 (hPowEqOne v a ζ b)
  refine hPointNonzero.not_ge ((Finset.card_le_mul_card_image (f := fun ζ => ζ + ζ⁻¹) V 2 fun b hb => ?_).trans
    (Nat.mul_le_mul_left 2 (card_le_of_invariant_finite pp ψ
      (A := some '' (algebraMap K (PrimeFieldClosure K) ⁻¹' ((fun ζ => ζ + ζ⁻¹) '' {ζ | ζ ^ growthRate o.φ = 1})))
      (((((Polynomial.nthRootsFinset (growthRate o.φ) (1 : PrimeFieldClosure K)).finite_toSet.subset fun ζ s =>
        (Polynomial.mem_nthRootsFinset (extDegree_pos o.φ) 1).2 s).image _).preimage (algebraMap K _).injective.injOn).image _)
      ?_ _ fun b hb => ?_)))
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    refine (Finset.card_le_card (t := {ζ, ζ⁻¹}) fun ξ s => ?_).trans Finset.card_le_two
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 s
    rw [Finset.mem_insert, Finset.mem_singleton, ← sub_eq_zero, ← sub_eq_zero (b := ζ⁻¹), ← mul_eq_zero]
    linear_combination ξ * s2 + mul_inv_cancel₀ (hVNeZero ζ h) - mul_inv_cancel₀ (hVNeZero ξ s1)
  · rintro _ ⟨a, ⟨ζ, s, e⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 - 2, ⟨ζ ^ 2, (pow_right_comm _ _ _).trans (by rw [s, one_pow]), ?_⟩, rfl⟩, 1, by
      simp [ψ, HomogeneousMap2.act2, projCoords, sub_eq_add_neg]⟩
    rw [map_sub, map_pow, map_ofNat, ← e]
    linear_combination -2 * mul_inv_cancel₀ (z0 s)
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, hWitness, s : consistentBlockSum v u ζ⟩ := hPointMem14 ζ h
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ζ + ζ⁻¹)).2 fun σ => by
      obtain ⟨τ, t⟩ := d' σ
      have s1 := ((hS v hWitness).1.dominatesIterates_map_iff t _ _).2 s
      rw [map_sub, t.1] at s1
      rw [map_add, map_inv₀]
      rcases hTauUOrInv σ τ t with q | q
      · rw [q] at s1
        rw [consistentBlockSum.eq s1 s]
      · rw [eq_inv_of_mul_eq_one_left ((consistentBlockSum.mul s1 s).eq (by simp [q, consistentBlockSum])), inv_inv, add_comm]
    exact ⟨a, ⟨a, ⟨ζ, hPowEqOne v hWitness ζ s, e.symm⟩, rfl⟩, e⟩

end
end SupplementaryConditions.C
