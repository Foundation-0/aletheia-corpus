/- Reading edition
Uses cubic-nilpotent integral vectors to produce many congruence translates near a point,
and counts bounded configurations by a finite set whose size grows polynomially,
assembling graded span growth.
-/

import P.PureShimura.C.CongruenceClassCountingBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
variable {n : ℕ} {D : Datum2} {x y v p : Vec2 D.n ℝ} {T : ℝ}

theorem exists_enumeration_of_weighted_sets {α : Type} (S : ℕ → Finset α) (μ : ℕ → ℕ) (a₀ : α) {B : ℝ}
    (h : ∀ K, ∑ k ∈ Finset.range K, (S k).card * (μ k : ℝ)⁻¹ ≤ B) : ∃ (p : ℕ → α) (m : ℕ → ℕ),
      (∀ k, ∀ a ∈ S k, ∃ i, p i = a ∧ m i = μ k) ∧ (∀ i, p i = a₀ ∧ m i = 0 ∨ ∃ k, p i ∈ S k ∧ m i = μ k) ∧
        ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ B := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Σ k, S k)
  refine ⟨Function.extend e (·.2.1) fun _ => a₀, Function.extend e (μ ·.1) 0, fun k a m =>
    ⟨e ⟨k, a, m⟩, he.extend_apply _ _ _, he.extend_apply _ _ _⟩, fun i => ?_, fun s => ?_⟩
  · by_cases k : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := k
      exact .inr ⟨a.1, by rw [he.extend_apply]; exact a.2.2, he.extend_apply _ _ _⟩
    · exact .inl ⟨Function.extend_apply' _ _ _ k, Function.extend_apply' _ _ _ k⟩
  rw [← Finset.sum_preimage e s he.injOn _ fun i _ k => by rw [Function.extend_apply' _ _ _ k]; simp]
  simp only [he.extend_apply]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := (Finset.range ((s.preimage e he.injOn).sup (·.1) + 1)).sigma
    fun _ => Finset.univ) (fun a m => Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := (·.1)) m)),
      Finset.mem_univ _⟩) fun _ _ _ => by positivity) (le_trans (le_of_eq ?_) (h ((s.preimage e he.injOn).sup (·.1) + 1)))
  rw [Finset.sum_sigma]
  simp

theorem tensorEval (n : ℕ) : ∃ r : ℕ, ∀ K, ∑ k ∈ Finset.range K, (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k) ≤ 2 ^ r := by
  have s := ((summable_nat_add_iff 3).2 (Real.summable_pow_mul_exp_neg_nat_mul n one_pos)).mul_left (2 ^ n * Real.exp 3)
  refine (pow_unbounded_of_one_lt _ one_lt_two).imp fun r a K => le_trans (Finset.sum_le_sum fun k _ => ?_)
    ((s.sum_le_tsum _ fun _ _ => by positivity).trans a.le)
  rw [mul_mul_mul_comm, ← mul_pow, ← Real.exp_add]
  push_cast
  gcongr <;> linarith

def IsNilpotentCube (v : Vec2 D.n ℝ) : Prop := ∀ y : Vec2 D.n ℝ, ⁅v, ⁅v, ⁅v, y⁆⁆⁆ = 0
theorem IsNilpotentCube.scaleChain (h : IsNilpotentCube v) (c : ℝ) : IsNilpotentCube (c • v) := fun y => by simp only [smul_lie, lie_smul, h y, smul_zero]
theorem exp_eq_of_nilpotent (h : IsNilpotentCube v) (y : Vec2 D.n ℝ) : expAdLinear D v y = y + ⁅v, y⁆ + (2 : ℝ)⁻¹ • ⁅v, ⁅v, y⁆⁆ := by
  refine ((N.MatrixExponential.exp_mulVec_hasSum (ad D.L ℝ v) y).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun k m => ?_)).trans ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt Finset.mem_range.2 m))
    rw [pow_add, pow_three, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ y = 0 from h y, mulVec_zero,
      smul_zero]
  · show _ = y + ad D.L ℝ v *ᵥ y + (2 : ℝ)⁻¹ • ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ y
    simp [Finset.sum_range_succ, pow_two]

theorem wittVariables (a : v ∈ integralLattice3 D.n) (h : IsNilpotentCube v) : ∃ γ ∈ D.level2 3, ∀ y, act2 γ y = expAdLinear D ((6 : ℝ) • v) y := by
  have k : ∀ v ∈ integralLattice3 D.n, IsNilpotentCube v → ∃ A : SquareMatrix D.n ℤ, sameValueAt 3 A 1 ∧ ∀ y, A.map (Int.cast : ℤ → ℝ) *ᵥ y = expAdLinear D ((6 : ℝ) • v) y := by
    rintro _ ⟨b, rfl⟩ h
    refine ⟨1 + 3 • (2 • ad D.L ℤ b + 6 • (ad D.L ℤ b * ad D.L ℤ b)), fun i j => by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact Dvd.intro _ rfl, fun y => ?_⟩
    rw [exp_eq_of_nilpotent (h.scaleChain 6)]
    show (Int.castRingHom ℝ).mapMatrix _ *ᵥ y = _
    simp only [map_add, map_nsmul, map_mul, map_one, ← N.NilpotentOrbitDegeneration.ad_cast_eq_map, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
      smul_lie, lie_smul]
    show y + 3 • (2 • ⁅castIntVecHom _ b, y⁆ + 6 • ⁅castIntVecHom _ b, ⁅castIntVecHom _ b, y⁆⁆) = _
    module
  obtain ⟨A, c, e⟩ := k v a h
  obtain ⟨A', -, e'⟩ := k (-v) (neg_mem a) (by simpa using h.scaleChain (-1))
  have i : A * A' = 1 := mulVec_injective (funext fun b => castIntVec_injective (by
    rw [← mulVec_mulVec, castVec_mulVec2, castVec_mulVec2, e, e', smul_neg, (all_domains D).inv, one_mulVec]))
  have m := mem_connectedComponentIn D.mem
  refine ⟨⟨A, A', i, mul_eq_one_comm.1 i⟩, mem_congruence_of_residue (homogeneous_trans fun u w => ?_) m ?_ c, e⟩
  · exact (e _).trans (((all_domains D).lie _ u w).trans (congrArg₂ _ (e u).symm (e w).symm))
  · exact Set.mem_of_eq_of_mem (e _) ((all_domains D).mem _ _ m)

theorem convolveMatrix (l : D.n ≤ n) {c : ℝ} (hc : 14 + 10 * n ≤ c) (hp : p ∈ D.X) (a : v ∈ integralLattice3 D.n) (h : IsNilpotentCube v) {m : ℕ}
    (z : m ≠ 0 → v ≠ 0) (q : (6 * m) ^ 2 * 𝐐[D, p] v v ≤ 1) (k : approxClosure D 1 y p) :
    ((m + 1 : ℕ) : ℕ∞) ≤ {γ ∈ D.level2 3 | approxClosure D c (act2 γ y) p}.encard := by
  choose γ g e using fun j : ℕ => wittVariables (int_smul_mem_lattice (c := j) ⟨j, rfl⟩ a) (h.scaleChain j)
  have C := height_bound_of_offdiag hp
  simp only [smul_smul] at e
  rw [← Finset.card_range (m + 1), ← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard_of_injOn (f := γ) (fun j r => ⟨g j, (congruence_has_family_property (g j)).2 y k.1, ?_⟩) fun i r j r' u => by_contra fun ne => ?_
  · have r' : (j : ℝ) ≤ m := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 r))
    have k1_2 := (mk_eq_of_eventuallyEq _ _ _).trans_le k.2
    have k2 := C.norm_add_le6 (y - p) p
    have hQuadLe : ∀ u, 𝐐[D, p] ⁅(6 * j : ℝ) • v, u⁆ ⁅(6 * j : ℝ) • v, u⁆ ≤ 𝐐[D, p] u u := fun u => (C.weightedProductSum _ _).trans
      (mul_le_of_le_one_left (C.nonneg8 _) ((cartanForm_smul _ _).trans_le (le_trans (by have := C.nonneg8 v; gcongr) q)))
    have n' : (D.n : ℝ) ≤ n := Nat.cast_le.2 l
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [sub_add_cancel] at k2
    rw [← mk_eq_of_eventuallyEq, e, exp_eq_of_nilpotent (h.scaleChain _), add_sub_right_comm, add_sub_right_comm]
    refine (C.norm_add_le6 _ _).trans (le_trans ?_ (hc.trans (le_self_pow₀ (by linarith) two_ne_zero)))
    rw [cartanForm_smul]
    linarith [C.norm_add_le6 (y - p) ⁅(6 * j : ℝ) • v, y⁆, hQuadLe y, hQuadLe ⁅(6 * j : ℝ) • v, y⁆, hodge_self_le_dim (mem_periods_of_mem_domain hp)]
  · have k1_2 : ∀ y : Vec2 D.n ℝ, ⁅v, ⁅v, y⁆⁆ = 0 → ⁅v, y⁆ = 0 := fun y o => by
      have := (e i y).symm.trans (u ▸ e j y)
      simp only [exp_eq_of_nilpotent (h.scaleChain _), smul_lie, lie_smul, o, smul_zero, add_zero, add_right_inj] at this
      exact by_contra fun w => ne (by simpa using smul_left_injective ℝ w this)
    have := Finset.mem_range.1 r
    have := Finset.mem_range.1 r'
    exact z (by omega) (C.eq_zero_of_degenerate fun y => k1_2 y (k1_2 _ (h y)))

variable (D) in
def commRelation (n : ℕ) (T : ℝ) (k : ℕ) (a : (Vec2 D.n ℝ × Vec2 D.n ℝ) × IntGL D.n × (Fin D.n → ℤ)) : Prop := BoundedSubdatumReduction D a.1.2 a.2.1 T ∧ a.1.1 ∈ D.X ∧
  (∀ i, |(a.2.2 i : ℝ)| ≤ k + 1 ∧ 𝐐[D, a.1.1] (coordinateVector2 a.2.1 i) (coordinateVector2 a.2.1 i) ≤ Real.exp (-a.2.2 i) ^ 2 * T ∧
    (Real.exp (-a.2.2 i) * (coordinateVector2 a.2.1).repr a.1.1 i) ^ 2 ≤ T ^ (n + hIdem4 n + 4)) ∧
  ∃ v ∈ integralLattice3 D.n, IsNilpotentCube v ∧ (k ≠ 0 → v ≠ 0) ∧ 𝐐[D, a.1.1] v v ≤ Real.exp (-k) ^ 2 * T

theorem exists_data_of_bounded (l : D.n ≤ n) {T' C : ℕ} {h : Vec2 D.n ℝ} (s : CellAssignment D T' C y x h) (u : T' ≤ T) : ∃ k P φ, commRelation D n T k ((y, x), P, φ) := by
  obtain ⟨P, a, ψ, S, B, rfl⟩ := exists_reduction_data2 s
  replace B := B.mono u
  have t := B.2.1
  have m := (all_domains D).mem h x B.1
  obtain ⟨o, ho⟩ := Finite.exists_max a
  have k1_2 : ∀ i, ψ (a i) ≤ ⌊ψ (a o)⌋₊ + 1 := fun i => (S.mono (ho i)).trans (Nat.lt_floor_add_one _).le
  have k2 : ∀ i (μ : ℝ), μ ≤ ψ (a (some i)) → 𝐐[D, expAdLinear D h x] (coordinateVector2 P i) (coordinateVector2 P i) ≤ Real.exp (-μ) ^ 2 * T := fun i μ r =>
    (down2 S (basis_mem_weightSubmodule_self i) fun _ q => r.trans (S.mono q)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  refine ⟨⌊ψ (a o)⌋₊, P, fun i => ⌊ψ (a (some i))⌋, B, m, fun i => ?_, ?_⟩
  · obtain ⟨j, e1, e2⟩ := S.exists_nonzero_control_one_of_inv_ht (some i)
    refine ⟨abs_le.2 ⟨?_, (Int.floor_le _).trans (k1_2 _)⟩, k2 i _ (Int.floor_le _), ?_⟩
    · have : -((⌊ψ (a o)⌋₊ : ℤ) + 1) ≤ ⌊ψ (a (some i))⌋ := Int.le_floor.2 (by push_cast; linarith [k1_2 j])
      exact_mod_cast this
    have r1 := (eq_of_points S j (e1 ▸ dual_vector_mem_filtration S i)).trans (mul_le_mul_of_nonneg_left ((B.dualValuation l).2 i) (sq_nonneg _))
    have r2 := (projective_chart_result_of_embedding m (expAdLinear D h x) i).trans (mul_le_mul ((hodge_self_le_dim (mem_periods_of_mem_domain m)).trans (natCast_le_pow2 l t)) r1 ((height_bound_of_offdiag m).nonneg8 _) (by positivity))
    have hExpLe : Real.exp (-⌊ψ (a (some i))⌋) * Real.exp (-ψ (a j)) ≤ T ^ 2 := by
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.2 (show _ ≤ 1 by linarith [Int.lt_floor_add_one (ψ (a (some i)))])).trans ?_
      nlinarith [Real.exp_one_lt_d9]
    exact (mul_pow _ _ 2).trans_le (((mul_le_mul_of_nonneg_left r2 (sq_nonneg _)).trans_eq (by ring)).trans
      (mul_le_pow_add5 t le_rfl (sq_le_pow_double t (by positivity) hExpLe) (sq_nonneg _)))
  by_cases z : ⌊ψ (a o)⌋₊ = 0
  · exact ⟨0, zero_mem _, fun _ => zero_lie _, fun w => absurd z w, by rw [map_zero]; positivity⟩
  have p := Nat.pos_of_floor_pos (Nat.pos_of_ne_zero z)
  have p' : a none < a o := lt_of_not_ge fun w => by
    have := S.mono w
    rw [S.z.1, S.z.2.1] at this
    linarith
  rcases o with _ | i
  · exact absurd p' (lt_irrefl _)
  refine ⟨_, basis_mem_lattice i, fun w => (coordinateVector2 P).ext_elem fun j => by_contra fun r => ?_, fun _ => (coordinateVector2 P).ne_zero i, k2 i _ (Nat.floor_le p.le)⟩
  have := mem_weightSubmodule_iff.1 (S.F.monoElt _ _ _ (basis_mem_weightSubmodule_self i) _ (S.F.monoElt _ _ _ (basis_mem_weightSubmodule_self i) _ (S.F.monoElt _ _ _ (basis_mem_weightSubmodule_self i) w (mem_weightSubmodule_iff.2 fun j _ =>
    show -a (some i) ≤ _ by
      obtain ⟨k, e, -⟩ := S.exists_nonzero_control_one_of_inv_ht (some j)
      linarith [ho k])))) j (by simpa using r)
  linarith [ho (some j), S.z.1]

theorem exists_finset_cover_configs (l : D.n ≤ n) (t : 2 ≤ T) (k : ℕ) : ∃ S : Finset (Vec2 D.n ℝ),
    (S.card : ℝ) ≤ T ^ (e2 n + (hIdem4 n + 3 * n + 6 + 3) * n) * (2 * (k + 1) + 3) ^ n ∧ (∀ p ∈ S, ∃ a, commRelation D n T k a ∧ a.1.1 = p) ∧
      ∀ a, commRelation D n T k a → ∃ γ ∈ D.level2 3, ∃ p ∈ S, approxClosure D 1 (act2 γ a.1.1) p := by
  classical
  have p : ∀ i, 0 ≤ T ^ i := pow_nonneg (by linarith)
  obtain ⟨S, c1, c2⟩ := weightLevelSet l t (A := {a // commRelation D n T k a}) (ι := Fin D.n ⊕ Fin D.n) (·.1.1.2) (·.1.2.1) (·.2.1)
    (fun a => Sum.elim (fun i => T ^ (n + 1) * Real.exp (-a.1.2.2 i) * (coordinateVector2 a.1.2.1).repr a.1.1.1 i) (a.1.2.2 ·))
    (N := Sum.elim (fun _ => T ^ (hIdem4 n + 3 * n + 6)) fun _ => k + 1) (Sum.forall.2 ⟨fun _ => p _, fun _ => k.cast_add_one_pos.le⟩)
    fun a => Sum.forall.2 ⟨fun i => exists_fourth_roots t (le_trans (le_of_eq (by rw [Sum.elim_inl]; ring))
      (mul_le_pow_add5 t (sq_le_pow_double t (p _) (le_refl (T ^ (n + 1)))) (a.2.2.2.1 i).2.2 (sq_nonneg _))) (by omega), fun i => (a.2.2.2.1 i).1⟩
  refine ⟨S.image (·.1.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun q m => ?_, fun a s => ?_⟩
  · rw [Fintype.prod_sum_type, ← mul_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (mul_le_pow_add5 t le_rfl (box_count_le_pow t _ l) (by positivity)) (pow_le_pow_of_le6 (by linarith [k.cast_nonneg (α := ℝ)]) l) (by positivity) (p _)
  · obtain ⟨a, -, e⟩ := Finset.mem_image.1 m
    exact ⟨_, a.2, e⟩
  obtain ⟨⟨a', s'⟩, m, v, q⟩ := c2 ⟨a, s⟩
  dsimp only at v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, (congruence_has_family_property v).2 _ s.2.1, (mk_eq_of_eventuallyEq _ _ _).ge.trans (quadForm_sub_le s'.2.1 (P := a'.2.1) (sq_nonneg _)
    (R := fun i => T ^ (n + 1) * Real.exp (-a'.2.2 i)) (fun i => ?_) fun i => ?_).2⟩
  · have e : (a'.2.2 i : ℝ) = a.2.2 i := int_eq_of_abs_sub_lt_one ⟨_, rfl⟩ ⟨_, rfl⟩ (q (.inr i))
    have := q (.inl i)
    simp only [Sum.elim_inl, ← e] at this
    rwa [act2, basis_change_repr_eq]
  · have := mul_le_mul_of_nonneg_left ((dim_sq_mul_le_pow l t (p 1) le_rfl).trans (pow_le_pow_of_le6 t (Nat.le_add_right _ 1))) (sq_nonneg (Real.exp (-a'.2.2 i)))
    exact (mul_le_mul_of_nonneg_left (s'.2.2.1 i).2.1 (sq_nonneg _)).trans ((le_of_eq (by ring)).trans (this.trans_eq (by ring)))

theorem uniform_bound_implication (u : cellCoverExists) : OrbitCountingBound := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 0 n
  obtain ⟨r, hr⟩ := tensorEval n
  refine ⟨(c + 1) * (e2 n + (hIdem4 n + 3 * n + 6 + 3) * n + 4 + r) + (14 + 10 * n), fun D X l s d => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D X l s d l
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (X + 2) ^ (c + 1) := ⟨_, rfl⟩
  have t : 2 ≤ T := hT ▸ Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero)
  have t0 : 0 < T := by linarith
  choose S s1 s2 mulVec_eq_zero_of_det_ne_zero using exists_finset_cover_configs l t
  obtain ⟨p, m, e1, hEnumBound, hEnumProperty⟩ := exists_enumeration_of_weighted_sets S (fun k => ⌊Real.exp k / (6 * T)⌋₊ + 1) D.y₀ fun K => le_trans (by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have a : (((⌊Real.exp k / (6 * T)⌋₊ + 1 : ℕ) : ℝ))⁻¹ ≤ T ^ 4 * Real.exp (-k) := by
      refine (inv_anti₀ (by positivity) ((Nat.lt_floor_add_one _).le.trans_eq (Nat.cast_succ _).symm)).trans ?_
      rw [inv_div, Real.exp_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ zero_le_two t 3]) (by positivity)
    exact (mul_le_mul (s1 k) a (by positivity) (by positivity)).trans_eq (by ring))
      (mul_le_pow_add5 t (le_refl (T ^ (e2 n + (hIdem4 n + 3 * n + 6 + 3) * n + 4))) ((hr K).trans (pow_le_pow_left₀ zero_le_two t r))
        (Finset.sum_nonneg fun _ _ => by positivity))
  refine ⟨p, m, fun y hy => ?_, fun i => ?_, fun s => (hEnumProperty s).trans ?_⟩
  · obtain ⟨T', -, -, t2, x, h, g⟩ := u y hy
    obtain ⟨k, P, φ, w⟩ := exists_data_of_bounded l g (T := T) (hT ▸ le_trans (by exact_mod_cast t2) (pow_le_pow_of_le6 Y c.le_succ))
    obtain ⟨γ, a, q, b, w⟩ := mulVec_eq_zero_of_det_ne_zero k _ w
    obtain ⟨i, rfl, e⟩ := e1 k q b
    exact ⟨γ, a, i, e ▸ Nat.succ_pos _, w⟩
  · rcases hEnumBound i with ⟨a, b⟩ | ⟨k, a, b⟩
    · exact ⟨a ▸ mem_connectedComponentIn D.mem, fun _ _ => by simp [b]⟩
    obtain ⟨w, ⟨-, a1, -, v, a2, a3, hVWitness, hVAux⟩, e⟩ := s2 k _ a
    rw [e] at a1 hVAux
    rw [b]
    refine ⟨a1, fun y => convolveMatrix l (by exact_mod_cast Nat.le_add_left _ _) a1 a2 a3 (fun z => hVWitness fun o => z ?_) ?_⟩
    · rw [o, Nat.cast_zero, Real.exp_zero, Nat.floor_eq_zero, div_lt_one (by positivity)]
      linarith
    · have f := Nat.floor_le (show 0 ≤ Real.exp k / (6 * T) by positivity)
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left f (by norm_num)) 2) hVAux ((height_bound_of_offdiag a1).nonneg8 _)
        (sq_nonneg _)).trans (le_trans (le_of_eq ?_) (inv_le_one_of_one_le₀ (show 1 ≤ T by linarith)))
      rw [Real.exp_neg]
      field_simp
  · rw [hT, ← pow_mul]
    exact pow_le_pow_of_le6 Y (Nat.le_add_right _ _)

theorem chain_statement_holds : chainStatement := fun _ _ => uniform_bound_implication

end PureShimura2.SubdataAndModularForms.U
