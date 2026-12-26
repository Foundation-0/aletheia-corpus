/- Reading edition
Develops entrywise valuation bounds and congruence neighborhoods of automorphism groups,
proving monotonicity, conjugation stability, and characterizations of arithmetic elements
via local congruence conditions.
-/

import P.PureShimura.A.ArithmeticMonodromyReductionSteps
import P.PureShimura.P.PadicNormAndIntegralityLemmas
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.E.ExponentialAdjointAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.AdelicCongruence
open Matrix L
open Transfer4 (Lower2)
open W (reindexRat isIrreducibleDatum)
section
variable {n : ℕ} {L : LieLattice2 n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g z : SquareMatrix n R}
theorem ad_map_ringHom (x : Vec2 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem comp_mulVec_eq_map_mulVec2 {a b : Type} [Fintype b] (g : Matrix a b R) (x : b → R) : f ∘ (g *ᵥ x) = g.map f *ᵥ (f ∘ x) :=
  funext fun i => f.map_mulVec g x i
theorem ad_single_eq_structureConst (i : Fin n) : ad L R (Pi.single i 1) = (L.c i).map Int.cast := by simp [ad, Pi.single_apply, ite_smul]
theorem isHom_intMatrixToReal (h : harm L g) : harm L (g.map f) := fun x => by
  have e : ∀ i, g.map f * adLinear L S (Pi.single i 1) = adLinear L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg (·.map f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ringHom, comp_mulVec_eq_map_mulVec2] at this
    rwa [show f ∘ Pi.single i 1 = (Pi.single i 1 : Vec2 n S) from funext fun k => by simp [Pi.single_apply]] at this
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem homogeneous_trans (i : Function.Injective f) (h : harm L (g.map f)) : harm L g := fun x => map_injective i (by
  simp only [Matrix.map_mul, ad_map_ringHom, comp_mulVec_eq_map_mulVec2]; exact h _)
theorem commute_ad_iff_commute_structure : (∀ x, z * ad L R x = ad L R x * z) ↔ ∀ i, z * (L.c i).map Int.cast = (L.c i).map Int.cast * z :=
  ⟨fun h i => by rw [← ad_single_eq_structureConst]; exact h _, fun h x => by
    simp only [ad, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]⟩
theorem map_commute_ad (h : ∀ x, z * ad L R x = ad L R x * z) : ∀ x, z.map f * ad L S x = ad L S x * z.map f := commute_ad_iff_commute_structure.2 fun i => by
  rw [show (L.c i).map (Int.cast : ℤ → S) = ((L.c i).map Int.cast).map f from Matrix.ext fun _ _ => (map_intCast f _).symm,
    ← Matrix.map_mul, commute_ad_iff_commute_structure.1 h, Matrix.map_mul]
theorem ad_mulVec_of_central (h : ∀ x, z * ad L R x = ad L R x * z) (a : Vec2 n R) : ad L R (z *ᵥ a) = z * ad L R a := matrix_ext_of_dot_mul_vec fun u y => by
  rw [ad_mul_vec_antisymm, mulVec_mulVec, ← h y, ← mulVec_mulVec, ad_mul_vec_antisymm y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem central_killing_symmetric (h : ∀ x, z * ad L R x = ad L R x * z) : zᵀ * killingMatrix2 L R = killingMatrix2 L R * z := matrix_ext_of_dot_mul_vec fun u y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_mulVec_of_central h, ad_mulVec_of_central h, h, mul_assoc]
end
section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K} {r s b : ℝ} {g k : GL (Fin n) K} {ι κ : Type}
theorem mem_G_iff : g ∈ G L K ↔ harm L g.1 ∧ ∀ z ∈ lieCenter L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨((Submonoid.mem_units_iff _ _).1 h.1).1, ((Submonoid.mem_units_iff _ _).1 h.2).1⟩, fun h =>
    ⟨(Submonoid.mem_units_iff _ _).2 ⟨h.1, h.1.inv2 g.mul_inv⟩, (Submonoid.mem_units_iff _ _).2
      ⟨h.2, fun z a => Commute.units_inv_right (h.2 z a)⟩⟩⟩
theorem entry_bound_mono {A : Matrix ι κ K} (a : RationalPeriodMap v r A) (h : r ≤ s) : RationalPeriodMap v s A := fun i j => (a i j).trans h
theorem entry_bound_neg {A : Matrix ι κ K} (a : RationalPeriodMap v r A) : RationalPeriodMap v r (-A) := fun i j => (v.ν.map_neg _).trans_le (a i j)
theorem entry_bound_of_near_one_mul [Finite κ] {A : SquareMatrix n K} {X Y : Matrix (Fin n) κ K} (a : RationalPeriodMap v r (A - 1)) (hrZeroCond : 0 ≤ r) (r1 : r < 1) (e : A * X = Y)
    (y : RationalPeriodMap v s Y) : RationalPeriodMap v s X := fun i j => by
  haveI : Nonempty (Fin n × κ) := ⟨(i, j)⟩
  obtain ⟨⟨p, q⟩, m⟩ := Finite.exists_max fun x : Fin n × κ => v.ν (X x.1 x.2)
  have o := v.ν.nonneg (X p q)
  have t : RationalPeriodMap v (max s (r * v.ν (X p q))) (Y + -((A - 1) * X)) := (entry_bound_mono y le_sup_left).add
    (entry_bound_neg (entry_bound_mono (a.mul (fun i j => m (i, j)) hrZeroCond o) le_sup_right))
  rw [Matrix.sub_mul, Matrix.one_mul, e, neg_sub, add_sub_cancel] at t
  exact (m (i, j)).trans ((le_max_iff.1 (t p q)).elim id fun c => le_trans (by nlinarith) ((v.ν.nonneg _).trans (y i j)))
theorem mem_aut_of_mem_congruence (h : k ∈ congruenceSubgroup3 L v r) : k ∈ G L K := h.1
theorem bounded_of_mem_congruence (h : k ∈ congruenceSubgroup3 L v r) : Control v 1 k := ⟨((Submonoid.mem_units_iff _ _).1 h.2).1.1, ((Submonoid.mem_units_iff _ _).1 h.2).2.1⟩
theorem sub_one_bounded_of_mem_congruence (h : k ∈ congruenceSubgroup3 L v r) (hrZeroCond : 0 ≤ r) : RationalPeriodMap v r (k.1 - 1) :=
  entry_bound_mono ((Submonoid.mem_units_iff _ _).1 h.2).1.2 (abs_of_nonneg hrZeroCond).le
theorem entry_bound_one_of_near_one {A : SquareMatrix n K} (p : RationalPeriodMap v r (A - 1)) (r1 : r ≤ 1) : RationalPeriodMap v 1 A := by simpa using (entry_bound_mono p r1).add entryBound_one
theorem model_dimension_formula (hrZeroCond : 0 ≤ r) (r1 : r ≤ 1) (a : k ∈ G L K) (p : RationalPeriodMap v r (k.1 - 1)) (q : RationalPeriodMap v 1 k⁻¹.1) : k ∈ congruenceSubgroup3 L v r :=
  ⟨a, (Submonoid.mem_units_iff _ _).2 ⟨⟨entry_bound_one_of_near_one p r1, entry_bound_mono p (le_abs_self r)⟩, q, by
    have := q.mul (entry_bound_neg p) one_pos.le hrZeroCond
    rw [neg_sub, mul_sub, mul_one, k.inv_mul, one_mul] at this
    exact entry_bound_mono this (le_abs_self r)⟩⟩
theorem congruence_mono (hrZeroCond : 0 ≤ r) (h : r ≤ s) (s1 : s ≤ 1) : congruenceSubgroup3 L v r ≤ congruenceSubgroup3 L v s := fun _ a =>
  model_dimension_formula (hrZeroCond.trans h) s1 (mem_aut_of_mem_congruence a) (entry_bound_mono (sub_one_bounded_of_mem_congruence a hrZeroCond) h) (bounded_of_mem_congruence a).2
theorem conj_mem_congruence (a : g ∈ G L K) (p : Control v b g) (exists_injective_family_of_distinct_fibers : 0 ≤ b) (h : k ∈ congruenceSubgroup3 L v r) (hrZeroCond : 0 ≤ r) (e : b * r * b ≤ s) (s1 : s ≤ 1) :
    g⁻¹ * k * g ∈ congruenceSubgroup3 L v s := by
  have t : ∀ k ∈ congruenceSubgroup3 L v r, RationalPeriodMap v s ((g⁻¹ * k * g).1 - 1) := fun k h => by
    have := (p.2.mul (sub_one_bounded_of_mem_congruence h hrZeroCond) exists_injective_family_of_distinct_fibers hrZeroCond).mul p.1 (mul_nonneg exists_injective_family_of_distinct_fibers hrZeroCond) exists_injective_family_of_distinct_fibers
    rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
    exact entry_bound_mono this e
  refine model_dimension_formula (le_trans (by positivity) e) s1 (mul_mem (mul_mem (inv_mem a) (mem_aut_of_mem_congruence h)) a) (t k h) ?_
  rw [show (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g by group]
  exact entry_bound_one_of_near_one (t _ (inv_mem h)) s1
theorem coeff_degree_bound_mul (p : Control v r g) (q : Control v s k) (hrZeroCond : 0 ≤ r) (s0 : 0 ≤ s) : Control v (r * s) (g * k) :=
  ⟨p.1.mul q.1 hrZeroCond s0, mul_comm s r ▸ q.2.mul p.2 s0 hrZeroCond⟩
theorem isLinearApproach_inv (p : Control v r g) : Control v r g⁻¹ := ⟨p.2, p.1⟩
variable [CharZero K]
theorem center_elements_commute {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) {a c : SquareMatrix n K} (p : a ∈ lieCenter L K) (q : c ∈ lieCenter L K) : a * c = c * a :=
  ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero hIndexJ).isUnit).mul_left_cancel (by
    rw [← central_killing_symmetric (z := a * c) fun x => by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc], transpose_mul, mul_assoc, central_killing_symmetric p,
      ← mul_assoc, central_killing_symmetric q, mul_assoc])
theorem map_mem_lieGroup {g : FiniteGrowthAlgebra n} (h : g ∈ G L ℚ) : GeneralLinearGroup.map (Rat.castHom K) g ∈ G L K :=
  mem_G_iff.2 ⟨isHom_intMatrixToReal _ (mem_G_iff.1 h).1, fun z a => Matrix.ext fun i j => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have u : ∀ (q : ℚ) x, φ (q * x) = q * φ x := fun q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
    have p : ∀ A : SquareMatrix n ℚ, (A.map (Rat.castHom K) * z).map φ = A * z.map φ ∧ (z * A.map (Rat.castHom K)).map φ = z.map φ * A := fun A =>
      ⟨Matrix.ext fun i j => by simp [mul_apply, u], Matrix.ext fun i j => by simp [mul_apply, mul_comm (z _ _), mul_comm (φ _), u]⟩
    have := (mem_G_iff.1 h).2 (z.map φ) fun x => by rw [← (p _).1, ← (p _).2, ad_map_ringHom, a]
    rw [← (p _).1, ← (p _).2] at this
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)⟩
end
theorem entry_bound_smul_int_matrix {ι κ : Type} {l : ℕ} [Fact l.Prime] (c : ℚ) (B : Matrix ι κ ℤ) :
    RationalPeriodMap (padicVal l) ‖(c : ℚ_[l])‖ ((c • B.map Int.cast : Matrix ι κ ℚ).map (Rat.castHom _)) := fun i j => by
  change ‖((c * (B i j : ℚ) : ℚ) : ℚ_[l])‖ ≤ _
  rw [Rat.cast_mul, norm_mul, Rat.cast_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
theorem padic_bounds_iff_int_scaled {ι κ : Type} {A : Matrix ι κ ℚ} (c : ℚ) (c0 : c ≠ 0) {r : pairConsistencyIndicator → ℝ} (e : ∀ l : pairConsistencyIndicator, ‖(c : ℚ_[l])‖ = r l) :
    (∀ l : pairConsistencyIndicator, RationalPeriodMap (padicVal l) (r l) (A.map (Rat.castHom _))) ↔ ∃ B : Matrix ι κ ℤ, c • B.map Int.cast = A := by
  refine ⟨fun h => ⟨fun i j => (A i j / c).num, Matrix.ext fun i j => ?_⟩, fun ⟨B, h⟩ l => h ▸ e l ▸ entry_bound_smul_int_matrix c B⟩
  have : (A i j / c).den = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a => a.coprime_iff_not_dvd.1
    (@coprime_den_of_norm_le_one p ⟨a⟩ _ (by
      rw [Rat.cast_div, norm_div]; exact div_le_one_of_le₀ ((h ⟨p, a⟩ i j).trans_eq (e ⟨p, a⟩).symm) (norm_nonneg _)))
  change c * ((A i j / c).num : ℚ) = _
  rw [(Rat.den_eq_one_iff _).1 this, mul_div_cancel₀ _ c0]
section
variable {n : ℕ} {g : FiniteGrowthAlgebra n} {M : ℕ}
theorem map_sub_one3 {K : Type} [Field K] [CharZero K] (A : SquareMatrix n ℚ) : A.map (Rat.castHom K) - 1 = (A - 1).map (Rat.castHom K) := by
  have := (Rat.castHom K).mapMatrix.map_sub A 1
  rw [map_one] at this
  exact this.symm
theorem intMatrix_denom_iff (m : 0 < M) : (∀ l : pairConsistencyIndicator, Control (padicVal l) ‖(M : ℚ_[l])‖⁻¹ (shiftedCoordEval l g)) ↔ Lower2 M g.1 := by
  have m0 : (M : ℚ) ≠ 0 := by positivity
  have t := fun A : SquareMatrix n ℚ => padic_bounds_iff_int_scaled (A := A) (M : ℚ)⁻¹ (inv_ne_zero m0) (r := fun l => ‖(M : ℚ_[l])‖⁻¹) fun l => by simp
  simp only [inv_smul_eq_iff₀ m0] at t
  refine (forall_and.trans ((t g.1).and (t g⁻¹.1))).trans ?_
  rw [Lower2, ← coe_units_inv]
  exact ⟨fun ⟨⟨A, a⟩, B, b⟩ => ⟨m, ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero, A, B, a, b⟩, fun ⟨_, _, A, B, a, b⟩ => ⟨⟨A, a⟩, B, b⟩⟩
theorem exists_denominator_bound2 (g : FiniteGrowthAlgebra n) : ∃ N, Lower2 N g.1 := by
  have e : ∀ (z : SquareMatrix n ℚ) (k : ℕ), Transfer4.queryKey ((k : ℤ) • z.num) = ((k * z.den : ℕ) : ℚ) • z := fun z k => Matrix.ext fun i j => by
    have d : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Matrix.smul_apply, ← z.num_div_den, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ d]
    exact (Int.cast_mul _ _).trans (by rw [Int.cast_natCast])
  exact ⟨_, Nat.pos_of_ne_zero (mul_ne_zero g.1⁻¹.den_ne_zero g.1.den_ne_zero), ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero,
    _, _, e _ _, mul_comm g.1.den _ ▸ e _ _⟩
theorem entry_bound_sub_one_of_congruent {q l : ℕ} [Fact l.Prime] {α : SquareMatrix n ℚ} (h : Transfer4.Eqv q M α 1) (c : l.Coprime q) :
    RationalPeriodMap (padicVal l) ‖(M : ℚ_[l])‖ (α.map (Rat.castHom _) - 1) := by
  obtain ⟨j, A, e⟩ := h
  have q0 : (q : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by rintro h; simp [Nat.cast_eq_zero.1 h, (Fact.out : l.Prime).ne_one] at c)
  rw [map_sub_one3, (eq_inv_smul_iff₀ q0).2 e, smul_smul]
  exact entry_bound_mono (entry_bound_smul_int_matrix _ A) (by simp [Padic.norm_natCast_eq_one_iff.2 c])
theorem reindexRat_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (x : Vec2 c ℝ) :
    reindexRat (α * β) x = reindexRat α (reindexRat β x) := (congrArg (· *ᵥ x) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec _ _ _).symm
theorem reindexRat_one2 (x : Vec2 n ℝ) : reindexRat 1 x = x := (congrArg (· *ᵥ x) realMatrix_one).trans (one_mulVec x)
theorem reindexRat_intCast (γ : IntGL n) (x : Vec2 n ℝ) : reindexRat (std_properties γ).1 x = act2 γ x := congrArg (· *ᵥ x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
end
variable {D : Datum2} {g : FiniteGrowthAlgebra D.n} {M : ℕ}
theorem mem_aut_rat_of_padic_congruence (p : ℕ) [Fact p.Prime] (hStep16 : 3 ≤ p) (h : harm D.L g.1) (a : RationalPeriodMap (padicVal p) ‖(p : ℚ_[p])‖ ((shiftedCoordEval p g).1 - 1)) : g ∈ G D.L ℚ := by
  have c : ∀ z, z ∈ Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ)) ↔ z ∈ lieCenter D.L ℚ := fun z =>
    ⟨fun a x => (a _ ⟨x, rfl⟩).symm, fun a _ ⟨x, e⟩ => e ▸ (a x).symm⟩
  refine mem_G_iff.2 ⟨h, fun z m => ((Units.mul_inv_eq_iff_eq_mul g).1 (torsion_card_eq_of_base_change (fun a p b q => center_elements_commute D.mem ((c a).1 p) ((c b).1 q))
    (fun z m o => ?_) (fun z m => (c _).2 fun x => ?_) hStep16 exists_int_eq_of_padicInt (fun i j => ?_)
    (entry_bound_of_near_one_mul a (norm_nonneg _) Padic.norm_p_lt_one (shiftedCoordEval p g).mul_inv entryBound_one) z ((c z).2 m))).symm⟩
  · have u := map_commute_ad (Rat.castHom ℝ) ((c z).1 m)
    have := trace_mul_pos D.mem.2 (z := z.map (Rat.castHom ℝ)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, central_killing_symmetric u, mul_assoc, mul_assoc,
        ((Commute.one_right _).add_right ((Commute.pow_right (u _) 2).smul_right _)).eq])
      fun e => o (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j))
    rw [← Matrix.map_mul, show ((z * z).map (Rat.castHom ℝ)).trace = ((z * z).trace : ℚ) by simp [trace]] at this
    exact_mod_cast this
  · rw [← one_mulVec x, ← g.mul_inv, ← mulVec_mulVec, h.ad_mulVec_eq_conj g.mul_inv]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc z, (c z).1 m, mul_assoc]
  · have := a i j
    change ‖(((p : ℚ)⁻¹ * (g.1 - 1) i j : ℚ) : ℚ_[p])‖ ≤ 1
    rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((congrArg norm (congrFun₂ (map_sub_one3 g.1) i j)).symm.trans_le this) (norm_nonneg _)
theorem hom_of_maps_point_into_domain (h : harm D.L g.1) {x} (a : x ∈ D.X) (b : reindexRat g.1 x ∈ D.X) : D.Hom D g.1 := ⟨h, fun y c => by
  rw [Datum2.X, hermitianDomain2, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (reindexRat g.1) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn (F := periodPoints2 D.L) ⟨x, a, rfl⟩ (Set.image_subset_iff.2 fun z m =>
      (isHom_intMatrixToReal (Rat.castHom ℝ) h).periodPoints2 (GeneralLinearGroup.map (Rat.castHom ℝ) g).mul_inv (connectedComponentIn_subset _ _ m)) ⟨y, c, rfl⟩⟩
theorem mem_arithmetic_iff : g ∈ Q D ↔ g ∈ G D.L ℚ ∧ D.Hom D g.1 := and_congr_right' ⟨fun h => by
  have o : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨fun x => by simp, fun y a => (congrArg (· ∈ D.X) (reindexRat_one2 y)).mpr a⟩
  | mul a b _ _ p q => exact ⟨harm.mul p.1 q.1, fun y c => (congrArg (· ∈ D.X) (reindexRat_mul a.1 b.1 y)).mpr (p.2 _ (q.2 y c))⟩
  | inv a _ p => exact hom_of_maps_point_into_domain (harm.inv2 p.1 a.mul_inv) (p.2 _ o) ((congrArg (· ∈ D.X)
      ((reindexRat_mul a⁻¹.1 a.1 _).symm.trans (by rw [a.inv_mul, reindexRat_one2]))).mpr o), fun h => Subgroup.subset_closure h⟩
theorem mapsTo_domain_of_mem_arithmetic (h : g ∈ Q D) {x} (a : x ∈ D.X) : reindexRat g.1 x ∈ D.X := (mem_arithmetic_iff.1 h).2.2 x a
theorem local_image_mem_aut (h : g ∈ Q D) (l : ℕ) [Fact l.Prime] : shiftedCoordEval l g ∈ G D.L ℚ_[l] := map_mem_lieGroup h.1
theorem mem_principalCongruence_iff2 (m : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M) :
    g ∈ (D.level2 M).map std_properties ↔ g ∈ Q D ∧ ∀ l : pairConsistencyIndicator, shiftedCoordEval l g ∈ congruenceSubgroup3 D.L (padicVal l) ‖(M : ℚ_[l])‖ := by
  have t := fun A : SquareMatrix D.n ℚ => padic_bounds_iff_int_scaled (A := A) M (by positivity) (r := fun l => ‖(M : ℚ_[l])‖) fun l => by simp
  have u := fun A : SquareMatrix D.n ℚ => padic_bounds_iff_int_scaled (A := A) 1 one_ne_zero (r := fun _ => 1) fun l => by simp
  have w : ∀ γ : IntGL D.n, sameValueAt M γ.1 1 ↔ ∀ l : pairConsistencyIndicator, RationalPeriodMap (padicVal l) ‖(M : ℚ_[l])‖ ((shiftedCoordEval l (std_properties γ)).1 - 1) := fun γ => by
    refine Iff.trans ?_ ((t ((std_properties γ).1 - 1)).symm.trans (forall_congr' fun l => by rw [← map_sub_one3]; rfl))
    have e : ∀ i j, ((std_properties γ).1 - 1) i j = ((γ.1 - 1) i j : ℤ) := fun i j => by
      simp only [Matrix.sub_apply, one_apply]; push_cast; rfl
    refine ⟨fun h => ?_, fun ⟨B, h⟩ i j => ⟨B i j, ?_⟩⟩
    · choose B h using h
      exact ⟨of B, Matrix.ext fun i j => by simp [e, h]⟩
    · exact_mod_cast (show (M : ℚ) * (B i j : ℚ) = _ from (congrFun₂ h i j).trans (e i j)).symm
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨a, b⟩ := ((canonical_heights_holds3 D M).1 γ).1 h
    have q : std_properties γ ∈ Q D := mem_arithmetic_iff.2 ⟨mem_aut_rat_of_padic_congruence 3 le_rfl (cast_matrix_intertwines_ad a) (entry_bound_mono ((w γ).1 b ⟨3, Nat.prime_three⟩) (padic_norm_natCast_anti_dvd base_ad_cube_mul_vec)), ((canonical_heights_holds3 D M).2 γ a).2.2⟩
    exact ⟨q, fun l => model_dimension_formula (norm_nonneg _) (norm_natCast_le_one7 M) (local_image_mem_aut q l) ((w γ).1 b l) ((u (std_properties γ⁻¹).1).2 ⟨_, one_smul _ _⟩ l)⟩
  · obtain ⟨A, p⟩ := (u g.1).1 fun l => (bounded_of_mem_congruence (b l)).1
    obtain ⟨B, q⟩ := (u g⁻¹.1).1 fun l => (bounded_of_mem_congruence (b l)).2
    rw [one_smul] at p q
    have e : A * B = 1 := map_injective (Int.cast_injective (α := ℚ)) ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ _ p q).trans (g.mul_inv.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)))
    obtain ⟨γ, rfl⟩ : ∃ γ, std_properties γ = g := ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, Units.ext p⟩
    refine ⟨γ, Subgroup.subset_closure ⟨⟨homogeneous_trans (Int.castRingHom ℚ) Int.cast_injective (mem_arithmetic_iff.1 a).2.1, Set.Subset.antisymm
      (Set.image_subset_iff.2 fun y c => ?_) fun y c => ⟨_, mapsTo_domain_of_mem_arithmetic (inv_mem a) c, ?_⟩⟩, (w γ).2 fun l => sub_one_bounded_of_mem_congruence (b l) (norm_nonneg _)⟩, rfl⟩
    · exact (reindexRat_intCast γ y ▸ mapsTo_domain_of_mem_arithmetic a c :)
    · rw [← reindexRat_intCast, ← reindexRat_mul, Units.mul_inv, reindexRat_one2]
theorem exists_arithmetic_of_congruent (p : ℕ) [Fact p.Prime] (hStep16 : 3 ≤ p) {q : ℕ} {α : SquareMatrix D.n ℚ} (h : D.Hom D α) (c : p.Coprime q) (d : p ∣ M)
    (e : Transfer4.Eqv q M α 1) : ∃ g ∈ Q D, g.1 = α := by
  have a := entry_bound_mono (entry_bound_sub_one_of_congruent e c) (padic_norm_natCast_anti_dvd d)
  obtain ⟨g, rfl⟩ : IsUnit α := (isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun o => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 o
    refine x0 (funext fun i => (Rat.cast_eq_zero (α := ℚ_[p])).1 (norm_le_zero_iff.1 (entry_bound_of_near_one_mul (X := fun i (_ : Unit) => (x i : ℚ_[p])) (Y := 0) a
      (norm_nonneg _) Padic.norm_p_lt_one (Matrix.ext fun i _ => ?_) (fun _ _ => (padicVal p).ν.map_zero.le) i ())))
    exact ((Rat.castHom ℚ_[p]).map_mulVec α x i).symm.trans (by simp [hx])
  exact ⟨g, mem_arithmetic_iff.2 ⟨mem_aut_rat_of_padic_congruence p hStep16 h.1 a, h⟩, rfl⟩
theorem arithmetic_group_properties_hold : arithmeticGroupFacts := fun _ => ⟨fun g h => ⟨fun _ => map_mem_lieGroup h, mem_arithmetic_iff.trans ⟨fun a => ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _),
  rfl, a.2⟩, fun a => ⟨h, a.2.2⟩⟩, fun ⟨_, a, b⟩ => mem_arithmetic_iff.2 ⟨h, hom_of_maps_point_into_domain (mem_G_iff.1 h).1 a b⟩⟩, fun _ _ m => ⟨intMatrix_denom_iff m, mem_principalCongruence_iff2 m⟩,
  fun _ _ h c => exists_arithmetic_of_congruent 3 le_rfl h c.symm dvd_rfl⟩
theorem hNormHeight2 (h : isIrreducibleDatum D) : E.SourceSlot D := fun a p => by
  let U : RationalSubspace D.n := ⟨⟨⟨{a | ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a = 0}, fun p q y c => by rw [ratCast_add, mulVec_add, p y c, q y c, add_zero]⟩,
    fun y _ => by rw [show countable_algebraicClosure_rat 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]⟩, fun c a p y d => by
      rw [show countable_algebraicClosure_rat (c • a) = (c : ℝ) • countable_algebraicClosure_rat a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, p y d, smul_zero]⟩
  refine (h.2 U fun x a p y c => ?_).elim (fun e => e.le p) fun e => absurd (eq_zero_of_ad_eq_zero D.mem (matrix_ext_of_dot_mul_vec fun u x => ?_)) h.1
  · have := apply_eq_zero_of_exp_vanish (ad D.L ℝ (countable_algebraicClosure_rat x)) ((ad D.L ℝ (countable_algebraicClosure_rat a)).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun t => by
      rw [← ad_smul]; exact (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (p _ (exp_ad_mem_hermitianDomain _ c)))
    replace this : ad D.L ℝ (ad D.L ℝ (countable_algebraicClosure_rat x) *ᵥ y) *ᵥ countable_algebraicClosure_rat a = 0 := (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 this)
    rwa [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, p y c, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec, ad_cast_mulVec_cast] at this
  · rw [ad_mulVec_mem_of_generators (W := ⊥) (U := ⊤) (fun x m => e.ge m _ (mem_connectedComponentIn D.mem)) x mem_realSpan_top, zero_mulVec]
abbrev levelCongruenceSubgroup (D : Datum2) (M : ℕ) (l : ℕ) [Fact l.Prime] := congruenceSubgroup3 D.L (padicVal l) ‖(M : ℚ_[l])‖
section
variable {N l : ℕ} [Fact l.Prime] {g k : padicGL D.n l}
theorem congruence_anti_of_dvd (h : M ∣ N) : levelCongruenceSubgroup D N l ≤ levelCongruenceSubgroup D M l := congruence_mono (norm_nonneg _) (padic_norm_natCast_anti_dvd h) (norm_natCast_le_one7 M)
theorem conj_mem_congruence_of_denominator (n : 0 < N) (a : g ∈ G D.L ℚ_[l]) (p : Control (padicVal l) ‖(N : ℚ_[l])‖⁻¹ g) (h : k ∈ levelCongruenceSubgroup D (M * N ^ 2) l) :
    g⁻¹ * k * g ∈ levelCongruenceSubgroup D M l := conj_mem_congruence a p (by positivity) h (norm_nonneg _) (by
  have := (norm_natCast_pos (p := l) n).ne'
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; apply le_of_eq; field_simp) (norm_natCast_le_one7 M)
end
end PureShimura2.PadicLevelBounds.AdelicCongruence
