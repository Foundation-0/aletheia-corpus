/- Reading edition
Combines indicator weight estimates, Frobenius substitution identities and copy embeddings
to establish the first stage of null membership for auxiliary products.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatementsPart3
import P.CoordinateModels.W.WeightFiltrationDegreeCalculus

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

namespace MainProof5

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem index_weight_eq_sum_support3 (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem mem_weight_at_most_of_le15 {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem one_mem_weight_at_most7 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem weight_at_most_mul_le4 (x y : ℝ) : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

theorem mem_submodule_mul_mono {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoordPolynomial K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem weight_at_most_mono12 {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y := fun _ hQ => mem_weight_at_most_of_le15 hQ h

theorem mul_mem_mul_weight_at_most_right (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightAtMost p dep K ω x * weightAtMost p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_submodule_mul_mono le_rfl (weight_at_most_mul_le4 x y) h1

theorem mul_mem_mul_weight_at_most_left (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ weightAtMost p dep K ω x) (hQ : Q ∈ M * weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_weight_at_most_right M hQ hP

theorem mul_mem_prod_mul_weight_at_most (A B : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) : P * Q ∈ (A * B) * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightAtMost p dep K ω x * (B * weightAtMost p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_submodule_mul_mono le_rfl (weight_at_most_mul_le4 x y) h1

theorem mem_mul_weight_at_most_mono (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P : CoordPolynomial K dep} (hP : P ∈ M * weightAtMost p dep K ω x) (h : x ≤ y) :
    P ∈ M * weightAtMost p dep K ω y :=
  mem_submodule_mul_mono le_rfl (weight_at_most_mono12 h) hP

theorem mem_mul_weight_at_most_zero (M : Submodule K (CoordPolynomial K dep)) {P : CoordPolynomial K dep} (hP : P ∈ M) : P ∈ M * weightAtMost p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (one_mem_weight_at_most7 (p := p) (ω := ω))

theorem prod_mem_weight_at_most5 {α : Type} (S : Finset α) (f : α → CoordPolynomial K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most7
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _)) (ih fun i polynomialCopy => h i (Finset.mem_insert_of_mem polynomialCopy))

end gen

section exists_generic_point_endomorphism
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem prod_weight_bound_and_mem_sup3 {α : Type} [DecidableEq α] (M : Submodule K (CoordPolynomial K dep)) (A : α → Submodule K (CoordPolynomial K dep))
    (y : α → CoordPolynomial K dep) {a b c e β : ℝ} (hEAddLe : e + a ≤ β) (hbLe : b ≤ β) (hcLe4 : c ≤ β)
    (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b) (hc : ∀ i, y i ∈ weightAtMost p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔ M * weightAtMost p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weight_at_most7
    · have h1 : (1 : CoordPolynomial K dep) ∈ (1 : Submodule K (CoordPolynomial K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_weight_at_most7 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ihx, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_weight_at_most_of_le15 (mul_mem_weightAtMost (hA j hx) (ihx hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hySum⟩ := Submodule.mem_sup.1 (hy j)
    have hx1Weight : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hWitness => mul_mem_weightAtMost (ihx hu) hWitness) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hySum]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_at_most_mono _ (mul_mem_prod_mul_weight_at_most _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_at_most_mono _ (mul_mem_mul_weight_at_most_right M hy2 hx1Weight) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hEAddLe hn])
    · exact mem_mul_weight_at_most_mono _ (mul_mem_mul_weight_at_most_left M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_bivariate_monomial (U : Fin 2 → CoordPolynomial K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem support_exponent_sum_le {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aeval_mem_weight_at_most2 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → CoordPolynomial K dep) (hU : ∀ i, U i ∈ weightAtMost p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weightAtMost p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_bivariate_monomial]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (pow_mem_weight_le (hU 0) _) (pow_mem_weight_le (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_exponent_sum_le hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem pow_sub_pow_mem_mul_weight_at_most3 (M : Submodule K (CoordPolynomial K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : CoordPolynomial K dep}
    (hu : u ∈ weightAtMost p dep K ω e) (hu' : u' ∈ weightAtMost p dep K ω e) (hd : u - u' ∈ M * weightAtMost p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * weightAtMost p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ weightAtMost p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i polynomialCopy => mem_weight_at_most_of_le15 (mul_mem_weightAtMost (pow_mem_weight_le hu i) (pow_mem_weight_le hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 polynomialCopy
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using mul_mem_mul_weight_at_most_right M hd hs

theorem aeval_sub_aeval_mem_mul_weight_at_most2 (M : Submodule K (CoordPolynomial K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → CoordPolynomial K dep)
    (hU : ∀ i, U i ∈ weightAtMost p dep K ω e) (hU' : ∀ i, U' i ∈ weightAtMost p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * weightAtMost p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * weightAtMost p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_bivariate_monomial, aeval_bivariate_monomial, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_exponent_sum_le hh hs
  refine add_mem (mem_mul_weight_at_most_mono M (mul_mem_mul_weight_at_most_right M (pow_sub_pow_mem_mul_weight_at_most3 M he (hU 0) (hU' 0) (hd 0) _) (pow_mem_weight_le (hU 1) _)) ?_)
    (mem_mul_weight_at_most_mono M (mul_mem_mul_weight_at_most_left M (pow_mem_weight_le (hU' 0) _) (pow_sub_pow_mem_mul_weight_at_most3 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end exists_generic_point_endomorphism

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem homogeneous_frobenius_lift_mem_weight_at_most {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : wittFrobeniusSubstitution p dep K f ∈ weightAtMost p dep K 1 δ :=
  SevenSlotEmbedding.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight h0 hf)

theorem alg_hom_map_aeval {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem coeff_zero_eq_constantCoeff2 {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem ev_frobenius_X_eq_coeff_zero_pow {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : CoordinateFamily p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [wittFrobeniusSubstitution, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem frobenius_X_eq_witt_coeff_zero_pow {r m : ℕ} (l : AuxVar2 r) : wittFrobeniusSubstitution p (auxVarDepth r m) K (X l) = (wittVariables p (auxVarDepth r m) K l).coeff 0 ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X]
  show (wittVariables p (auxVarDepth r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def linearPair (r : ℕ) : Fin 2 → MvPolynomial (AuxVar2 r) K := ![X AuxVar2.a, X AuxVar2.c - X AuxVar2.a]
variable (K) in
def unitProductPair (r : ℕ) : Fin 2 → MvPolynomial (AuxVar2 r) K := ![X AuxVar2.unitA ^ r * X AuxVar2.prodA, X AuxVar2.unitB ^ r * X AuxVar2.base_specialization]

theorem ev_aux_pair_frobeniusLift {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (constantDepth 2 (m + 1)) (auxiliaryWittPair p K r m) (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K h) = wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval (unitProductPair K r) h) := by
  have key : (ev K (constantDepth 2 (m + 1)) (auxiliaryWittPair p K r m)).comp (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K) =
      (wittFrobeniusSubstitution p (auxVarDepth r m) K).comp (aeval (unitProductPair K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, ev_frobenius_X_eq_coeff_zero_pow]
    fin_cases i
    · simp only [auxiliaryWittPair, unitProductPair, Fin.zero_eta, Matrix.cons_val_zero]
      rw [coeff_zero_eq_constantCoeff2, map_mul, map_pow, ← coeff_zero_eq_constantCoeff2, ← coeff_zero_eq_constantCoeff2, map_mul, map_pow, frobenius_X_eq_witt_coeff_zero_pow, frobenius_X_eq_witt_coeff_zero_pow]
      ring
    · simp only [auxiliaryWittPair, unitProductPair, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeff_zero_eq_constantCoeff2, map_mul, map_pow, ← coeff_zero_eq_constantCoeff2, ← coeff_zero_eq_constantCoeff2, map_mul, map_pow, frobenius_X_eq_witt_coeff_zero_pow, frobenius_X_eq_witt_coeff_zero_pow]
      ring
  exact DFunLike.congr_fun key h

theorem rel_two_eq_pair_sub_zero (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (AuxVar2 r) K) = linearPair K r 0 - unitProductPair K r 0 := by
  simp [rel, linearPair, unitProductPair]

theorem rel_four_add_three_eq_pair_sub_one (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (AuxVar2 r) K) = linearPair K r 1 - unitProductPair K r 1 := by
  simp [rel, linearPair, unitProductPair]
  ring

theorem polynomial_copy_eq_rename {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    polynomialCopy K d r h i = rename (fun y => (y, i)) (aeval (linearPair K r) h) := by
  rw [alg_hom_map_aeval, polynomialCopy]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [linearPair]

theorem linear_pair_homogeneous {r : ℕ} (j : Fin 2) : (linearPair K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem unit_product_pair_homogeneous {r : ℕ} (j : Fin 2) : (unitProductPair K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem linear_pair_lift_weight_bound {r m : ℕ} (j : Fin 2) : wittFrobeniusSubstitution p (auxVarDepth r m) K (linearPair K r j) ∈ weightAtMost p (auxVarDepth r m) K 1 1 := by
  simpa using homogeneous_frobenius_lift_mem_weight_at_most (p := p) (dep := auxVarDepth r m) (fun _ => Nat.le_add_left 1 m) (linear_pair_homogeneous (K := K) (r := r) j)

theorem unit_product_pair_lift_weight_bound {r m : ℕ} (j : Fin 2) : wittFrobeniusSubstitution p (auxVarDepth r m) K (unitProductPair K r j) ∈ weightAtMost p (auxVarDepth r m) K 1 ((r : ℝ) + 1) := by
  simpa using homogeneous_frobenius_lift_mem_weight_at_most (p := p) (dep := auxVarDepth r m) (fun _ => Nat.le_add_left 1 m) (unit_product_pair_homogeneous (K := K) (r := r) j)

end copy

section PadicPrime
variable {p : ℕ} [Fact p.Prime]

theorem lift_pair_sub_mem_relation_mul (hR : frobeniusRelationsMembership) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (linearPair _ r) h) - wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (unitProductPair _ r) h) ∈
      auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k * weightAtMost p (auxVarDepth r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [alg_hom_map_aeval, alg_hom_map_aeval]
  refine aeval_sub_aeval_mem_mul_weight_at_most2 _ (by positivity) _ _ (fun i => mem_weight_at_most_of_le15 (linear_pair_lift_weight_bound i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => unit_product_pair_lift_weight_bound i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show linearPair (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r ((fun i => i) ⟨0, by omega⟩) - unitProductPair _ r ((fun i => i) ⟨0, by omega⟩) =
      linearPair _ r 0 - unitProductPair _ r 0 from rfl, ← rel_two_eq_pair_sub_zero]
    exact mem_mul_weight_at_most_zero _ (hR p r m k 2 hk)
  · rw [show linearPair (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r ((fun i => i) ⟨1, by omega⟩) - unitProductPair _ r ((fun i => i) ⟨1, by omega⟩) =
      linearPair _ r 1 - unitProductPair _ r 1 from rfl, ← rel_four_add_three_eq_pair_sub_one, map_add]
    exact mem_mul_weight_at_most_zero _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end PadicPrime

section weight_bound_of_four_indicators
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem weight_bound_of_four_indicators {Q : CoordPolynomial K (auxVarDepth r m)} (ω : AuxVar2 r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.prodA}) A) (h2 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.base_specialization}) A)
    (h3 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.unitA}) B) (h4 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.unitB}) B)
    (h5 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ)) 0) :
    Q ∈ weightAtMost p (auxVarDepth r m) K ω (ω AuxVar2.prodA * A + ω AuxVar2.base_specialization * A + ω AuxVar2.unitA * B + ω AuxVar2.unitB * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω AuxVar2.prodA * indicatorWeight2 {AuxVar2.prodA} x + ω AuxVar2.base_specialization * indicatorWeight2 {AuxVar2.base_specialization} x + ω AuxVar2.unitA * indicatorWeight2 {AuxVar2.unitA} x +
      ω AuxVar2.unitB * indicatorWeight2 {AuxVar2.unitB} x + (∑ y, ω y) * indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω AuxVar2.prodA) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.prodA} x)
    have hProdBWeightNonneg := mul_nonneg (hω AuxVar2.base_specialization) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.base_specialization} x)
    have hUnitAWeightNonneg := mul_nonneg (hω AuxVar2.unitA) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.unitA} x)
    have hUnitBWeightNonneg := mul_nonneg (hω AuxVar2.unitB) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.unitB} x)
    have hComplWeightNonneg := mul_nonneg hS (SevenSlotEmbedding.indicatorWeight_nonneg ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x)
    by_cases hx : x ∈ ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB} : Finset (AuxVar2 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : indicatorWeight2 {AuxVar2.prodA} (AuxVar2.prodA : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at n1 ⊢; linarith
      · have : indicatorWeight2 {AuxVar2.base_specialization} (AuxVar2.base_specialization : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at hProdBWeightNonneg ⊢; linarith
      · have : indicatorWeight2 {AuxVar2.unitA} (AuxVar2.unitA : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at hUnitAWeightNonneg ⊢; linarith
      · have : indicatorWeight2 {AuxVar2.unitB} (AuxVar2.unitB : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at hUnitBWeightNonneg ⊢; linarith
    · have : indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x = 1 := by
        show (if x ∈ ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ : Finset (AuxVar2 r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at hComplWeightNonneg ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have e : indexWeight p (fun x => ω AuxVar2.prodA * indicatorWeight2 {AuxVar2.prodA} x + ω AuxVar2.base_specialization * indicatorWeight2 {AuxVar2.base_specialization} x + ω AuxVar2.unitA * indicatorWeight2 {AuxVar2.unitA} x +
      ω AuxVar2.unitB * indicatorWeight2 {AuxVar2.unitB} x + (∑ y, ω y) * indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x) a =
      ω AuxVar2.prodA * indexWeight p (indicatorWeight2 {AuxVar2.prodA}) a + ω AuxVar2.base_specialization * indexWeight p (indicatorWeight2 {AuxVar2.base_specialization}) a + ω AuxVar2.unitA * indexWeight p (indicatorWeight2 {AuxVar2.unitA}) a +
      ω AuxVar2.unitB * indexWeight p (indicatorWeight2 {AuxVar2.unitB}) a + (∑ y, ω y) * indexWeight p (indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ)) a := by
    simp only [index_weight_eq_sum_support3, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hAuxWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h1 a ha) (hω AuxVar2.prodA)
  have hProdBWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h2 a ha) (hω AuxVar2.base_specialization)
  have hUnitAWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h3 a ha) (hω AuxVar2.unitA)
  have hUnitBWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h4 a ha) (hω AuxVar2.unitB)
  have hSWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h5 a ha) hS
  have := indexWeight_mono (p := p) hle a
  rw [e] at this
  linarith

end weight_bound_of_four_indicators

theorem indicator_sum_le_auxiliary_bound {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (baseMultiplicity m * (l + s)) + 2 * (baseMultiplicity m * (l + 2 * s * r)) ≤ auxiliaryWeightBound r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : baseMultiplicity m * (l + 2 * s * r) ≤ baseMultiplicity m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (baseMultiplicity m * (l + s)) + 2 * (baseMultiplicity m * (l + 2 * s * r))
      ≤ 2 * (baseMultiplicity m * (l + s)) + 2 * (baseMultiplicity m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (baseMultiplicity m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (baseMultiplicity m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = auxiliaryWeightBound r s l m := by unfold auxiliaryWeightBound; ring

def auxiliaryIndicatorBound (r s l m : ℕ) (τ : AuxVar2 r → ℝ) : ℝ :=
  τ AuxVar2.prodA * ((baseMultiplicity m * (l + s) : ℕ) : ℝ) + τ AuxVar2.base_specialization * ((baseMultiplicity m * (l + s) : ℕ) : ℝ) +
    τ AuxVar2.unitA * ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) + τ AuxVar2.unitB * ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ)

def admissibleEnergyFactors (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : AuxVar2 r → ℝ) : Set (CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)) :=
  {Q | Q ∈ (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {frobeniusLiftVar p _ r m AuxVar2.energy ^ (baseMultiplicity m * (l - (2 * s + 1)))} ⊔
      auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k) * weightAtMost p (auxVarDepth r m) _ 1 (auxiliaryWeightBound r s l m) ∧
    Q ∈ weightAtMost p (auxVarDepth r m) _ 1 (auxiliaryWeightBound r s l m) ∧ Q ∈ weightAtMost p (auxVarDepth r m) _ τ (auxiliaryIndicatorBound r s l m τ)}

section LocalFactorNetworks
variable {p : ℕ} [Fact p.Prime]

theorem witt_degree_bound_le_succ (r m : ℕ) (j : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (auxiliaryWittPair p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m j) := by
  have hu : ∀ y : AuxVar2 r, WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (wittVariables p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) y) := fun y =>
    (genericWitt_degreeBound (n := m + 1) Finset.univ y m).of_eq2 (by simp)
  fin_cases j
  · exact (((hu AuxVar2.unitA).pow r).mul (hu AuxVar2.prodA)).of_eq2 (by push_cast; ring)
  · exact (((hu AuxVar2.unitB).pow r).mul (hu AuxVar2.base_specialization)).of_eq2 (by push_cast; ring)

theorem eval_mem_auxiliary_span_mul (hAuxFactorization : auxiliaryEvaluationFactorization) (hFactoredQuotient : factoredQuotientMembership) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : auxiliaryWeightBound r s l m ≤ k) (τ : AuxVar2 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1))}
    (hx : x ∈ auxiliaryProductSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)) (auxiliaryWittPair p _ r m) x ∈
      Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (admissibleEnergyFactors p r s l m k τ) *
        weightAtMost p (auxVarDepth r m) _ 1 (2 * unitFactorExponent r s l m + ((r : ℝ) + 1) * δ) := by
  have hResidueClosureLe : auxiliaryProductSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (admissibleEnergyFactors p r s l m k τ) *
        weightAtMost p (auxVarDepth r m) _ 1 (2 * unitFactorExponent r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)) (auxiliaryWittPair p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨CoordinateFamily, hE, hScaledLeTwoPow, hTagCapacityBound, hIndexCardLeTwoPow, hCostLeSize, hSizeLeTwoPow⟩ := hAuxFactorization p r s l m P hr hl hp hP
    have hK := hFactoredQuotient p r s l m k P CoordinateFamily hr hl hp hk hP hE
    have hUnitWeightProp := weight_bound_of_four_indicators (p := p) 1 (fun _ => zero_le_one) hScaledLeTwoPow hTagCapacityBound hIndexCardLeTwoPow hCostLeSize hSizeLeTwoPow
    have hThresholdLeK := indicator_sum_le_auxiliary_bound s l m hr
    have hWittMemAuxGen : CoordinateFamily ∈ admissibleEnergyFactors p r s l m k τ := by
      refine ⟨hK, mem_weight_at_most_of_le15 hUnitWeightProp ?_, weight_bound_of_four_indicators τ hτ hScaledLeTwoPow hTagCapacityBound hIndexCardLeTwoPow hCostLeSize hSizeLeTwoPow⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (baseMultiplicity m * (l + s)) + 2 * (baseMultiplicity m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (auxiliaryWeightBound r s l m : ℝ) := by
        exact_mod_cast hThresholdLeK
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : AuxVar2 r, frobeniusLiftVar p _ r m y ∈ weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 1 := fun y => by
      show wittFrobeniusSubstitution p (auxVarDepth r m) _ (X y) ∈ _
      simpa using homogeneous_frobenius_lift_mem_weight_at_most (p := p) (dep := auxVarDepth r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) y)
    have hab : frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB ∈ weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (1 + 1) :=
      mul_mem_weightAtMost (hX AuxVar2.unitA) (hX AuxVar2.unitB)
    have hDegreeCalc := SevenSlotEmbedding.ev_mem_degreeSubmodule (p := p) (dep := auxVarDepth r m) (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := auxiliaryWittPair p _ r m) (witt_degree_bound_le_succ r m) hA
    rw [show (frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB) ^ unitFactorExponent r s l m * CoordinateFamily *
        ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)) (auxiliaryWittPair p _ r m) A =
        CoordinateFamily * ((frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB) ^ unitFactorExponent r s l m *
          ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)) (auxiliaryWittPair p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span hWittMemAuxGen) (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (pow_mem_weight_le hab _) hDegreeCalc) ?_)
    push_cast; linarith
  exact hResidueClosureLe hx

end LocalFactorNetworks

section replicate2
variable {p : ℕ} [Fact p.Prime]

theorem map_mem_mul_of_mem_mul {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem mem_null_succ4 {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} {j : ℕ} {x : CoordPolynomial K fun _ : ι => n}
    (h1 : x ∈ weightAtMost p (fun _ : ι => n) K 1 k) (h2 : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U j) *
      weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) := by
  rw [ArithmeticCore.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem map_weightAtMost_embedCopy_le (hCopyEmbedding : copyEmbeddingProperties) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 x).map (wittCoordinateInclusion p _ d r m i).toLinearMap ≤
      weightAtMost p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (hCopyEmbedding p d r m k i).2.2 1 x Q hQ

theorem embed_copy_mem_span_mul_sup_rel (hCopyEmbedding : copyEmbeddingProperties) (d r m k : ℕ) (i : Fin d) (S : Set (CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)))
    (a b : ℝ) {x : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)}
    (hx : x ∈ Submodule.span _ S * weightAtMost p (auxVarDepth r m) _ 1 a ⊔ auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k * weightAtMost p (auxVarDepth r m) _ 1 b) :
    wittCoordinateInclusion p _ d r m i x ∈ Submodule.span _ ((wittCoordinateInclusion p _ d r m i).toLinearMap '' S) * weightAtMost p (copiedAuxVarDepth d r m) _ 1 a ⊔
      copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k * weightAtMost p (copiedAuxVarDepth d r m) _ 1 b := by
  obtain ⟨u, hu, v, hWitness, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := map_mem_mul_of_mem_mul (wittCoordinateInclusion p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_submodule_mul_mono le_rfl (map_weightAtMost_embedCopy_le hCopyEmbedding d r m k i a) this
  · exact mem_submodule_mul_mono (hCopyEmbedding p d r m k i).1 (map_weightAtMost_embedCopy_le hCopyEmbedding d r m k i b) (map_mem_mul_of_mem_mul _ hWitness)

theorem embed_copy_mem_energy_sup_rel_mul (hCopyEmbedding : copyEmbeddingProperties) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)}
    (hQ : Q ∈ (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {frobeniusLiftVar p _ r m AuxVar2.energy ^ G} ⊔ auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k) *
      weightAtMost p (auxVarDepth r m) _ 1 x) :
    wittCoordinateInclusion p _ d r m i Q ∈ (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (X (AuxVar2.energy, i)) ^ G} ⊔
      copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k) * weightAtMost p (copiedAuxVarDepth d r m) _ 1 x := by
  refine mem_submodule_mul_mono ?_ (map_weightAtMost_embedCopy_le hCopyEmbedding d r m k i x) (map_mem_mul_of_mem_mul (wittCoordinateInclusion p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (hCopyEmbedding p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, frobeniusLiftVar, (hCopyEmbedding p d r m k i).2.1, rename_X]

theorem frobenius_lift_X_mem_weight_at_most6 (d r m : ℕ) (y : AuxVar2 r × Fin d) :
    wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X y) ∈ weightAtMost p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
  simpa using homogeneous_frobenius_lift_mem_weight_at_most (p := p) (dep := copiedAuxVarDepth d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) y)

theorem prod_mem_relation_null_submodule {d r s l m κ k : ℕ} (τ : AuxVar2 r → ℝ)
    (hk : d * (auxiliaryWeightBound r s l m + baseMultiplicity m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (copiedAuxVarDepth d r m))
    (hg : ∀ i, g i ∈ weightAtMost p (copiedAuxVarDepth d r m) _ 1 (auxiliaryWeightBound r s l m) ∧
      g i ∈ weightAtMost p (copiedAuxVarDepth d r m) _ (fun x => τ x.1) (auxiliaryIndicatorBound r s l m τ) ∧
      g i ∈ (Submodule.span _ {wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X (AuxVar2.energy, i)) ^ (baseMultiplicity m * (l - (2 * s + 1)))} ⊔
        copiedRelationSpace p _ d r m k) * weightAtMost p (copiedAuxVarDepth d r m) _ 1 (auxiliaryWeightBound r s l m)) :
    ∏ i, g i ∈ relationNullSubmodule p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k τ (indicatorWeight d r s l m κ τ) (dyadicPairEntry d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((baseMultiplicity m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (auxiliaryWeightBound r s l m : ℝ) := Nat.cast_nonneg _
  have hkReal : (d : ℝ) * ((auxiliaryWeightBound r s l m : ℝ) + ((baseMultiplicity m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have hPowDvdPow : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)
      {wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X (AuxVar2.energy, i)) ^ (baseMultiplicity m * (l - (2 * s + 1)))} ≤
      weightAtMost p (copiedAuxVarDepth d r m) _ 1 ((baseMultiplicity m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_weight_at_most_of_le15 (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most6 d r m (AuxVar2.energy, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)
      {wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X (AuxVar2.energy, i)) ^ (baseMultiplicity m * (l - (2 * s + 1)))} *
        weightAtMost p (copiedAuxVarDepth d r m) _ 1 (auxiliaryWeightBound r s l m) ⊔ copiedRelationSpace p _ d r m k * weightAtMost p (copiedAuxVarDepth d r m) _ 1 (auxiliaryWeightBound r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (prod_weight_bound_and_mem_sup3 (copiedRelationSpace p _ d r m k) _ g (β := ((baseMultiplicity m * (l - (2 * s + 1)) : ℕ) : ℝ) + auxiliaryWeightBound r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X (AuxVar2.energy, i)) ^ (baseMultiplicity m * (l - (2 * s + 1))) =
      (∏ i, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X (energyAtZeroOrC r 0, i))) ^ dyadicPairEntry d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine mem_null_succ4 (rr := copiedWittRelations p _ d r m) (τ := fun x => τ x.1) (γ := indicatorWeight d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X (energyAtZeroOrC r j, i))) ^ dyadicPairEntry d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine mem_weight_at_most_of_le15 (prod_mem_weight_at_most5 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hPowDvdPow hG]
  · refine mem_weight_at_most_of_le15 (prod_mem_weight_at_most5 _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, indicatorWeight, auxiliaryIndicatorBound]
    push_cast; ring
  · obtain ⟨u, hu, v, hWitness, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_submodule_mul_mono ?_ (weight_at_most_mono12 (by nlinarith [mul_nonneg hPowDvdPow hG])) hu)
      (mem_submodule_mul_mono (le_sup_right.trans le_sup_left) (weight_at_most_mono12 (by linarith)) hWitness)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end replicate2

theorem product_bound_le_half_required_degree {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (auxiliaryWeightBound r s l m + 2 * unitFactorExponent r s l m + (r + 1) * δ) ≤ requiredDegree d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : auxiliaryWeightBound r s l m = 36 * (r ^ 4 * (baseMultiplicity m * (l + s))) := by unfold auxiliaryWeightBound; ring
  have hg : unitFactorExponent r s l m ≤ r ^ 4 * (baseMultiplicity m * l) := by
    unfold unitFactorExponent
    calc baseMultiplicity m * ((r - 1) * l - s * r) ≤ baseMultiplicity m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (baseMultiplicity m * l) := by ring
      _ ≤ r ^ 4 * (baseMultiplicity m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (baseMultiplicity m * l) ≤ r ^ 4 * (baseMultiplicity m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (baseMultiplicity m * (l + s)) ≤ r ^ 4 * (baseMultiplicity m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hKappaSuccLe : κ + 1 ≤ degreeStepFactor d κ (d + 1) := by
    unfold degreeStepFactor
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * degreeStepFactor d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) hKappaSuccLe)
  have e2 : requiredDegree d r s l m κ / 2 = d * (50 * (r ^ 4 * (baseMultiplicity m * (l + s + 1))) + 50 * r ^ 4 * degreeStepFactor d κ (d + 1)) := by
    unfold requiredDegree
    rw [show 100 * d * r ^ 4 * (baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (baseMultiplicity m * (l + s + 1))) + 50 * r ^ 4 * degreeStepFactor d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem energy_bound_le_required_degree {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (auxiliaryWeightBound r s l m + baseMultiplicity m * (l - (2 * s + 1))) ≤ requiredDegree d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : auxiliaryWeightBound r s l m = 36 * (r ^ 4 * (baseMultiplicity m * (l + s))) := by unfold auxiliaryWeightBound; ring
  have h0 : baseMultiplicity m * (l - (2 * s + 1)) ≤ r ^ 4 * (baseMultiplicity m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (baseMultiplicity m * (l + s)) ≤ r ^ 4 * (baseMultiplicity m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : requiredDegree d r s l m κ = d * (100 * (r ^ 4 * (baseMultiplicity m * (l + s + 1))) + 100 * (r ^ 4 * degreeStepFactor d κ (d + 1))) := by
    unfold requiredDegree; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end MainProof5

open MainProof5 in
theorem first_stage_membership2 : MainMembershipStatement := by
  intro hExistsParam hR hCopyEmbedding hAuxFactorization hFactoredQuotient s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ hDeltaHyp τ hτ
  obtain ⟨witness, -, hPreliminaryBound⟩ := hExistsParam s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have hThresholdLeK : auxiliaryWeightBound r s l m ≤ k := by omega
  have hOneLeK : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have hFrobLiftEvalMem : wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (linearPair _ r) h) ∈
      Submodule.span _ (admissibleEnergyFactors p r s l m k τ) * weightAtMost p (auxVarDepth r m) _ 1 (2 * unitFactorExponent r s l m + ((r : ℝ) + 1) * δ) ⊔
        auxRelationSpace p _ r m k * weightAtMost p (auxVarDepth r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := eval_mem_auxiliary_span_mul hAuxFactorization hFactoredQuotient hr hl hrp hThresholdLeK τ hτ δ hDeltaHyp
    rw [ev_aux_pair_frobeniusLift] at hE
    rw [← sub_add_cancel (wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (linearPair _ r) h)) (wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (unitProductPair _ r) h))]
    exact add_mem (Submodule.mem_sup_right (lift_pair_sub_mem_relation_mul hR r m k hOneLeK h δ htd)) (Submodule.mem_sup_left hE)
  have hFrobLiftMem : wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (linearPair _ r) h) ∈ weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (δ * 1) := by
    rw [alg_hom_map_aeval]; exact aeval_mem_weight_at_most2 zero_le_one _ (fun j => linear_pair_lift_weight_bound j) h δ htd
  have hyi : ∀ i, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (polynomialCopy _ d r h i) =
      wittCoordinateInclusion p _ d r m i (wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (linearPair _ r) h)) := fun i => by
    rw [polynomial_copy_eq_rename]; exact ((hCopyEmbedding p d r m k i).2.1 _).symm
  have hFrobLiftZeroEq : wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ 0) =
      ∏ i, wittCoordinateInclusion p _ d r m i (wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (linearPair _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [stageProduct2]
  rw [hFrobLiftZeroEq]
  have hg0 : (0 : ℝ) ≤ unitFactorExponent r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxiliaryWeightBound r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hDeltaNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hPowDvdPow : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hMulNonneg := mul_nonneg hr0 hDeltaNonneg
  have hSpanEmbedLe : ∀ i, Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ((wittCoordinateInclusion p _ d r m i).toLinearMap '' admissibleEnergyFactors p r s l m k τ) ≤
      weightAtMost p (copiedAuxVarDepth d r m) _ 1 (auxiliaryWeightBound r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (hCopyEmbedding p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (prod_weight_bound_and_mem_sup3 (copiedRelationSpace p _ d r m k) (fun i => Submodule.span _ ((wittCoordinateInclusion p _ d r m i).toLinearMap '' admissibleEnergyFactors p r s l m k τ))
    (fun i => wittCoordinateInclusion p _ d r m i (wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval (linearPair _ r) h)))
    (β := (auxiliaryWeightBound r s l m : ℝ) + (2 * unitFactorExponent r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) hSpanEmbedLe
    (fun i => embed_copy_mem_span_mul_sup_rel hCopyEmbedding d r m k i _ _ _ hFrobLiftEvalMem) (fun i => (hCopyEmbedding p d r m k i).2.2 1 _ _ hFrobLiftMem) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (product_bound_le_half_required_degree s l m κ δ hd hr hδ)
  push_cast at hb
  have hProdSpanEmbedLe : ∏ i, Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ((wittCoordinateInclusion p _ d r m i).toLinearMap '' admissibleEnergyFactors p r s l m k τ) ≤
      relationNullSubmodule p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k τ (indicatorWeight d r s l m κ τ) (dyadicPairEntry d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine prod_mem_relation_null_submodule τ ((energy_bound_le_required_degree s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, hImageEq⟩ := hg (Finset.mem_univ i)
    rw [← hImageEq]
    exact ⟨(hCopyEmbedding p d r m k i).2.2 1 _ Q hQ.2.1, (hCopyEmbedding p d r m k i).2.2 τ _ Q hQ.2.2, embed_copy_mem_energy_sup_rel_mul hCopyEmbedding d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, hWitness, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_submodule_mul_mono (hProdSpanEmbedLe.trans le_sup_left) (weight_at_most_mono12 ?_) hu) (mem_submodule_mul_mono le_sup_right (weight_at_most_mono12 ?_) hWitness)
  · nlinarith [mul_nonneg hPowDvdPow hK0]
  · nlinarith

end ArithmeticCore.A
