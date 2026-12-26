/- Reading edition
Defines a weight-k slash action by rational matrices, proves its cocycle identity and
congruence invariance, finiteness of coset representatives, and valuation bounds for
homogeneous polynomial evaluations of theta values.
-/

import P.PureShimura.P.PAdicHeckeOrbitStatements
import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure
import P.PureShimura.A.AutomorphismsAndHolomorphicCharts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K Filter
open MvPolynomial hiding funext
open Transfer4 (RulePiece Eqv queryKey CoordDual digitIndex)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open EntrywiseAnalyticAt.P (relMatrix)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d d' M k κ j : ℕ} {α β : SquareMatrix D.n ℚ} {f g : Vec2 D.n ℝ → ℂ} {x : Vec2 D.n ℝ}

theorem controlled_approx_of_same_point (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d β) {A B : SquareMatrix D.n ℤ} (a : queryKey A = (d : ℚ) • α) (b : queryKey B = (d : ℚ) • β)
    (c : sameValueAt (M * d ^ 2) A B) : ∃ γ ∈ D.level2 M, α = castMap2 γ * β := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have k : ∀ {α β : SquareMatrix D.n ℚ} {A B : SquareMatrix D.n ℤ}, IsBoundedIsogeny D D d β → queryKey A = (d : ℚ) • α → queryKey B = (d : ℚ) • β → sameValueAt (M * d ^ 2) A B →
      ∃ Z : SquareMatrix D.n ℤ, queryKey (1 + (M : ℤ) • Z) = α * β⁻¹ := fun {α β A B} h a b c => by
    obtain ⟨B', b'⟩ := (absoluteHeight_iff.1 h).2.2.2.2.2
    choose Z hDataZ using c
    have e : α = β + ((M : ℚ) * d) • queryKey (of Z) := smul_right_injective _ d0 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hDataZ i j)
      simp only [smul_add, ← a, ← b]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, queryKey, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this)
    refine ⟨of Z * B', (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, e, add_mul, admissible_mul_inv h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (queryKey (of Z) * queryKey B') = _
    simp only [b', smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast]
  obtain ⟨Z, e⟩ := k h' a b c
  obtain ⟨Z', e'⟩ := k h b a fun i j => dvd_sub_comm.1 (c i j)
  obtain ⟨γ, g1, g2⟩ := lift_exists (isogeny_trans h (admissible_inv h')) e (e'.trans (by rw [Matrix.mul_inv_rev, inv_eq_left_inv (admissible_mul_inv h')]))
  exact ⟨γ, mem_principalCongruence_iff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, by
    rw [show castMap2 γ = _ from (congrArg queryKey g2).trans e, mul_assoc, admissible_inv_mul h', mul_one]⟩
theorem exists_finite_congruence_representatives2 (S : Set (SquareMatrix D.n ℚ)) (N : ℕ) (hPos13 : 0 < N) (A : SquareMatrix D.n ℚ → SquareMatrix D.n ℤ)
    (h : ∀ α ∈ S, ∀ β ∈ S, sameValueAt N (A α) (A β) → ∃ γ ∈ D.level2 M, α = castMap2 γ * β) : ∃ T : Finset (SquareMatrix D.n ℚ),
      T.card ≤ N ^ D.n ^ 2 ∧ ↑T ⊆ S ∧ ∀ α ∈ S, ∃! β, β ∈ T ∧ ∃ γ ∈ D.level2 M, α = castMap2 γ * β := by
  classical
  have : NeZero N := ⟨hPos13.ne'⟩
  let r : Setoid S := ⟨fun α β => ∃ γ ∈ D.level2 M, α.1 = castMap2 γ * β.1, fun α => ⟨1, one_mem _, by
    rw [show castMap2 1 = 1 from L.cast_integral_matrix_one, one_mul]⟩, fun ⟨γ, g, e⟩ => ⟨γ⁻¹, inv_mem g, by
      rw [e, ← mul_assoc, show castMap2 γ⁻¹ * castMap2 γ = 1 from (L.cast_integral_matrix_inv_products γ).2, one_mul]⟩,
    fun ⟨γ, g, e⟩ ⟨δ, g', e'⟩ => ⟨γ * δ, mul_mem g g', by rw [e, e', castGL_mul, mul_assoc]⟩⟩
  have i : Function.Injective fun q : Quotient r => fun i : Fin D.n × Fin D.n => (A q.out.1 i.1 i.2 : ZMod N) :=
    fun q q' e => Quotient.out_equiv_out.1 (h _ q.out.2 _ q'.out.2 fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun e (i, j)).symm)
  have := Fintype.ofInjective _ i
  refine ⟨Finset.univ.image fun q : Quotient r => q.out.1, Finset.card_image_le.trans ((Fintype.card_le_of_injective _ i).trans_eq
    (by simp [pow_two])), fun _ m => ?_, fun α m => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨α, m⟩⟧),
      r.symm (Quotient.mk_out (s := r) ⟨α, m⟩)⟩, fun _ ⟨a, b⟩ => ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
    exact q.out.2
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    rw [(Quotient.sound (s := r) (a := ⟨α, m⟩) b).trans q.out_eq]
theorem finite_coset_representatives : HeckeCosetFiniteness := fun D d M m => by
  have ch : ∀ d, ∃ A : SquareMatrix D.n ℚ → SquareMatrix D.n ℤ, ∀ α, IsBoundedIsogeny D D d α → queryKey (A α) = (d : ℚ) • α := fun d => by
    choose! A h using fun α (h : IsBoundedIsogeny D D d α) => (absoluteHeight_iff.1 h).2.2.2.2.1
    exact ⟨A, h⟩
  refine ⟨?_, fun p j κ c => ?_⟩
  · obtain ⟨A, h⟩ := ch d
    obtain rfl | d0 := d.eq_zero_or_pos
    · exact ⟨∅, fun α a => a.1.false.elim⟩
    exact (exists_finite_congruence_representatives2 {α | IsBoundedIsogeny D D d α} (M * d ^ 2) (by positivity) A fun α a β b => controlled_approx_of_same_point a b (h α a) (h β b)).imp
      fun T t α a => (t.2.2 α a).exists
  obtain ⟨A, h⟩ := ch (p ^ j)
  obtain d0 | d0 := (p ^ j).eq_zero_or_pos
  · exact ⟨∅, Nat.zero_le _, by simp, fun α a => (a.1.1.ne' d0).elim⟩
  rw [mul_comm 2, pow_mul, pow_mul]
  refine exists_finite_congruence_representatives2 _ _ (by positivity) A fun α ⟨a, e⟩ β ⟨b, e'⟩ k => controlled_approx_of_same_point a b (h α a) (h β b) fun r s => ?_
  obtain ⟨i, X, e⟩ := eqv_of_congr m (congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 e q).trans (congruentMod_iff_entry_bounds.1 e' q).symm)
  rw [Nat.cast_mul]
  refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 ((c.pow_right j).pow_right 2)) (IsCoprime.dvd_of_dvd_mul_left
    (Nat.isCoprime_iff_coprime.2 (c.pow_right i)) ⟨p ^ j * X r s, Int.cast_injective (α := ℚ) ?_⟩) (k r s)
  have e1 := congrFun (congrFun e r) s
  have hAlphaEntry := congrFun (congrFun (h α a) r) s
  have hBetaEntry := congrFun (congrFun (h β b) r) s
  simp only [Matrix.sub_apply, Matrix.smul_apply, queryKey, map_apply, smul_eq_mul] at e1 hAlphaEntry hBetaEntry ⊢
  push_cast at hAlphaEntry hBetaEntry ⊢
  linear_combination (p : ℚ) ^ i * (hAlphaEntry - hBetaEntry) + p ^ j * e1

theorem hom_of_projective_height (h : IsBoundedIsogeny D D d α) : D.EquivariantBasisChanges D α :=
  ⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (admissible_mul_inv h))).trans (Fintype.card_fin _), rfl, h.2.1⟩
theorem factor_ne_zero_and_cocycle (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (h : IsBoundedIsogeny D D d α) (m : x ∈ D.X) : D.idx5 (ratMatrixToComplex α) x ≠ 0 ∧
    ∀ β, D.idx5 (ratMatrixToComplex (β * α)) x = D.idx5 (ratMatrixToComplex β) (translateWitt α x) * D.idx5 (ratMatrixToComplex α) x := by
  have a : N.isAutomorphismMatrix D (realMatrix α) := ⟨isUnit_det_of_right_inverse (B := realMatrix α⁻¹) (by rw [← L.ratMatrixToReal_mul, admissible_mul_inv h, L.realMatrix_one]),
    L.realMatrix_mul_ad_eq_ad_mul h.2.1⟩
  have := (cn D).1 _ (LinearGroup.Ab.automorphism_map_of_real a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)
  rw [show (realMatrix α).map Complex.ofReal = ratMatrixToComplex α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
  exact ⟨this.1, fun β => rat_cast_int_matrix_mulVec β α ▸ this.2.1 _⟩
def exists_lattice_matrix_factorization (k : ℕ) (α : SquareMatrix D.n ℚ) (f : Vec2 D.n ℝ → ℂ) (x : Vec2 D.n ℝ) : ℂ := f (translateWitt α x) / D.idx5 (ratMatrixToComplex α) x ^ k
theorem slash_cocycle (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (h : IsBoundedIsogeny D D d α) (m : x ∈ D.X) : exists_lattice_matrix_factorization k β f (translateWitt α x) = D.idx5 (ratMatrixToComplex α) x ^ k * exists_lattice_matrix_factorization k (β * α) f x := by
  rw [exists_lattice_matrix_factorization, exists_lattice_matrix_factorization, (factor_ne_zero_and_cocycle cn h m).2, rational_action_mul, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (factor_ne_zero_and_cocycle cn h m).1)]
theorem slash_invariant_congruence (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (a : D.IsAutomorphicForm M k f) {γ : IntGL D.n} (g : γ ∈ D.level2 M) (h : IsBoundedIsogeny D D d α) (m : x ∈ D.X) :
    exists_lattice_matrix_factorization k (castMap2 γ * α) f x = exists_lattice_matrix_factorization k α f x := by
  rw [exists_lattice_matrix_factorization, exists_lattice_matrix_factorization, (factor_ne_zero_and_cocycle cn h m).2, rational_action_mul, mulVec_castInt_eq, a.2 γ g (translateWitt α x) (h.2.1.2 x m), mul_pow, ← complexCast_castInt,
    mul_div_mul_left _ _ (pow_ne_zero _ (factor_ne_zero_and_cocycle cn (height_of_mem_congruence g) (x := translateWitt α x) (h.2.1.2 x m)).1)]
theorem homogeneousCoefficients_mul2 (a : D.IsAutomorphicForm M k f) (b : D.IsAutomorphicForm M κ g) : D.IsAutomorphicForm M (k + κ) fun x => f x * g x :=
  ⟨(relMatrix D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem homogeneousCoefficients_pow2 (a : D.IsAutomorphicForm M k f) (n : ℕ) : D.IsAutomorphicForm M (k * n) fun x => f x ^ n :=
  ⟨(relMatrix D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem homogeneous_of_dvd_level {M' : ℕ} (a : D.IsAutomorphicForm M k f) (h : M ∣ M') : D.IsAutomorphicForm M' k f := ⟨a.1, fun γ c => a.2 γ (roundedWeight_le_scaled h c)⟩
theorem homogeneousCoefficients_component {ι : Type} {θ : Vec2 D.n ℝ → ι → ℂ} (w : HasLocalProductExpansion.LaurentPoly D M θ k) (i : ι) : D.IsAutomorphicForm M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
variable (v : RulePiece p)
theorem theta_val_le_max (x : Vec2 D.n ℝ) (i) : v.ν (C.θ 3 x i) ≤ digitIndex C v x :=
  le_ciSup (f := fun i => v.ν (C.θ 3 x i)) (Finite.bddAbove_range _) i
theorem pos_valuation (m : x ∈ D.X) : 0 < digitIndex C v x ∧ ∃ i, digitIndex C v x = v.ν (C.θ 3 x i) := by
  obtain ⟨i, e⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  have : Nonempty _ := ⟨i⟩
  exact ⟨(v.ν.pos e).trans_le (theta_val_le_max v x i), (exists_eq_ciSup_of_finite).imp fun _ => Eq.symm⟩
theorem coordDual_iff_homogeneous_and_bound (w : ∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) (h3 : 3 ∣ M) :
    CoordDual C v M κ f ↔ D.IsAutomorphicForm M (k * κ) f ∧ ∀ y ∈ D.X, v.ν (f y) ≤ digitIndex C v y ^ κ := by
  have e := fun γ (g : γ ∈ D.level2 M) y m => (funext fun i => (w i).2 γ (roundedWeight_le_scaled h3 g) y m :
    C.θ 3 (act2 γ y) = D.idx5 (γ.1.map Int.cast) y ^ k • C.θ 3 y)
  exact ⟨fun h => ⟨⟨h.1, fun γ g y m => by rw [pow_mul]; exact h.2.2 γ g y m _ (e γ g y m)⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2,
    fun γ g y m s q => by rw [h.1.2 γ g y m, pow_mul, smul_left_injective ℂ
      ((C.base 3 three_pos dvd_rfl).1.model.ne y m) (q.symm.trans (e γ g y m))]⟩⟩
theorem val_eval_homogeneous_le {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) {z : ι → ℂ} {r : ℝ}
    (b : ∀ i, v.ν (z i) ≤ r) : v.ν (eval z P) ≤ (∑ μ ∈ P.support, v.ν (P.coeff μ)) * r ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun μ m => ?_)
  rw [map_mul, map_prod, ← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (mem_support_iff.1 m)),
    Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => v.ν.nonneg _) fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left₀ (v.ν.nonneg _) (b i) _)) (v.ν.nonneg _)
theorem finite_slash_orbit (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (m : 0 < M) (a : D.IsAutomorphicForm M k f) : ∃ S : Finset (D.X → ℂ),
    (∀ F, F ∈ S ↔ ∃ γ ∈ D.level2 3, F = D.X.restrict (exists_lattice_matrix_factorization k (castMap2 γ) f)) ∧ D.X.restrict f ∈ S ∧
    ∀ F ∈ S, ∃ F' ∈ D.polynomialGrowthFunctions, F = D.X.restrict F' ∧ ∀ γ ∈ D.level2 3, D.X.restrict (EntrywiseAnalyticAt.certificateBoxes D γ k F') ∈ S := by
  obtain ⟨T, t⟩ := (finite_coset_representatives D 1 M m).1
  have hFiniteRestricts : {F | ∃ γ ∈ D.level2 3, F = D.X.restrict (exists_lattice_matrix_factorization k (castMap2 γ) f)}.Finite :=
    (T.finite_toSet.image fun β => D.X.restrict (exists_lattice_matrix_factorization k β f)).subset (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨β, b, δ, c, e⟩ := t _ (height_of_mem_congruence g)
      refine ⟨β, b, funext fun x => Eq.trans ?_ (slash_invariant_congruence cn a (inv_mem c) (height_of_mem_congruence g) x.2)⟩
      rw [e, ← mul_assoc, show castMap2 δ⁻¹ * castMap2 δ = 1 from (L.cast_integral_matrix_inv_products δ).2, one_mul]
      rfl)
  refine ⟨hFiniteRestricts.toFinset, fun F => hFiniteRestricts.mem_toFinset, hFiniteRestricts.mem_toFinset.2 ⟨1, one_mem _, funext fun x => ?_⟩, fun F h => ?_⟩
  · show f x = exists_lattice_matrix_factorization k (castMap2 1) f x
    rw [exists_lattice_matrix_factorization, show castMap2 (1 : IntGL D.n) = 1 from L.cast_integral_matrix_one, rational_action_one, rat_cast_single_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn x.2, one_pow, div_one]
  obtain ⟨γ, g, rfl⟩ := hFiniteRestricts.mem_toFinset.1 h
  refine ⟨_, (((sl D _ (hom_of_projective_height (height_of_mem_congruence g))).1 M m).choose_spec.2 k f a).1, rfl, fun δ c => hFiniteRestricts.mem_toFinset.2
    ⟨γ * δ, mul_mem g c, funext fun x => ?_⟩⟩
  show exists_lattice_matrix_factorization k (castMap2 γ) f (act2 δ x) / D.idx5 (δ.1.map Int.cast) x ^ k = _
  rw [← mulVec_castInt_eq, slash_cocycle cn (height_of_mem_congruence c) x.2, ← complexCast_castInt, mul_div_cancel_left₀ _ (pow_ne_zero _ (factor_ne_zero_and_cocycle cn (height_of_mem_congruence c) x.2).1), castGL_mul]
  rfl
theorem boundedStepPoints (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (m : 0 < M) (a : D.IsAutomorphicForm M (k * κ) f) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ D.X, v.ν (f y) ≤ p ^ j * digitIndex C v y ^ κ := by
  obtain ⟨S, -, s1, s2⟩ := finite_slash_orbit cn sl m a
  obtain ⟨P, p1, -, p2, hPProp⟩ := hyPolar D 3 k κ _ _ S w s2
  refine ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 v.hp.1.one_lt : (1 : ℝ) < p)).eventually_ge_atTop
    (1 + ∑ e ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ))).mono fun j b y h =>
      le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_pos (pos_valuation v h).1 κ).le)
  have z := (hPProp ⟨y, h⟩ (f y)).trans (Finset.prod_eq_zero s1 (sub_self _))
  have r := pow_pos (pos_valuation (C := C) v h).1 κ
  have t : ∀ e, 0 ≤ ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ) := fun e => Finset.sum_nonneg fun _ _ => v.ν.nonneg _
  by_contra! c
  have c1 := (le_mul_of_one_le_left r.le (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => t e))).trans_lt c
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_neg_eq] at z
  have u := pow_pos (r.trans c1) P.natDegree
  refine (mul_lt_mul_of_pos_right c u).not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) r.le) u.le))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (((map_pow v.ν _ _).symm.trans ((congrArg v.ν z.symm).trans (v.ν.map_neg _))).trans_le
    (v.ν.sum_le _ _)) (v.ν.nonneg _)).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun e q => ?_))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 q)
  have := val_eval_homogeneous_le v (p2 e) (theta_val_le_max v y)
  rw [hn, show e + n + 1 - e = n + 1 by omega, pow_mul, pow_succ] at this
  rw [map_mul, map_pow, hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le c1.le n) r.le) (t e))) (by positivity)) (v.ν.nonneg _)).trans_eq ?_
  ring

end PureShimura2.TangentSymplecticCorrespondence.Q
