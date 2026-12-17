/- Reading edition
Studies adelic congruences modulo levels coprime to p, the action of integral matrices on
period coordinates, and closeness of chart points, proving equivalence properties and
uniqueness of chart matrices.
-/

import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure
import P.PureShimura.A.AlgebraicGeneratorAndUniformReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex SubFamily inSomeLocalChart GaussianRayAgreement)
variable {D : Datum2} {C : D.ThetaFamilyData} {p M M' d d' : ℕ} {y y' y'' z z' : Vec2 D.n ℝ} {α β : SquareMatrix D.n ℚ} {γ γ' : IntGL D.n}
  {a a' a'' b k k' η : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
def IsogenyActsOnCharts : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ d α, IsBoundedIsogeny D D d α → auxWidth p α ∈ levelCongruenceSet D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.On2 x y E →
  ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E * ratMatrixToComplex α = g * E
theorem congr_refl2 : congruentModAwayFromP M a a := congruentMod_iff_entry_bounds.2 fun _ => entry_bound_sub_self (norm_nonneg _)
theorem sameValueAt_symm (h : congruentModAwayFromP M a b) : congruentModAwayFromP M b a := congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 h q).symm
theorem sameValueAt_trans (h : congruentModAwayFromP M a b) (h' : congruentModAwayFromP M b k) : congruentModAwayFromP M a k := congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 h q).trans (congruentMod_iff_entry_bounds.1 h' q)
theorem congr_of_dvd4 (l : M ∣ M') (h : congruentModAwayFromP M' a b) : congruentModAwayFromP M a b := congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 h q).mono (norm_natCast_le_of_dvd q l)
theorem congruentMod_mul_left (i : ∀ q, densityProperty q 1 k) (h : congruentModAwayFromP M a b) : congruentModAwayFromP M (k * a) (k * b) := congruentMod_iff_entry_bounds.2 fun q => by
  rw [← mul_sub]; exact ((i q).mul (congruentMod_iff_entry_bounds.1 h q) zero_le_one (norm_nonneg _)).mono (one_mul _).le
theorem congr_mul_right (i : ∀ q, densityProperty q 1 k) (h : congruentModAwayFromP M a b) : congruentModAwayFromP M (a * k) (b * k) := congruentMod_iff_entry_bounds.2 fun q => by
  rw [← sub_mul]; exact ((congruentMod_iff_entry_bounds.1 h q).mul (i q) (norm_nonneg _) zero_le_one).mono (mul_one _).le
theorem congruentMod_mul_of_denominators (d0 : 0 < d) (d1 : 0 < d') (i : ∀ q : PrimesAwayFromP p, densityProperty q ‖(d : ℚ_[q.1.1])‖⁻¹ k) (j : ∀ q : PrimesAwayFromP p, densityProperty q ‖(d' : ℚ_[q.1.1])‖⁻¹ η)
    (h : congruentModAwayFromP (M * (d * d')) a b) : congruentModAwayFromP M (k * (a * η)) (k * (b * η)) := congruentMod_iff_entry_bounds.2 fun q => by
  have := (pos_self_pairing q d0).ne'
  have := (pos_self_pairing q d1).ne'
  rw [← mul_sub, ← sub_mul]
  exact ((i q).mul ((congruentMod_iff_entry_bounds.1 h q).mul (j q) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).mono
    (le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; field_simp))
theorem arithmeticAction_mul_apply (γ γ' : IntGL D.n) (y : Vec2 D.n ℝ) : act2 (γ * γ') y = act2 γ (act2 γ' y) := by
  rw [← mulVec_castInt_eq, ← mulVec_castInt_eq, ← mulVec_castInt_eq, castGL_mul, rational_action_mul]
theorem intMatrix_cast_one : castMap2 (1 : IntGL D.n) = 1 := L.cast_integral_matrix_one
theorem arithmeticAction_one_apply (y : Vec2 D.n ℝ) : act2 (1 : IntGL D.n) y = y := by rw [← mulVec_castInt_eq, intMatrix_cast_one, rational_action_one]
theorem inv_action_action2 (γ : IntGL D.n) (y : Vec2 D.n ℝ) : act2 γ⁻¹ (act2 γ y) = y := by rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]
theorem action_inv_mul_cancel (γ : IntGL D.n) (a : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : auxWidth p (castMap2 γ⁻¹) * (auxWidth p (castMap2 γ) * a) = a := by
  rw [← mul_assoc, ← adelic_map_mul, ← castGL_mul, inv_mul_cancel, intMatrix_cast_one, adelic_map_one, one_mul]
theorem ratMatrix_mul_inv_of_isogeny (h : IsBoundedIsogeny D D d α) : ratMatrixToComplex α * ratMatrixToComplex α⁻¹ = 1 := by rw [← rat_cast_int_matrix_mulVec, admissible_mul_inv h, rat_cast_single_one]
theorem ratMatrix_inv_mul_of_isogeny (h : IsBoundedIsogeny D D d α) : ratMatrixToComplex α⁻¹ * ratMatrixToComplex α = 1 := by rw [← rat_cast_int_matrix_mulVec, admissible_inv_mul h, rat_cast_single_one]
def HeckeRelated (y : Vec2 D.n ℝ) (a : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (y' : Vec2 D.n ℝ) (a' : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : Prop :=
  ∃ d α, Nat.Coprime d p ∧ IsBoundedIsogeny D D d α ∧ y' = translateWitt α y ∧ a' = auxWidth p α * a
theorem HeckeRelated.refl2 : HeckeRelated y a y a := ⟨1, 1, Nat.coprime_one_left p, absoluteHeight_self, (rational_action_one y).symm, by rw [adelic_map_one, one_mul]⟩
theorem HeckeRelated.symm (h : HeckeRelated y a y' a') : HeckeRelated y' a' y a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  exact ⟨d, α⁻¹, c, admissible_inv h, by rw [← rational_action_mul, admissible_inv_mul h, rational_action_one], by rw [← mul_assoc, padic_inv_mul_of_admissible h, one_mul]⟩
theorem HeckeRelated.trans (h : HeckeRelated y a y' a') (h' : HeckeRelated y' a' y'' a'') : HeckeRelated y a y'' a'' := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨d', β, c', h', rfl, rfl⟩ := h'
  exact ⟨_, _, c'.mul_left c, isogeny_trans h' h, (rational_action_mul _ _ _).symm, by rw [adelic_map_mul, mul_assoc]⟩
theorem HeckeRelated.height_properties_of_number_field_eq (h : HeckeRelated y a y' a') (η) : HeckeRelated y (a * η) y' (a' * η) :=
  let ⟨d, α, c, h, u, w⟩ := h; ⟨d, α, c, h, u, by rw [w, mul_assoc]⟩
section
variable {v : normProduct.Place2 p}
theorem chartClose_refl (h : inSomeLocalChart v C y) : SubFamily v C M 0 y y :=
  let ⟨i, h⟩ := h; ⟨i, h, h, fun _ _ _ => by rw [sub_self, map_zero]; exact zero_lt_one⟩
theorem chartClose_symm (h : SubFamily v C M 0 y y') : SubFamily v C M 0 y' y :=
  let ⟨i, a, b, h⟩ := h; ⟨i, b, a, fun f u w => by rw [Valuation.map_sub_swap]; exact h f u w⟩
theorem inChart_of_chartClose (h : SubFamily v C M 0 y y') : inSomeLocalChart v C y := let ⟨i, a, _⟩ := h; ⟨i, a⟩
theorem mem_domain_of_inChart (h : inSomeLocalChart v C y) : y ∈ D.X := let ⟨_, a⟩ := h; a.1
theorem subFamily_of_dvd (h3 : 3 ∣ M) (l : M ∣ M') (m : 0 < M') (h : SubFamily v C M' 0 y y') : SubFamily v C M 0 y y' := by
  obtain ⟨i, a, b, h⟩ := h
  refine ⟨i, a, b, fun f u w => h f ?_ fun γ g => w γ ⟨roundedWeight_le_scaled l g.1, g.2⟩⟩
  rw [pow_zero, mul_one] at u ⊢
  obtain ⟨k, -, hk⟩ := (C.base M (Nat.pos_of_dvd_of_pos l m) h3).1.full
  obtain ⟨k', hK, hk'⟩ := (C.base M' m (h3.trans l)).1.full
  have t : ∀ j (P : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous (j * k') → ∃ P' : MvPolynomial (Fin (C.r M')) ℂ,
      P'.IsHomogeneous (k * j) ∧ ∀ y ∈ D.X, MvPolynomial.eval (C.θ M y) P = MvPolynomial.eval (C.θ M' y) P' := fun j P hP => by
    have := (hk _ fun y => MvPolynomial.eval (C.θ M y) P).2 ⟨P, hP, fun _ _ => rfl⟩
    refine (hk' _ _).1 ⟨this.1, fun γ g y hy => (this.2 γ (roundedWeight_le_scaled l g) y hy).trans ?_⟩
    rw [show k * (j * k') = k' * (k * j) by ring]
  refine ⟨u.1, fun y₀ h₀ n₀ => ?_⟩
  obtain ⟨j, P, Q, hP, hQ, nz, e⟩ := u.2 y₀ h₀ n₀
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hK.ne'
  obtain ⟨P', p1, p2⟩ := t j (Q ^ k'' * P) (by rw [mul_add, mul_one]; exact (hQ.pow k'').mul hP)
  obtain ⟨Q', hQ2, hQRel⟩ := t j (Q ^ (k'' + 1)) (hQ.pow _)
  exact ⟨_, P', Q', p1, hQ2, by rw [← hQRel _ h₀, map_pow]; exact pow_ne_zero _ nz, fun y hy n => by
    rw [← hQRel y hy, ← p2 y hy, map_mul, map_pow, map_pow, ← e y hy n]; ring⟩
def ResiduallyEqual {R : Type} [CommRing R] (x x' : R →+* v.V) : Prop := ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
variable {R : Type} [CommRing R] {x x' x'' : R →+* v.V} in
theorem ResiduallyEqual.symm_trans (h : ResiduallyEqual x x') (h' : ResiduallyEqual x x'') : ResiduallyEqual x' x'' := fun f => by
  rw [← sub_sub_sub_cancel_left _ _ (x f : ℂ)]; exact Valuation.map_sub_lt _ (h' f) (h f)
variable {R : Type} [CommRing R] {x : R →+* v.V} in
theorem ResiduallyEqual.refl2 : ResiduallyEqual x x := fun _ => by rw [sub_self, map_zero]; exact zero_lt_one
variable [Fact p.Prime] {s : normProduct.GradedPairingData} {c : GaussianRayAgreement v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem inChart_of_onChart (h : c.On2 x y E) : inSomeLocalChart v C y := (c.fr _ _ _ h).1
theorem subFamily_of_residue_eq (h : c.On2 x y E) (h' : c.On2 x' y' E') (n : ResiduallyEqual x x') : SubFamily v C M 0 y y' :=
  (c.additional_joint_input_proof x y E h y').2 ⟨x', ⟨⟨E', h'⟩, n⟩, fun _ u =>
    ((c.additional_joint_input_proof x' y' E' h' y').1 (chartClose_refl (inChart_of_onChart h'))).unique ⟨u.1, n.symm_trans u.2⟩ ⟨⟨E', h'⟩, ResiduallyEqual.refl2⟩⟩
theorem exists_onChart_of_close (h : c.On2 x y E) (n : SubFamily v C M 0 y y') : ∃ x' E', c.On2 x' y' E' ∧ ResiduallyEqual x x' :=
  let ⟨x', ⟨⟨E', a⟩, b⟩, _⟩ := (c.additional_joint_input_proof x y E h y').1 n; ⟨x', E', a, b⟩
theorem chart_of_action (g : γ ∈ D.level2 M) (h : c.On2 x (act2 γ y) E) : c.On2 x y (E * ratMatrixToComplex (castMap2 γ)) :=
  ((c.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, (inv_action_action2 γ y).symm, by
    rw [← complexCast_castInt, ← castGL_inv, Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny (height_of_mem_congruence g), Matrix.mul_one]⟩
theorem onChart_action_of_congruence (g : γ ∈ D.level2 M) (h : c.On2 x y E) : c.On2 x (act2 γ y) (E * ratMatrixToComplex (castMap2 γ⁻¹)) :=
  chart_of_action (inv_mem g) ((inv_action_action2 γ y).symm ▸ h)
theorem left_cancel_of_onChart (h : c.On2 x y E) {g g' : SquareMatrix s.N ℂ} (u : g * E = g' * E) : g = g' := mulVec_injective (funext fun z => by
  obtain ⟨z', rfl⟩ : z ∈ LinearMap.range E.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ h).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, u])
variable (v) in
def IsTranslationBound (E E' : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := ∃ k : SquareMatrix s.N v.V, IsUnit k ∧ normProduct.isWeightTriangular k ∧ E' = k.map v.V.subtype * E
omit [Fact p.Prime] in
theorem IsTranslationBound.symm_trans {E''} (h : IsTranslationBound v E E') (h' : IsTranslationBound v E E'') : IsTranslationBound v E' E'' := by
  obtain ⟨k, u, f, rfl⟩ := h
  obtain ⟨k', u', f', rfl⟩ := h'
  have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
  letI := u.invertible
  exact ⟨k' * k⁻¹, u'.mul (.of_mul_eq_one _ i), fun i j l => BlockTriangular.mul (b := fun i => OrderDual.toDual (s.w i))
    (fun i j l => f' i j l) (blockTriangular_inv_of_blockTriangular fun i j l => f i j l) l, by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc, i, mul_one]⟩
omit [Fact p.Prime] in
theorem IsTranslationBound.symm (h : IsTranslationBound v E E') : IsTranslationBound v E' E := h.symm_trans ⟨1, isUnit_one, fun i j l => one_apply_ne fun u => l.ne (u ▸ rfl), by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]⟩
end
variable [Fact p.Prime] (e : Environment D C p)
theorem chartClose_trans_of_coprime (c : M.Coprime p) (h : SubFamily e.w C (3 * M) 0 y y') (h' : SubFamily e.w C (3 * M) 0 y' y'') : SubFamily e.w C (3 * M) 0 y y'' := by
  obtain ⟨a, -, x, E, o⟩ := e.approxData.cover M y' c (inChart_of_chartClose h')
  obtain ⟨_, _, hThreeLePow2, n1⟩ := exists_onChart_of_close o (chartClose_symm h)
  obtain ⟨_, _, hThreeLePow, hSupMax⟩ := exists_onChart_of_close o h'
  exact subFamily_of_residue_eq hThreeLePow2 hThreeLePow (n1.symm_trans hSupMax)
theorem chartClose_action_of_congruence (c : M.Coprime p) (g : γ ∈ D.level2 3) (h : SubFamily e.w C (3 * M) 0 y y') : SubFamily e.w C (3 * M) 0 (act2 γ y) (act2 γ y') := by
  rw [← mulVec_castInt_eq, ← mulVec_castInt_eq]
  exact (e.exists_iterated_contraction.expTower M 0 c).2.2 1 (Nat.coprime_one_left p) _ y y' (height_of_mem_congruence g) (by rwa [one_pow, mul_one])
theorem pairModel_property (c : M.Coprime p) (g : γ ∈ D.level2 3) (g' : γ' ∈ D.level2 3) (h : SubFamily e.w C (3 * M) 0 (act2 γ y) (act2 γ' y)) :
    congruentModAwayFromP (3 * M) (auxWidth p (castMap2 γ)) (auxWidth p (castMap2 γ')) := by
  have := chartClose_action_of_congruence e c (inv_mem g') h
  rw [inv_action_action2, ← arithmeticAction_mul_apply] at this
  have := congruentMod_mul_left (fun _ => entry_bound_one_castInt γ') (congruent_one_of_mem_congruence (((e.exists_iterated_contraction.expTower M 0 c).1 y y (chartClose_refl (inChart_of_chartClose (chartClose_symm this)))).2 _
    (mul_mem (inv_mem g') g) this).1 (fact_prime (p := p)))
  rwa [← adelic_map_mul, ← castGL_mul, mul_inv_cancel_left, mul_one] at this
def hRNonneg3 (y : Vec2 D.n ℝ) (a : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (y' : Vec2 D.n ℝ) (a' : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : Prop := ∀ M, 0 < M → M.Coprime p →
  ∃ γ ∈ D.level2 3, SubFamily e.w C (3 * M) 0 (act2 γ y) y' ∧ congruentModAwayFromP (3 * M) (auxWidth p (castMap2 γ) * a) a'
variable {e}
theorem hRNonneg3.refl2 (h : inSomeLocalChart e.w C y) : hRNonneg3 e y a y a := fun _ _ _ =>
  ⟨1, one_mem _, by rw [arithmeticAction_one_apply]; exact chartClose_refl h, by rw [intMatrix_cast_one, adelic_map_one, one_mul]; exact congr_refl2⟩
theorem hRNonneg3.symm (h : hRNonneg3 e y a y' a') : hRNonneg3 e y' a' y a := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  exact ⟨γ⁻¹, inv_mem g, by simpa only [inv_action_action2] using chartClose_action_of_congruence e c (inv_mem g) (chartClose_symm s),
    by simpa only [action_inv_mul_cancel] using congruentMod_mul_left (fun _ => entry_bound_one_castInt γ⁻¹) (sameValueAt_symm u)⟩
theorem hRNonneg3.trans (h : hRNonneg3 e y a y' a') (h' : hRNonneg3 e y' a' y'' a'') : hRNonneg3 e y a y'' a'' := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  obtain ⟨γ', g', s', u'⟩ := h' M m c
  exact ⟨γ' * γ, mul_mem g' g, by rw [arithmeticAction_mul_apply]; exact chartClose_trans_of_coprime e c (chartClose_action_of_congruence e c g' s) s',
    by rw [castGL_mul, adelic_map_mul, mul_assoc]; exact sameValueAt_trans (congruentMod_mul_left (fun _ => entry_bound_one_castInt γ') u) u'⟩
theorem HeckeRelated.preserves_of_rel (h : HeckeRelated y a y' a') (i : inSomeLocalChart e.w C y) : inSomeLocalChart e.w C y' := let ⟨d, α, _, h, u, _⟩ := h; u ▸ e.rowSchedule d α y h i
theorem HeckeRelated.mem_of_rel (h : HeckeRelated y a y' a') (i : a ∈ LinearGroup D p) : a' ∈ LinearGroup D p := let ⟨_, _, _, h, _, u⟩ := h; u ▸ gen_mul_mem (mem_gen_of_admissible h) i
variable (h3 : 3 < p)
include h3
theorem eq_of_congruent_all_coprime (h : ∀ M, 0 < M → M.Coprime p → congruentModAwayFromP (3 * M) a b) : a = b :=
  eq_of_congruent_all_levels fact_prime h3 fun M l => congr_of_dvd4 (Dvd.intro_left 3 rfl) (h M l.1 l.2.2)
theorem mem_level_of_mul_mem (u : a ∈ levelCongruenceSet D p 3) (u' : b * a ∈ levelCongruenceSet D p 3) : b ∈ levelCongruenceSet D p 3 := by
  simpa only [mul_assoc, gen_mul_inv h3 u.1, mul_one] using levelSet_mul_mem u' (levelSet_inv_mem h3 u)
theorem right_cancel_of_mem_units (u : k ∈ LinearGroup D p) (h : a * k = b * k) : a = b := by
  simpa only [mul_assoc, gen_mul_inv h3 u, mul_one] using congrArg (· * k⁻¹) h
theorem HeckeRelated.level2 (h : HeckeRelated y a y' a') (u : a ∈ levelCongruenceSet D p 3) (u' : a' ∈ levelCongruenceSet D p 3) : ∃ γ ∈ D.level2 3, y' = act2 γ y ∧ a' = auxWidth p (castMap2 γ) * a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨γ, g, rfl⟩ := exists_congruence_of_height h c three_pos (finiteness_branch_of_auxiliary_results h3) (mem_level_of_mul_mem h3 u u')
  exact ⟨γ, g, mulVec_castInt_eq γ y, rfl⟩
theorem hRNonneg3.haAux7 (h : hRNonneg3 e y a y' a') (u : a ∈ levelCongruenceSet D p 3) : a' ∈ levelCongruenceSet D p 3 := by
  have : a' * a⁻¹ ∈ approxClosure D p := fun M m c => let ⟨γ, g, _, w⟩ := h M m c; ⟨γ, g, by
    simpa only [mul_assoc, gen_mul_inv h3 u.1, mul_one] using congr_mul_right (congruent_one_zero_iff.1 u.2.2) (congr_of_dvd4 (Dvd.intro_left 3 rfl) w)⟩
  simpa only [mul_assoc, gen_inv_mul h3 u.1, mul_one] using levelSet_mul_mem (levelSet_three_of_mem_closure h3 this) u
theorem mem_level3_of_congruent_both_ways (g : b ∈ LinearGroup D p) (u : k ∈ levelCongruenceSet D p 3) (u' : k' ∈ levelCongruenceSet D p 3) (h : congruentModAwayFromP 3 (b * k) k') (h' : congruentModAwayFromP 1 (b⁻¹ * k') k) :
    b ∈ levelCongruenceSet D p 3 := by
  have := congr_mul_right (congruent_one_zero_iff.1 u.2.2) h
  have t := congr_mul_right (congruent_one_zero_iff.1 u'.2.2) h'
  rw [mul_assoc, gen_mul_inv h3 u.1, mul_one] at this
  rw [mul_assoc, gen_mul_inv h3 u'.1, mul_one] at t
  exact ⟨g, sameValueAt_trans this (levelSet_mul_mem u' (levelSet_inv_mem h3 u)).2.1, sameValueAt_trans t (congruent_one_zero_iff.2 fun _ => entry_bound_one_of_mem_levelSet (levelSet_mul_mem u (levelSet_inv_mem h3 u')))⟩
theorem hRNonneg3.height_properties_of_number_field_eq (h : hRNonneg3 e y a y' a') (u : a ∈ levelCongruenceSet D p 3) (h1 : HeckeRelated y (a * η) z k) (h2 : HeckeRelated y' (a' * η) z' k') (v : k ∈ levelCongruenceSet D p 3)
    (v' : k' ∈ levelCongruenceSet D p 3) : hRNonneg3 e z k z' k' := fun M m c => by
  obtain ⟨d, α, c1, h1, rfl, rfl⟩ := h1
  obtain ⟨d', β, c2, h2, rfl, rfl⟩ := h2
  have := h1.1
  have := h2.1
  obtain ⟨γ, g, s, w⟩ := h (M * (d * d') ^ 2) (by positivity) (c.mul_left ((c1.mul_left c2).pow_left 2))
  have i : ∀ q : PrimesAwayFromP p, densityProperty q ‖(d : ℚ_[q.1.1])‖⁻¹ η := fun q => by
    have := (congruent_one_zero_iff.1 u.2.2 q).mul ((entry_bound_of_admissible (admissible_inv h1)).mul (entry_bound_one_of_mem_levelSet v) (by positivity) zero_le_one) zero_le_one (by positivity)
    rwa [one_mul, mul_one, ← mul_assoc (auxWidth p _), padic_inv_mul_of_admissible h1, one_mul, ← mul_assoc, gen_inv_mul h3 u.1, one_mul] at this
  have hk := isogeny_trans (isogeny_trans h2 (height_of_mem_congruence g)) (admissible_inv h1)
  have A : congruentModAwayFromP (3 * M) (auxWidth p (β * castMap2 γ * α⁻¹) * (auxWidth p α * (a * η))) (auxWidth p β * (a' * η)) := by
    rw [adelic_map_mul, mul_assoc, ← mul_assoc (auxWidth p α⁻¹), padic_inv_mul_of_admissible h1, one_mul, adelic_map_mul, mul_assoc, ← mul_assoc _ a]
    exact congruentMod_mul_of_denominators h2.1 h1.1 (fun _ => entry_bound_of_admissible h2) i (congr_of_dvd4 ⟨d * d', by ring⟩ w)
  have B : congruentModAwayFromP 1 ((auxWidth p (β * castMap2 γ * α⁻¹))⁻¹ * (auxWidth p β * (a' * η))) (auxWidth p α * (a * η)) := by
    rw [padic_inv_eq_of_admissible hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (admissible_mul_inv h1), castGL_inv, adelic_map_mul, adelic_map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (auxWidth p β⁻¹), padic_inv_mul_of_admissible h2, one_mul, ← mul_assoc _ a']
    exact congruentMod_mul_of_denominators h1.1 h1.1 (fun _ => entry_bound_of_admissible h1) i (congr_of_dvd4 ⟨3 * M * d' ^ 2, by ring⟩ (action_inv_mul_cancel γ a ▸ congruentMod_mul_left (fun _ => entry_bound_one_castInt γ⁻¹) (sameValueAt_symm w) :
      congruentModAwayFromP (3 * (M * (d * d') ^ 2)) _ _))
  obtain ⟨γ', g', t⟩ := exists_congruence_of_height hk ((c2.mul_left (Nat.coprime_one_left p)).mul_left c1) three_pos (finiteness_branch_of_auxiliary_results h3)
    (mem_level3_of_congruent_both_ways h3 (mem_gen_of_admissible hk) v v' (congr_of_dvd4 (Dvd.intro M rfl) A) B)
  refine ⟨γ', g', ?_, t ▸ A⟩
  rw [← mulVec_castInt_eq, ← t, ← rational_action_mul, mul_assoc, admissible_inv_mul h1, mul_one, rational_action_mul, mulVec_castInt_eq]
  exact (e.exists_iterated_contraction.expTower M 0 c).2.2 d' c2 _ _ _ h2 (subFamily_of_dvd ⟨M * d' ^ 2, by ring⟩ ⟨d ^ 2, by ring⟩ (by positivity) s)
theorem exists_coherent_of_chartClose (s : SubFamily e.w C 3 0 y y') (u : a ∈ levelCongruenceSet D p 3) : ∃ a', hRNonneg3 e y a y' a' := by
  choose! γ g t using fun M (c : Nat.Coprime M p) => ((e.exists_iterated_contraction.expTower M 0 c).1 y y' s).1
  have k : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → congruentModAwayFromP (3 * M) (auxWidth p (castMap2 (γ M)) * a) (auxWidth p (castMap2 (γ M')) * a) := fun M M' m c l =>
    have c' := c.coprime_dvd_left l
    congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet u) (pairModel_property e c' (g M c') (g M' c) (chartClose_trans_of_coprime e c' (t M c')
      (chartClose_symm (subFamily_of_dvd (Dvd.intro M rfl) (mul_dvd_mul_left 3 l) (by positivity) (t M' c)))))
  obtain ⟨a', h⟩ := ultralimitFiltration fact_prime (fun M => auxWidth p (castMap2 (γ M)) * a) fun M M' m c l => congr_of_dvd4 (Dvd.intro_left 3 rfl) (k M M' m c l)
  exact ⟨a', fun M m c => have c' := (finiteness_branch_of_auxiliary_results h3).mul_left c
    ⟨γ M, g M c, t M c, sameValueAt_trans (k M _ (by positivity) c' (Dvd.intro_left 3 rfl)) (h (3 * M) (by positivity) c')⟩⟩
theorem onChart_matrix_unique (l : 3 ∣ M) {c : GaussianRayAgreement e.w C e.s M} {x E E'} (h : c.On2 x y E) (h' : c.On2 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((c.fr _ _ _ h).2.2 _ _).1 h'
  rw [← complexCast_castInt, ratVecEmbed_injective (eq_of_congruent_all_coprime h3 fun N _ c => pairModel_property e c (roundedWeight_le_scaled l g) (one_mem _) (by
    rw [← u, arithmeticAction_one_apply]; exact chartClose_refl (inChart_of_onChart h'))), intMatrix_cast_one, rat_cast_single_one, Matrix.mul_one]
theorem translationBound_of_over (l : 3 ∣ M) (l' : 3 ∣ M') {c : GaussianRayAgreement e.w C e.s M} {c' : GaussianRayAgreement e.w C e.s M'} {φ g x E E'} (o : normProduct.Over c c' φ g α)
    (h : c.On2 x y E) (h' : c'.On2 (x.comp φ) (translateWitt α y) E') : IsTranslationBound e.w E (E' * ratMatrixToComplex α) := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [onChart_matrix_unique h3 l u h, onChart_matrix_unique h3 l' u' h', Nat.cast_one, one_smul] at w
  exact ⟨g.1.map x, g.isUnit.map x.mapMatrix, fun i j t => (congrArg x (o.2.1 i j t)).trans (map_zero x), w⟩
theorem translationBound_of_isogeny {c c' : GaussianRayAgreement e.w C e.s 3} (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {x x' E E'} (cd : d.Coprime p) (hk : IsBoundedIsogeny D D d α)
    (h : c.On2 x y E) (h' : c'.On2 x' (translateWitt α y) E') : IsTranslationBound e.w E (E' * ratMatrixToComplex α) := by
  have X := mem_domain_of_inChart (inChart_of_onChart h)
  have o := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  have t := rational_action_one y
  obtain ⟨a, hA, ξ, φ, g, ⟨F, u⟩, rfl, w⟩ := e.approxData.exists_lift_over 1 d α y c' m' x' E' o cd hk X h'
  obtain ⟨b, hB, xiB, φ', g', ⟨F', u'⟩, rfl, w'⟩ := e.approxData.exists_lift_over 1 d 1 y c m x E o cd (admissible_one2 hk.1) X (t.symm ▸ h)
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.approxData.meet _ a hA b hB ξ xiB y F F' u u'
  have A := translationBound_of_over h3 l l v u'' (t.symm ▸ u)
  have B := translationBound_of_over h3 l l v' u'' (t.symm ▸ u')
  have B' := translationBound_of_over h3 l dvd_rfl w' u' (t.symm ▸ h)
  rw [rat_cast_single_one, Matrix.mul_one] at A B B'
  exact ((B.symm_trans A).symm_trans B').symm_trans (translationBound_of_over h3 l dvd_rfl w u h')

end PureShimura2.LatticeModel.A
