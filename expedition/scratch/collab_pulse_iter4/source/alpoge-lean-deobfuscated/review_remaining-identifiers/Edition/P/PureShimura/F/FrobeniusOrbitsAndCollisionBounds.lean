/- Reading edition
Studies Frobenius frames of Witt families and proves a pigeonhole collision bound,
polynomial in level, denominator and prime, forcing two related families to differ by a
commuting congruence element.
-/

import P.PureShimura.I.IsogenyRelationsAndLevelSubgroups

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Datum2 K
open Transfer4 (logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Siegel2 (NonzeroScalarProportional)
variable {D : Datum2} {p N : ℕ} {a b t t' κ γ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} [Fact p.Prime] {C : D.ThetaFamilyData}

structure HeckeAxioms (e : Environment D C p) : Prop where
  h3 : 3 < p
  refl : ∀ {P : CoordinateFamily e}, P.withinBounds → IntegralChangeOfBasis P P
  pt : ∀ {P : CoordinateFamily e}, P.withinBounds → ∃ E c x, FieldInequalityAt (⟨P.y, P.a, E⟩ : CoordinateFamily e) c x 1
  free : ∀ {P : CoordinateFamily e}, P.withinBounds → ∀ k ∈ levelCongruenceSet D p 3, IntegralChangeOfBasis P (P.rightMulA k) → k = 1
  symm : ∀ {P Q : CoordinateFamily e}, IntegralChangeOfBasis P Q → IntegralChangeOfBasis Q P
  trans : ∀ {P Q T : CoordinateFamily e}, IntegralChangeOfBasis P Q → IntegralChangeOfBasis Q T → IntegralChangeOfBasis P T
  hk : ∀ {P Q : CoordinateFamily e} {η}, η ∈ LinearGroup D p → IntegralChangeOfBasis P Q → IntegralChangeOfBasis (P.rightMulA η) (Q.rightMulA η)
  controlled_approx_of_same_point : ∀ {P : CoordinateFamily e} {c x h}, FieldInequalityAt P c x h → ∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h', ∃ Q, IntegralChangeOfBasis P Q ∧ FieldInequalityAt Q c x' h'
  powAct : ∀ {P : CoordinateFamily e} {c x h}, FieldInequalityAt P c x h → ∃ P', HasBoundedDuplicationModel e.v.σ P P'
  changeBasisDup : ∀ {P P' Q Q' : CoordinateFamily e}, HasBoundedDuplicationModel e.v.σ P P' → HasBoundedDuplicationModel e.v.σ Q Q' → IntegralChangeOfBasis P Q → IntegralChangeOfBasis P' Q'
variable {e : Environment D C p} {P Q P' Q' : CoordinateFamily e}
def partitionValue (P : CoordinateFamily e) (γ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : Prop := ∀ P', Frame2 P P' → IntegralChangeOfBasis P' (P.rightMulA γ)
theorem rel_refl2 : IsogenyRelated P P := isogenyRelated_of_eq rfl rfl
namespace HeckeAxioms
variable (k : HeckeAxioms e)
include k

theorem rel_of_frame_images (r : IntegralChangeOfBasis P Q) (h : Frame2 P P') (h' : Frame2 Q Q') : IntegralChangeOfBasis P' Q' := by
  have l : ∀ P P' : CoordinateFamily e, P.withinBounds → Frame2 P P' → ∃ P₀ P₁, IsogenyRelated P₀ P ∧ HasBoundedDuplicationModel e.v.σ P₀ P₁ ∧ IsogenyRelated P' P₁ := fun P P' o h => by
    obtain ⟨E, c, x, a⟩ := k.pt o
    obtain ⟨P₁, c⟩ := k.powAct a
    obtain ⟨_, _, _, _, -, -, -, y, u, u', E', m, l, q⟩ := id c
    exact ⟨⟨P.y, P.a, E⟩, _, isogenyRelated_of_eq rfl rfl, c, (related_of_two_frames k.h3 h (Q' := ⟨y, u' * P.a, E'⟩) ⟨u, u', m, l, rfl⟩).trans (eq' q)⟩
  obtain ⟨_, _, a1, a2, a3⟩ := l _ _ (withinBounds_of_rel r) h
  obtain ⟨_, _, hScaledNLe, hTagCapacity, hIndexCardLe⟩ := l _ _ (withinBounds_of_rel (k.symm r)) h'
  exact of_eqv a3 hIndexCardLe (k.changeBasisDup a2 hTagCapacity (of_eqv a1 hScaledNLe r))

theorem exists_level3_rel_of_chartClose (u : P.a ∈ levelCongruenceSet D p 3) (v : Q.a ∈ levelCongruenceSet D p 3) (s : normProduct.SubFamily e.w C 3 0 P.y Q.y) : ∃ κ ∈ levelCongruenceSet D p 3, IntegralChangeOfBasis P (Q.rightMulA κ) := by
  have o : normProduct.inSomeLocalChart e.w C P.y := s.imp fun _ h => h.1
  obtain ⟨c, m, x, E, on⟩ : ∃ c ∈ e.𝒜 3, ∃ x E, c.On2 x P.y E := e.approxData.cover 1 _ (Nat.coprime_one_left p) o
  obtain ⟨x', ⟨E', hEMem⟩, d⟩ := ((c.additional_joint_input_proof x _ E on _).1 s).exists
  obtain ⟨Q₁, r, -, -, Q₂, cartanForm_map_one, complement_mul_add, E₀, theta_structure_properties, -⟩ := k.controlled_approx_of_same_point (P := ⟨P.y, P.a, E⟩) (h := 1) ⟨m, ⟨o, u.1⟩, ⟨P.y, P.a, E⟩,
    ⟨1, Nat.coprime_one_left p, 1, absoluteHeight_self, (rational_action_one _).symm, by rw [adelic_map_one, one_mul], by rw [rat_cast_single_one, Matrix.mul_one]⟩, u, E, on,
    (Matrix.one_mul E).symm⟩ x' (fun f => (valuation_lt_one_iff7 e.toLoc _).2 ((Valuation.map_sub_swap _ _ _).trans_lt (d f))) 1
  obtain ⟨δ, g, e1, -⟩ := ((c.fr x' _ E' hEMem).2.2 _ _).1 theta_structure_properties
  have w := levelSet_mul_mem (levelSet_three_of_mem_closure k.h3 (mem_closure_of_mem_level3 g)) v
  refine ⟨_, levelSet_mul_mem (levelSet_inv_mem k.h3 w) complement_mul_add, of_eqv (P' := ⟨P.y, P.a, E⟩) (isogenyRelated_of_eq rfl rfl) ((isogenyRelated_of_congruence (P := Q.rightMulA _) g e1 ?_).trans (eq' cartanForm_map_one).symm) r⟩
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← mul_assoc, gen_mul_inv k.h3 w.1, one_mul]

theorem exists_twisted_point (o : P.withinBounds) (u : P.a ∈ levelCongruenceSet D p 3) (g : γ ∈ LinearGroup D p) (z : partitionValue P γ) (j : ℕ) : ∃ Q : CoordinateFamily e, Q.a ∈ levelCongruenceSet D p 3 ∧
    IntegralChangeOfBasis Q (P.rightMulA (γ ^ j)) ∧ NonzeroScalarProportional (fun i => (e.v.σ ^ j) (C.θ 3 P.y i)) (C.θ 3 Q.y) := by
  induction j with
  | zero => exact ⟨P, u, by rw [pow_zero, act_one8]; exact k.refl o, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ j ih =>
    obtain ⟨Q, a, b, s, s0, c⟩ := ih
    obtain ⟨P', f, -⟩ := exists_frobenius_frame k.h3 o
    obtain ⟨Q', f', a', s', s1, c'⟩ := exists_frobenius_frame k.h3 (withinBounds_of_rel b)
    refine ⟨Q', a' a, ?_, s' * e.v.σ s, mul_ne_zero s1 ((map_ne_zero _).2 s0), funext fun i => ?_⟩
    · rw [pow_succ', ← act_act]
      exact k.trans (k.rel_of_frame_images b f' (f.height_properties_of_number_field_eq _)) (k.hk (pow_mem7 g j) (z _ f))
    · rw [c', c, pow_succ']
      exact (congrArg (s' * ·) (map_mul e.v.σ _ _)).trans (mul_assoc _ _ _).symm

theorem exists_chart_residue_fixed (o : P.withinBounds) (u : P.a ∈ levelCongruenceSet D p 3) (g : γ ∈ LinearGroup D p) (z : partitionValue P γ) {f : ℕ} (g' : γ ^ f ∈ levelCongruenceSet D p 3) :
    ∃ (i : _) (x : _ → e.w.V), normProduct.LocalAlgebraicChart e.w C i P.y ∧ ∀ j, (x j : ℂ) = C.θ 3 P.y j / C.θ 3 P.y i ∧
      IsLocalRing.residue _ (x j) ^ p ^ f = IsLocalRing.residue _ (x j) := by
  obtain ⟨Q, a, b, c⟩ := k.exists_twisted_point o u g z f
  obtain ⟨i, -, ch, h⟩ := (e.exists_iterated_contraction.red _ _).1 (chartClose_of_rel k.h3 b a (levelSet_mul_mem u g') (mem_domain_of_withinBounds o :))
  refine ⟨i, fun j => ⟨_, ch.2.2.1 j⟩, ch, fun j => ⟨rfl, ?_⟩⟩
  obtain ⟨m, r⟩ := residue_frobenius_pow e.toLoc ⟨_, ch.2.2.1 j⟩ f
  have := h j
  rw [coord_ratio_eq c, ← map_div₀] at this
  exact r.symm.trans ((residue_eq_iff2 _ _).2 this)

theorem mul_eq_smul_one_of_reverse (u : t ∈ LinearGroup D p) (u' : t' ∈ LinearGroup D p) (h : hasDenominatorBound N t) (h' : hasDenominatorBound N t')
    (c : congruentModAwayFromP (3 * N ^ 2) ((N : HasBoundedProjectiveCoords p) • t') ((N : HasBoundedProjectiveCoords p) • t)) (v : κ ∈ levelCongruenceSet D p (3 * N ^ 2)) (r : IntegralChangeOfBasis (P.rightMulA κ) Q)
    (a : IntegralChangeOfBasis P' (P.rightMulA t)) (b : IntegralChangeOfBasis Q' (Q.rightMulA t')) (r' : IntegralChangeOfBasis (P'.rightMulA κ) Q') : t * κ = κ * t' := by
  have g := gen_mul_mem u v.1
  have := k.hk (gen_mul_inv_and_inv_mem k.h3 g).2 (k.trans (k.trans (k.trans (k.symm (k.hk v.1 a)) r') b) (k.symm (k.hk u' r)))
  rw [act_act, act_act, act_act, act_act, ← mul_assoc, gen_mul_inv k.h3 g, act_one8] at this
  have := k.free (withinBounds_of_rel this) _ (by
    rw [Matrix.mul_inv_rev, ← mul_assoc t']
    exact levelSet_mul_mem (level_mono_of_dvd (dvd_mul_right _ _) v) (conj_mem_level3_of_congruent k.h3 u' u h' h c (levelSet_inv_mem k.h3 v))) this
  rw [← one_mul (t * κ), ← this, mul_assoc, mul_assoc, gen_inv_mul k.h3 g, mul_one]

theorem commute_conj (u : a ∈ LinearGroup D p) (v : b ∈ LinearGroup D p) (h : a⁻¹ * t * a * κ = κ * (b⁻¹ * t * b)) : a * κ * b⁻¹ * t = t * (a * κ * b⁻¹) := by
  linear_combination (norm := noncomm_ring) gen_mul_inv k.h3 u * t * a * κ * b⁻¹ - a * h * b⁻¹ - a * κ * b⁻¹ * t * gen_mul_inv k.h3 v

theorem norm (g : a ∈ LinearGroup D p) (g' : t ∈ LinearGroup D p) (z : slashAction2 P γ) (r : IntegralChangeOfBasis P (P.rightMulA t)) : ∃ Q : CoordinateFamily e, IsogenyRelated (P.rightMulA a) Q ∧ Q.withinBounds ∧
    Q.a ∈ levelCongruenceSet D p 3 ∧ partitionValue Q (a⁻¹ * γ * a) ∧ IntegralChangeOfBasis Q (Q.rightMulA (a⁻¹ * t * a)) := by
  have o : (P.rightMulA a).withinBounds := ⟨(withinBounds_of_rel r).1, gen_mul_mem (withinBounds_of_rel r).2 g⟩
  obtain ⟨E, _, _, -, -, Q, q, u, -⟩ := k.pt o
  replace q : IsogenyRelated (P.rightMulA a) Q := (eq' q :)
  have s : ∀ x, (P.rightMulA x).rightMulA a = (P.rightMulA a).rightMulA (a⁻¹ * x * a) := fun x => by
    rw [act_act, act_act, ← mul_assoc, ← mul_assoc, gen_mul_inv k.h3 g, one_mul]
  obtain ⟨-, y, v, v', E', m, l, z⟩ := z
  replace z := k.hk g z
  replace r := k.hk g r
  rw [s] at z r
  exact ⟨Q, q, q.bounded_descent_of_flatness o, u, fun _ f => k.trans (k.rel_of_frame_images (of_eqv q.symm rel_refl2 (k.refl o)) f (Frame2.height_properties_of_number_field_eq (P' := ⟨y, v' * P.a, E'⟩)
    ⟨v, v', m, l, rfl⟩ a)) (of_eqv rel_refl2 (q.symm.height_properties_of_number_field_eq _) z), of_eqv q.symm (q.symm.height_properties_of_number_field_eq _) r⟩
end HeckeAxioms

variable (e) in
def polyBounded (n₀ M N B : ℕ) : Prop := ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → CoordinateFamily e) (a : ι → SquareMatrix D.n (HasBoundedProjectiveCoords p)),
  logT p M → B < s.card → θ ∈ LinearGroup D p → (∀ i ∈ s, slashAction2 (P i) γ ∧ IntegralChangeOfBasis (P i) ((P i).rightMulA θ) ∧ a i ∈ LinearGroup D p ∧
    (∀ k, hasDenominatorBound n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ hasDenominatorBound N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ levelCongruenceSet D p M,
    let η := a i * κ * (a j)⁻¹
    η ∈ e.hImageMem4 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ IntegralChangeOfBasis ((P i).rightMulA η) (P j)
variable (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (red : AdaptedPolynomialBasis) (galoisConjugation_of_inputs : galoisConjugationProperties)
include hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs
theorem exists_collisionBound_poly (D : Datum2) (C : D.ThetaFamilyData) (g : DominatesLogIterates D C) (s : Top.IsVariableOrZero D) : ∃ (c : ℕ) (F : ℕ → ℕ), ∀ (p : ℕ) [Fact p.Prime] (e : Environment D C p),
    e.toDominatesLogIterates = g → c < p → ∀ n₀ M N, polyBounded e n₀ M N ((M * N * p) ^ F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g s
  obtain ⟨N₀, -, hNBound⟩ := stepIndex coordStepRel_spec hkLe3 g
  refine ⟨c₁ + c₂ + 3, fun n₀ => C.r 3 + ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial * C.r 3 + ((2 + n₀ ^ 2) * D.n * D.n +
    (3 * n₀ ^ 2 * D.n * D.n + (2 * D.n * D.n + N₀))), fun p _ e eg l n₀ M N γ θ ι S P a lv card hCardBound h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  beta_reduce at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, hReduction⟩ := red p e eg (by omega)
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega) 1
  rw [pow_one] at galoisConjugation_of_inputs
  have k : HeckeAxioms e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (hReduction _ _ _ _ a).2.2.1,
    fun a => (galoisConjugation_of_inputs _).1 _ _ _ a, fun a b => (((galoisConjugation_of_inputs _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := exists_uniform_period_probe p
  obtain ⟨-, cl, hComparison⟩ := hNBound p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have hIndexConstraint := (h i₀ m₀).2.2.2.2.1
  have hIndexBase := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ LinearGroup D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ LinearGroup D p, (a i)⁻¹ * t * a i ∈ LinearGroup D p := fun i t m => gen_mul_mem (gen_mul_mem (gen_mul_inv_and_inv_mem h3 (ga i)).2 m) (ga i)
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties hQDegree2 hWidthLe using fun i : S => k.norm (ga i) hCardBound (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n using fun i : S => k.exists_chart_residue_fixed (complement_mul_add i) (theta_structure_properties i) (gc i _ hIndexBase) (hQDegree2 i) (pow_factorial_mem_level3 h3 (gc i _ hIndexBase) fun j => by
    rw [conj_pow3 (gen_mul_inv h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at cubic_constant_bound_le_n
  obtain ⟨R, hCardRLe, hFixedMemR⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have hFNeZero : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hFNeZero (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ hFNeZero (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ levelCongruenceSet D p 3, IntegralChangeOfBasis (Q i) ((Q j).rightMulA κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, hFixedMemR _ (cubic_constant_bound_le_n i j)⟩), fun i j c => k.exists_level3_rel_of_chartClose (theta_structure_properties i) (theta_structure_properties j) ((e.exists_iterated_contraction.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (residue_eq_iff2 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [scaled_C_zero_add_beta_le_C_zero_aux] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ k1_2 k2 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos hIndexConstraint 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨kappa, hκ⟩ := weightLevelSet D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨gamma, hγ⟩ := weightLevelSet D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨theta, hθ⟩ := weightLevelSet D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, kappa (κ i),
      gamma ((n₀ : HasBoundedProjectiveCoords p) • ((a i)⁻¹ * γ * a i)), theta ((N : HasBoundedProjectiveCoords p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have hDivisorLeM := Nat.le_of_dvd lv.1 lv.2.1
    have hPLeMNP : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 hIndexConstraint)
    have hMNSqLeMNPSq : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have hDivisorNSqLeMNPSq := (Nat.mul_le_mul_right (N ^ 2) hDivisorLeM).trans hMNSqLeMNPSq
    have hCardRLeMNPPow := hCardRLe.trans (Nat.pow_le_pow_left hPLeMNP f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card hPLeMNP hMNSqLeMNPSq hDivisorNSqLeMNPSq hCardRLeMNPPow
    refine lt_of_le_of_lt ?_ card
    have hLeWPowSelf : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have hProductLeWPow := (Nat.mul_le_mul hMNSqLeMNPSq (hLeWPowSelf (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have hIteratedPowBound := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hLeWPowSelf _) (Nat.pow_le_pow_left hCardRLeMNPPow _)) (Nat.mul_le_mul (hIteratedPowBound _ _ hProductLeWPow) (Nat.mul_le_mul
      (hIteratedPowBound _ _ (hLeWPowSelf _)) (Nat.mul_le_mul (hIteratedPowBound _ _ hDivisorNSqLeMNPSq) (hLeWPowSelf _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, hMiddleRelation, hProjection, hFinalRelation⟩ := E
  have v := mul_inv_mem_levelSet h3 (level_mono_of_dvd (one_dvd _) (k1_2 i)) (level_mono_of_dvd (one_dvd _) (k1_2 j)) (hκ _ _ (congruent_one_zero_iff.2 fun _ => entry_bound_one_of_mem_levelSet (k1_2 i))
    (congruent_one_zero_iff.2 fun _ => entry_bound_one_of_mem_levelSet (k1_2 j)) e2)
  have r := k.hk (gen_mul_inv_and_inv_mem h3 (k1_2 j).1).2 (k.trans (k.symm (k2 i)) (e1 ▸ k2 j))
  rw [act_act, act_act, gen_mul_inv h3 (k1_2 j).1, act_one8] at r
  have v' := level_mono_of_dvd ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := exists_frobenius_frame h3 (complement_mul_add i)
  obtain ⟨B, fb, -⟩ := exists_frobenius_frame h3 (complement_mul_add j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, hIndexConclusion⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, level_mono_of_dvd ((dvd_mul_right _ _).mul_right _) v, ?_, k.commute_conj (ga i) (ga j) (k.mul_eq_smul_one_of_reverse (gc i _ hIndexBase)
    (gc j _ hIndexBase) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 hMiddleRelation.symm) (level_mono_of_dvd (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (hQDegree2 i _ fa) (hQDegree2 j _ fb)
    (k.rel_of_frame_images r (fa.height_properties_of_number_field_eq _) fb)), k.commute_conj (ga i) (ga j) (k.mul_eq_smul_one_of_reverse (gc i _ hCardBound) (gc j _ hCardBound) d2 hIndexConclusion (hθ _ _ hIndexConclusion.2.2.1 d2.2.2.1 hProjection.symm) v' r
    (hWidthLe i) (hWidthLe j) r), ?_⟩
  · have := hComparison _ _ (isAutomorphism_of_mem_generators h3 (gen_mul_mem (ga i) (k1_2 i).1)) (isAutomorphism_of_mem_generators h3 (gen_mul_mem (ga j) (k1_2 j).1)) hFinalRelation
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (mem_rational_iff_generators_preimage h3 hAlgebra2 coordStepRel_spec hkLe3 (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1 e q).2 ⟨gen_mul_mem (gen_mul_mem (ga i) v.1) (gen_mul_inv_and_inv_mem h3 (ga j)).2, this⟩
  · have := k.hk (gen_mul_inv_and_inv_mem h3 (ga j)).2 (of_eqv ((cartanForm_map_one i).height_properties_of_number_field_eq _) (cartanForm_map_one j) r)
    rwa [act_act (P j), gen_mul_inv h3 (ga j), act_one8, act_act (P i), act_act] at this

theorem collision_finiteness_assembled : PigeonholeLatticeCollision := fun D C g s => let ⟨c, _, h⟩ := exists_collisionBound_poly hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem collisionBound_of_large_primes (n₀ : ℕ) : forAllLargePrimeData fun {_ _ p _} e c => ∀ M N, polyBounded e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let ⟨c, F, h⟩ := exists_collisionBound_poly hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs D C g s
  ⟨c + 1 + F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) fact_prime.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem mem_ideal_of_weightedHomogeneous : PigeonholeBound := fun D C g s => (collisionBound_of_large_primes hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs 1 D C g s).imp fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, denomBound_conj_pow v, w⟩⟩

end PureShimura2.LatticeModel.B
