/- Reading edition
Develops isogeny relatedness of Witt families, closure properties of level subgroups under
powers and divisibility, and shows factorial powers of bounded elements land in the level
three subgroup.
-/

import P.PureShimura.A.AdelicUnitGroupMembership
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Datum2 K
open Transfer4 (logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Siegel2 (NonzeroScalarProportional)
variable {D : Datum2} {p d M N m : ℕ} {a b k t t' κ γ η : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {q : PrimesAwayFromP p}

theorem exists_int_approx (h : m ≠ 0) : ∀ x : HasBoundedProjectiveCoords p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : PrimesAwayFromP p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : HasBoundedProjectiveCoords p) (q : PrimesAwayFromP p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : PrimesAwayFromP p => pos_self_pairing q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, hyNorm⟩ : ∃ y : HasBoundedProjectiveCoords p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : PrimesAwayFromP p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : PrimesAwayFromP p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, hyNorm q⟩ : ℤ_[q.1.1]) (pos_self_pairing q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (hyNorm q)).trans_eq (hNormLeR hl ⟨q.1, c⟩).symm]
theorem level_mono_of_dvd (h : M ∣ N) (u : k ∈ levelCongruenceSet D p N) : k ∈ levelCongruenceSet D p M := ⟨u.1, congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 u.2.1 q).mono (norm_natCast_le_of_dvd q h), u.2.2⟩
theorem conj_pow3 (h : a * a⁻¹ = 1) (j : ℕ) : (a⁻¹ * γ * a) ^ j = a⁻¹ * γ ^ j * a := (map_pow (powAct (mul_eq_one_comm.1 h) h) γ j).symm
theorem denomBound_conj_pow (h : hasDenominatorBound 1 (a⁻¹ * γ * a)) (j : ℕ) : hasDenominatorBound 1 (a⁻¹ * γ ^ j * a) := by
  obtain ⟨o, u, h1, h2⟩ := h
  rw [← conj_pow3 (mul_nonsing_inv _ (isUnit_of_mul_isUnit_right (det_mul (a⁻¹ * γ) a ▸ (isUnit_iff_isUnit_det _).1 u))), hasDenominatorBound,
    ← Matrix.inv_pow']
  simp only [Nat.cast_one, one_smul, congruent_one_zero_iff] at h1 h2 ⊢
  exact ⟨o, u.pow j, fun q => (h1 q).pow j, fun q => (h2 q).pow j⟩

variable [Fact p.Prime]
variable (D p) in
theorem weightLevelSet (h : m ≠ 0) : ∃ cl : SquareMatrix D.n (HasBoundedProjectiveCoords p) → SquareMatrix D.n (ZMod m), ∀ a b, congruentModAwayFromP 1 a 0 → congruentModAwayFromP 1 b 0 → cl a = cl b → congruentModAwayFromP m a b := by
  choose! z hz using exists_int_approx (p := p) h
  have k : ∀ a : SquareMatrix D.n (HasBoundedProjectiveCoords p), congruentModAwayFromP 1 a 0 → congruentModAwayFromP m (auxWidth p (queryKey (a.map z))) a := fun a u i j q =>
    (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz _ (fun q => congruent_one_zero_iff.1 u q i j) q)
  exact ⟨fun a => (a.map z).map Int.cast, fun a b u v e => congruentMod_iff_entry_bounds.2 fun q => ((congruentMod_iff_entry_bounds.1 (k a u) q).symm.trans (congruentMod_iff_entry_bounds.1 (congruentMod_of_sameValueAt fact_prime
    fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j).symm) q)).trans (congruentMod_iff_entry_bounds.1 (k b v) q)⟩
theorem level_pow_mem (h : k ∈ levelCongruenceSet D p M) (j : ℕ) : k ^ j ∈ levelCongruenceSet D p M := by
  induction j with
  | zero => rw [pow_zero]; exact one_mem_levelSet
  | succ j ih => rw [pow_succ]; exact levelSet_mul_mem ih h

variable {C : D.ThetaFamilyData} {e : Environment D C p} {P Q T P' Q' : CoordinateFamily e}
def IsogenyRelated (P Q : CoordinateFamily e) : Prop := ∃ d α, Nat.Coprime d p ∧ IsBoundedIsogeny D D d α ∧ Q.y = translateWitt α P.y ∧ Q.a = auxWidth p α * P.a
theorem eq' (h : Eq P Q) : IsogenyRelated P Q := let ⟨d, c, α, a, b, f, _⟩ := h; ⟨d, α, c, a, b, f⟩
theorem isogenyRelated_of_eq (h : Q.y = P.y) (h' : Q.a = P.a) : IsogenyRelated P Q :=
  ⟨1, 1, Nat.coprime_one_left p, absoluteHeight_self, h.trans (rational_action_one _).symm, by rw [adelic_map_one, one_mul, h']⟩
theorem IsogenyRelated.symm (h : IsogenyRelated P Q) : IsogenyRelated Q P := let ⟨d, _, c, a, b, f⟩ := h
  ⟨d, _, c, admissible_inv a, by rw [b, ← rational_action_mul, admissible_inv_mul a, rational_action_one], by rw [f, ← mul_assoc, padic_inv_mul_of_admissible a, one_mul]⟩
theorem IsogenyRelated.trans (h : IsogenyRelated P Q) (h' : IsogenyRelated Q T) : IsogenyRelated P T := let ⟨_, _, c, a, b, f⟩ := h; let ⟨_, _, c', a', b', f'⟩ := h'
  ⟨_, _, c'.mul_left c, isogeny_trans a' a, by rw [b', b, rational_action_mul], by rw [f', f, adelic_map_mul, mul_assoc]⟩
theorem IsogenyRelated.height_properties_of_number_field_eq (h : IsogenyRelated P Q) (η) : IsogenyRelated (P.rightMulA η) (Q.rightMulA η) := let ⟨d, α, c, a, b, f⟩ := h
  ⟨d, α, c, a, b, (congrArg (· * η) f).trans (mul_assoc _ _ _)⟩
theorem IsogenyRelated.eq (h : IsogenyRelated P Q) : ∃ E, Eq P ⟨Q.y, Q.a, E⟩ := let ⟨d, α, c, a, b, f⟩ := h
  ⟨P.E * ratMatrixToComplex α⁻¹, d, c, α, a, b, f, by rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, admissible_inv_mul a, rat_cast_single_one, Matrix.mul_one]⟩
theorem IsogenyRelated.bounded_descent_of_flatness (h : IsogenyRelated P Q) (o : P.withinBounds) : Q.withinBounds := let ⟨_, _, _, a, b, f⟩ := h
  ⟨by rw [b]; exact e.rowSchedule _ _ _ a o.1, by rw [f]; exact gen_mul_mem (mem_gen_of_admissible a) o.2⟩
theorem isogenyRelated_of_congruence {δ : IntGL D.n} (g : δ ∈ D.level2 3) (h : Q.y = act2 δ P.y) (h' : Q.a = auxWidth p (castMap2 δ) * P.a) : IsogenyRelated P Q :=
  ⟨1, _, Nat.coprime_one_left p, height_of_mem_congruence g, h.trans (mulVec_castInt_eq _ _).symm, h'⟩
theorem of_eqv (h : IsogenyRelated P P') (h' : IsogenyRelated Q Q') (r : IntegralChangeOfBasis P' Q') : IntegralChangeOfBasis P Q :=
  let ⟨_, _, a, b, c⟩ := r; let ⟨_, a'⟩ := (h.trans (eq' a)).eq; let ⟨_, b'⟩ := (h'.trans (eq' b)).eq
  ⟨_, _, a', b', c⟩
theorem withinBounds_of_rel (r : IntegralChangeOfBasis P Q) : P.withinBounds := by
  obtain ⟨P', Q', a, -, c, h⟩ := r
  obtain ⟨δ, g, ⟨i, s, -⟩, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  exact ((eq' a).trans (isogenyRelated_of_congruence (Q := ⟨_, _, P.E⟩) g rfl rfl)).symm.bounded_descent_of_flatness ⟨⟨i, s⟩, gen_mul_mem (mem_gen_of_admissible (height_of_mem_congruence g)) c.1⟩
theorem mem_domain_of_withinBounds (o : P.withinBounds) : P.y ∈ D.X := let ⟨_, c⟩ := o.1; c.1
theorem act_act (P : CoordinateFamily e) (a b) : (P.rightMulA a).rightMulA b = P.rightMulA (a * b) := congrArg (CoordinateFamily.mk P.y · P.E) (mul_assoc _ _ _)
theorem act_one8 (P : CoordinateFamily e) : P.rightMulA 1 = P := congrArg (CoordinateFamily.mk P.y · P.E) (mul_one _)
theorem coord_ratio_eq {κ : Type} {x x' : κ → ℂ} (h : NonzeroScalarProportional x x') (j i) : x' j / x' i = x j / x i :=
  let ⟨_, z, e⟩ := h; e ▸ mul_div_mul_left _ _ z
theorem chartClose_of_congruence_translates {δ δ' : IntGL D.n} (g : δ ∈ D.level2 3) (g' : δ' ∈ D.level2 3) {y y'} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (h : normProduct.SubFamily e.w C 3 0 (act2 δ y) (act2 δ' y')) : normProduct.SubFamily e.w C 3 0 y y' := by
  have k : ∀ δ ∈ D.level2 3, ∀ y ∈ D.X, ∀ i, normProduct.LocalAlgebraicChart e.w C i (act2 δ y) → normProduct.LocalAlgebraicChart e.w C i y ∧
      ∀ j, C.θ 3 (act2 δ y) j / C.θ 3 (act2 δ y) i = C.θ 3 y j / C.θ 3 y i := fun δ g y m i ⟨a, b, c, f⟩ => by
    have r := fun j => coord_ratio_eq (((C.base 3 three_pos dvd_rfl).1.sep y m _ a).2 ⟨δ, g, rfl⟩) j i
    simp only [r] at c f
    exact ⟨⟨m, fun z => one_ne_zero ((div_self b).symm.trans ((r i).trans (by rw [z, zero_div]))), c, f⟩, r⟩
  obtain ⟨i, a, b, c⟩ := (e.exists_iterated_contraction.red _ _).1 h
  simp only [(k δ g y m i a).2, (k δ' g' y' m' i b).2] at c
  exact (e.exists_iterated_contraction.red _ _).2 ⟨i, (k δ g y m i a).1, (k δ' g' y' m' i b).1, c⟩
def Frame2 (P P' : CoordinateFamily e) : Prop := ∃ u u', C.GaloisCompatibleData e.v.σ P.y P'.y u ∧ HasTaggedMatrixLimit u u' ∧ P'.a = u' * P.a
theorem Frame2.height_properties_of_number_field_eq (h : Frame2 P P') (η) : Frame2 (P.rightMulA η) (P'.rightMulA η) := let ⟨u, u', a, b, c⟩ := h
  ⟨u, u', a, b, (congrArg (· * η) c).trans (mul_assoc _ _ _)⟩
theorem residue_eq_iff2 {V : ValuationSubring ℂ} (x y : V) : IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
omit [Fact p.Prime] in
theorem residue_frobenius_pow (e : Loc p) (x : e.w.V) (j : ℕ) : ∃ m : (e.v.σ ^ j) x ∈ e.w.V,
    IsLocalRing.residue _ (⟨_, m⟩ : e.w.V) = IsLocalRing.residue _ x ^ p ^ j := by
  induction j with
  | zero => exact ⟨x.2, (pow_one _).symm⟩
  | succ j ih =>
    obtain ⟨m, h⟩ := ih
    rw [pow_succ', pow_succ p, pow_mul, ← h, ← map_pow]
    exact ⟨(e.hMemIff14 _).2 ((e.v.fr _).1.trans_le ((e.hMemIff14 _).1 m)), (residue_eq_iff2 _ _).2 (hTransfer5 e _ m)⟩

variable (h3 : 3 < p)
include h3
theorem mul_inv_mem_levelSet (u : a ∈ levelCongruenceSet D p 1) (v : b ∈ levelCongruenceSet D p 1) (h : congruentModAwayFromP m a b) : a * b⁻¹ ∈ levelCongruenceSet D p m :=
  have w := levelSet_mul_mem u (levelSet_inv_mem h3 v)
  ⟨w.1, congruentMod_iff_entry_bounds.2 fun q => by
    rw [← gen_mul_inv h3 v.1, ← sub_mul, ← mul_one ‖_‖]; exact (congruentMod_iff_entry_bounds.1 h q).mul (congruent_one_zero_iff.1 v.2.2 q) (norm_nonneg _) one_pos.le, w.2.2⟩
theorem conj_mem_level3_of_congruent (u : t ∈ LinearGroup D p) (u' : t' ∈ LinearGroup D p) (h : hasDenominatorBound N t) (h' : hasDenominatorBound N t') (c : congruentModAwayFromP (3 * N ^ 2) ((N : HasBoundedProjectiveCoords p) • t) ((N : HasBoundedProjectiveCoords p) • t'))
    (v : κ ∈ levelCongruenceSet D p (3 * N ^ 2)) : t * κ * t'⁻¹ ∈ levelCongruenceSet D p 3 := by
  have k : ∀ t t' κ : SquareMatrix D.n (HasBoundedProjectiveCoords p), t' ∈ LinearGroup D p → hasDenominatorBound N t → hasDenominatorBound N t' → κ ∈ levelCongruenceSet D p (3 * N ^ 2) → ∀ q : PrimesAwayFromP p,
      densityProperty q ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖ ((N : HasBoundedProjectiveCoords p) • t - (N : HasBoundedProjectiveCoords p) • t') → densityProperty q ‖((3 : ℕ) : ℚ_[q.1.1])‖ (t * κ * t'⁻¹ - 1) := by
    intro t t' κ u' h h' v q c
    have o := pos_self_pairing q h.1
    have c' : densityProperty q (‖(N : ℚ_[q.1.1])‖⁻¹ * ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖) (t - t') := fun i j => by
      rw [le_inv_mul_iff₀ o, ← norm_mul]
      rw [← smul_sub] at c
      exact c i j
    have := ((((congr_smul_zero_iff h.1).1 h.2.2.1 q).mul (congruentMod_iff_entry_bounds.1 v.2.1 q) (by positivity) (norm_nonneg _)).add c').mul
      ((congr_smul_zero_iff h.1).1 h'.2.2.2 q) (by positivity) (by positivity)
    rw [mul_sub, mul_one, sub_add_sub_cancel, sub_mul, gen_mul_inv h3 u'] at this
    exact this.mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp))
  refine ⟨gen_mul_mem (gen_mul_mem u v.1) (gen_mul_inv_and_inv_mem h3 u').2, congruentMod_iff_entry_bounds.2 fun q => k _ _ _ u' h h' v q (congruentMod_iff_entry_bounds.1 c q), congruent_one_zero_iff.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (gen_mul_inv h3 u'), ← mul_assoc]
  exact (k _ _ _ u h' h (levelSet_inv_mem h3 v) q (congruentMod_iff_entry_bounds.1 c q).symm).entry_bound_one_of_close (norm_natCast_le_one5 q 3) one_entries_norm_le_one
theorem pow_factorial_mem_level3 (g : γ ∈ LinearGroup D p) (h : ∀ j, hasDenominatorBound N (γ ^ j)) : γ ^ ((3 * N ^ 2) ^ (D.n * D.n)).factorial ∈ levelCongruenceSet D p 3 := by
  haveI : NeZero (3 * N ^ 2) := ⟨(mul_pos three_pos (pow_pos (h 0).1 2)).ne'⟩
  obtain ⟨cl, hc⟩ := weightLevelSet D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, n, c⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin ((3 * N ^ 2) ^ (D.n * D.n) + 1) =>
    cl ((N : HasBoundedProjectiveCoords p) • γ ^ i.1)) (by simp [Matrix, pow_mul])
  generalize (3 * N ^ 2) ^ (D.n * D.n) = K at i j n c
  wlog l : j < i generalizing i j
  · exact this j i n.symm c.symm (n.lt_or_gt.resolve_right l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.2))
  have := conj_mem_level3_of_congruent h3 (pow_mem7 g _) (pow_mem7 g _) (h _) (h _) (hc _ _ (h _).2.2.1 (h _).2.2.1 c) one_mem_levelSet
  rw [mul_one, ← pow_sub_mul_pow γ (le_of_lt l : j.1 ≤ i.1), mul_assoc, gen_mul_inv h3 (pow_mem7 g _), mul_one] at this
  rw [hs, pow_mul]
  exact level_pow_mem this s
theorem exists_congruence_of_related (h : IsogenyRelated P Q) (u : P.a ∈ levelCongruenceSet D p 3) (v : Q.a ∈ levelCongruenceSet D p 3) : ∃ δ ∈ D.level2 3, Q.y = act2 δ P.y := by
  obtain ⟨d, α, c, a, b, f⟩ := h
  have := levelSet_mul_mem v (levelSet_inv_mem h3 u)
  rw [f, mul_assoc, gen_mul_inv h3 u.1, mul_one] at this
  obtain ⟨δ, g, rfl⟩ := exists_congruence_of_height a c three_pos (finiteness_branch_of_auxiliary_results h3) this
  exact ⟨δ, g, b.trans (mulVec_castInt_eq _ _)⟩
theorem chartClose_of_rel (r : IntegralChangeOfBasis P Q) (u : P.a ∈ levelCongruenceSet D p 3) (v : Q.a ∈ levelCongruenceSet D p 3) (m : Q.y ∈ D.X) : normProduct.SubFamily e.w C 3 0 P.y Q.y := by
  have o := mem_domain_of_withinBounds (withinBounds_of_rel r)
  obtain ⟨P', Q', a, b, c, h⟩ := r
  have := levelSet_mul_mem (levelSet_three_of_mem_closure h3 (k := Q'.a * P'.a⁻¹) fun M m l => (h M m l).imp fun δ g => ⟨g.1, congruentMod_iff_entry_bounds.2 fun q => by
    have := ((congruentMod_iff_entry_bounds.1 g.2.2 q).mono (norm_natCast_le_of_dvd q (dvd_mul_left M 3))).mul (congruent_one_zero_iff.1 c.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, mul_assoc, gen_mul_inv h3 c.1, mul_one] at this⟩) c
  rw [mul_assoc, gen_inv_mul h3 c.1, mul_one] at this
  obtain ⟨δ, g, s, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨δ₁, g₁, e₁⟩ := exists_congruence_of_related h3 (eq' a) u c
  obtain ⟨δ₂, g₂, e₂⟩ := exists_congruence_of_related h3 (eq' b) v this
  rw [e₁, e₂, ← mulVec_castInt_eq, ← mulVec_castInt_eq δ₁, ← rational_action_mul, ← castGL_mul, mulVec_castInt_eq] at s
  exact chartClose_of_congruence_translates (mul_mem g g₁) g₂ o m s
theorem exists_frobenius_frame (o : P.withinBounds) : ∃ P', Frame2 P P' ∧ (P.a ∈ levelCongruenceSet D p 3 → P'.a ∈ levelCongruenceSet D p 3) ∧ NonzeroScalarProportional (fun i => e.v.σ (C.θ 3 P.y i)) (C.θ 3 P'.y) :=
  let ⟨y, u, m, c⟩ := exists_frobenius_conjugate_point e (mem_domain_of_withinBounds o); let ⟨u', a, b⟩ := exists_congruence_lift2 h3 e m
  ⟨⟨y, u' * P.a, P.E⟩, ⟨u, u', m, b, rfl⟩, levelSet_mul_mem a, c⟩
theorem related_of_two_frames (h : Frame2 P P') (h' : Frame2 P Q') : IsogenyRelated P' Q' := by
  obtain ⟨u, u', a, b, c⟩ := h
  obtain ⟨v, v', a', b', c'⟩ := h'
  obtain ⟨δ, g, e1, e2⟩ := (LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) _ _ _ _ a).2.1 1 (one_mem _) _ v (by
    rw [← mulVec_castInt_eq, show castMap2 (1 : IntGL D.n) = 1 from L.cast_integral_matrix_one, rational_action_one]; exact a')
  refine isogenyRelated_of_congruence g e1 (c'.trans (by
    rw [c, ← mul_assoc]
    refine congrArg (· * _) (eq_of_congruent_all_levels fact_prime h3 fun M l => congruentMod_iff_entry_bounds.2 fun q => ?_)
    have := congruentMod_iff_entry_bounds.1 (congruentMod_of_sameValueAt fact_prime (e2 M l.1)) q
    rw [Units.val_one, mul_one, castIntMatrix_mul, adelic_map_mul] at this
    exact ((congruentMod_iff_entry_bounds.1 (b' M l.1 l.2.2) q).symm.trans this).trans ((entry_bound_sub_self (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 (b M l.1 l.2.2) q)
      (norm_nonneg _) (int_matrix_entries_norm_le_one _) b.int)))

end PureShimura2.LatticeModel.B
