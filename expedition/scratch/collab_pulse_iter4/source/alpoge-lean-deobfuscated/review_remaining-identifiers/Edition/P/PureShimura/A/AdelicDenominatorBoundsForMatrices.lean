/- Reading edition
Develops denominator bounds for invertible matrices over the product of ℚ_q away from p,
covering integer approximation, multiplicativity, inverses, conjugation and the rigidity
of torsion close to the identity.
-/

import P.PureShimura.U.UniformCollisionAndRepresentatives
import P.PureShimura.C.CountingAndUnipotentMatrixLemmas
import P.PureShimura.L.LocalIntegralityAndWittActions
import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Datum2
open Transfer4 (logT Eqv queryKey Lower2)
variable {p n m N N' M : ℕ} {a b : SquareMatrix n (HasBoundedProjectiveCoords p)} {q : PrimesAwayFromP p} {r : ℝ}

theorem exists_int_approx2 (h : m ≠ 0) : ∀ x : HasBoundedProjectiveCoords p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : PrimesAwayFromP p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : HasBoundedProjectiveCoords p) (q : PrimesAwayFromP p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : PrimesAwayFromP p => K.pos_self_pairing q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, hyNorm⟩ : ∃ y : HasBoundedProjectiveCoords p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : PrimesAwayFromP p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : PrimesAwayFromP p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, hyNorm q⟩ : ℤ_[q.1.1]) (K.pos_self_pairing q hl.pos)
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
theorem exists_int_matrix_congr (h : m ≠ 0) (u : congruentModAwayFromP 1 a 0) : ∃ A : SquareMatrix n ℤ, congruentModAwayFromP m (auxWidth p (queryKey A)) a := by
  choose z hz using fun i j => exists_int_approx2 h (a i j) fun q => boundedOne_iff_forall_prime.1 u q i j
  exact ⟨.of z, fun i j q => (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz i j q)⟩
theorem map_complexify_of_sameValueAt (hp : p.Prime) {A B : SquareMatrix n ℤ} (h : sameValueAt M A B) : congruentModAwayFromP M (auxWidth p (queryKey A)) (auxWidth p (queryKey B)) := by
  choose Z hDataZ using h
  refine congruentMod_of_eqv hp ⟨0, .of Z, Matrix.ext fun i j => ?_⟩
  simpa [queryKey] using congrArg (Int.cast : ℤ → ℚ) (hDataZ i j)
theorem natSmul_iff (h : 0 < N) : densityProperty q (‖(N : ℚ_[q.1.1])‖ * r) ((N : HasBoundedProjectiveCoords p) • a) ↔ densityProperty q r a := forall₂_congr fun i j =>
  (iff_of_eq (congrArg (· ≤ _) (norm_mul (N : ℚ_[q.1.1]) (a i j q)))).trans (mul_le_mul_iff_right₀ (K.pos_self_pairing q h))
theorem local_bound_of_eq (e : a = b) (h : densityProperty q r b) : densityProperty q r a := e ▸ h
theorem mul18 (h : hasDenominatorBound N a) (h' : hasDenominatorBound N' b) : hasDenominatorBound (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  boundedOne_iff_forall_prime.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (boundedOne_iff_forall_prime.1 h.2.2.1 q).densityOne_mul (boundedOne_iff_forall_prime.1 h'.2.2.1 q),
  boundedOne_iff_forall_prime.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (boundedOne_iff_forall_prime.1 h'.2.2.2 q).densityOne_mul (boundedOne_iff_forall_prime.1 h.2.2.2 q)⟩
abbrev U (n p : ℕ) := (SquareMatrix n (HasBoundedProjectiveCoords p))ˣ
def LevelBounded (N : ℕ) (u : U n p) : Prop := hasDenominatorBound N u.1
variable {g u x y : U n p}
theorem levelBounded_iff : LevelBounded N u ↔ 0 < N ∧ ∀ q, densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • u.1) ∧ densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • u⁻¹.1) := by
  simp only [LevelBounded, hasDenominatorBound, boundedOne_iff_forall_prime, u.isUnit, true_and, coe_units_inv, forall_and]
theorem denominator_one_iff_local_bounds : LevelBounded 1 u ↔ ∀ q, densityProperty q 1 u.1 ∧ densityProperty q 1 u⁻¹.1 := by simp only [levelBounded_iff, one_pos, true_and, Nat.cast_one, one_smul]
theorem LevelBounded.mul (h : LevelBounded N x) (h' : LevelBounded N' y) : LevelBounded (N * N') (x * y) := mul18 h h'
theorem LevelBounded.inv2 (h : LevelBounded N x) : LevelBounded N x⁻¹ := levelBounded_iff.2 ⟨h.1, fun q => ((levelBounded_iff.1 h).2 q).symm⟩
theorem LevelBounded.of_dist_le2 (h : LevelBounded N x) (e : x = y) (e' : N = N' := by ring) : LevelBounded N' y := e ▸ e' ▸ h
variable (p) in
def toAdelicUnits : (SquareMatrix n ℚ)ˣ →* U n p := Units.map (diagonalRatCastHom p).mapMatrix.toMonoidHom
theorem scaled_bound_of_int_multiple {α : SquareMatrix n ℚ} (h : ∃ A, queryKey A = (N : ℚ) • α) : densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • auxWidth p α) :=
  let ⟨A, e⟩ := h; complexify_natCast_smul (p := p) N α ▸ e ▸ int_matrix_entries_norm_le_one A
theorem denominator_bound_of_rat {α : (SquareMatrix n ℚ)ˣ} (h : Lower2 N α.1) : LevelBounded N (toAdelicUnits p α) := let ⟨a, _, A, B, c, d⟩ := h
  levelBounded_iff.2 ⟨a, fun _ => ⟨scaled_bound_of_int_multiple ⟨A, c⟩, scaled_bound_of_int_multiple (α := α⁻¹.1) ⟨B, coe_units_inv α ▸ d⟩⟩⟩
theorem Lower2.scaleParameter {α : SquareMatrix n ℚ} (h : Lower2 N α) : IsUnit α := (isUnit_iff_isUnit_det _).2 h.2.1.isUnit
theorem conj_bound_of_close (h : LevelBounded N g) (c : densityProperty q ‖((N ^ 2 : ℕ) : ℚ_[q.1.1])‖ (a - b)) (i : densityProperty q 1 (g⁻¹.1 * b * g.1)) : densityProperty q 1 (g⁻¹.1 * a * g.1) := by
  refine densityProperty.entry_bound_one_of_close ((natSmul_iff (pow_pos h.1 2)).1 ?_) le_rfl i
  have := (((levelBounded_iff.1 h).2 q).2.mul c one_pos.le (norm_nonneg _)).mul ((levelBounded_iff.1 h).2 q).1 (by positivity) one_pos.le
  rwa [one_mul, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, ← pow_two, mul_sub, sub_mul] at this
theorem density_conj_of_levelBounded (h : LevelBounded N g) (c : congruentModAwayFromP (N ^ 2) x.1 1) (q) : densityProperty q 1 (g⁻¹ * x * g).1 :=
  conj_bound_of_close h (congruentMod_iff_entry_bounds.1 c q) (by rw [mul_one, g.inv_mul]; exact one_entries_norm_le_one)
theorem inv_mul_congr_of_close (h : LevelBounded N x) (c : ∀ q : PrimesAwayFromP p, densityProperty q ‖((N * (N * M) : ℕ) : ℚ_[q.1.1])‖ ((N : HasBoundedProjectiveCoords p) • y.1 - (N : HasBoundedProjectiveCoords p) • x.1)) :
    congruentModAwayFromP M (x⁻¹ * y).1 1 := congruentMod_iff_entry_bounds.2 fun q => (natSmul_iff h.1).1 ((natSmul_iff h.1).1 (by
  have := ((levelBounded_iff.1 h).2 q).2.mul (c q) one_pos.le (norm_nonneg _)
  rwa [one_mul, ← smul_sub, smul_mul_assoc, mul_smul_comm, mul_sub, x.inv_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at this))
theorem exp (hp : p.Prime) (h : ∀ j, LevelBounded N (u ^ j)) (m0 : 0 < M) : ∃ m, congruentModAwayFromP M (u ^ (m + 1)).1 1 ∧ congruentModAwayFromP M (u ^ (m + 1))⁻¹.1 1 := by
  haveI : NeZero (N * (N * M)) := ⟨(mul_pos (h 0).1 (mul_pos (h 0).1 m0)).ne'⟩
  choose A hA using fun j => exists_int_matrix_congr (NeZero.ne (N * (N * M))) (h j).2.2.1
  obtain ⟨i, j, ne, c⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (A j).map (Int.cast : ℤ → ZMod (N * (N * M)))
  wlog l : i < j generalizing i j
  · exact this j i ne.symm c.symm (ne.lt_or_gt.resolve_left l)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have := fun q => ((congruentMod_iff_entry_bounds.1 (hA _) q).symm.trans (congruentMod_iff_entry_bounds.1 (map_complexify_of_sameValueAt hp fun a b =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ c a b)) q)).trans (congruentMod_iff_entry_bounds.1 (hA i) q)
  exact ⟨m, (by group : (u ^ i)⁻¹ * u ^ (i + m + 1) = u ^ (m + 1)) ▸ inv_mul_congr_of_close (h i) this,
    (by group : (u ^ (i + m + 1))⁻¹ * u ^ i = (u ^ (m + 1))⁻¹) ▸ inv_mul_congr_of_close (h _) fun q => (this q).symm⟩
theorem LevelBounded.pow (h : LevelBounded 1 u) (j : ℕ) : LevelBounded 1 (u ^ j) := LevelBounded.of_dist_le2 (N := 1 ^ j) (x := u ^ j) (hasDenominatorBound.pow h j) rfl (one_pow j)
theorem pow7 {G : Type} [Group G] (g u : G) (m : ℕ) : (g⁻¹ * u * g) ^ m = g⁻¹ * u ^ m * g := by
  simpa using conj_pow (i := m) (a := g⁻¹) (b := u)
theorem conj_denominator_one_of_bounded (hp : p.Prime) (h : LevelBounded N g) (h' : LevelBounded 1 u) (c : ∀ q, densityProperty q 1 (g⁻¹ * u * g).1) : LevelBounded 1 (g⁻¹ * u * g) := denominator_one_iff_local_bounds.2 fun q => ⟨c q, by
  obtain ⟨m, -, e⟩ := exp hp h'.pow (pow_pos h.1 2)
  rw [show (g⁻¹ * u * g)⁻¹ = (g⁻¹ * u * g) ^ m * (g⁻¹ * (u ^ (m + 1))⁻¹ * g) by rw [pow7]; group,
    Units.val_mul, Units.val_pow_eq_pow_val]
  exact ((c q).pow m).densityOne_mul (density_conj_of_levelBounded h e q)⟩

theorem eq_one_of_pow_eq_one_near_one (output : boundedFiberWitnesses) (e : Loc p) (h2 : 2 < p) {z : SquareMatrix n e.K} (i : e.I z) (s : e.S (z - 1)) (m0 : m ≠ 0) (k : z ^ m = 1) : z = 1 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : SquareMatrix n e.W, e.W.subtype.mapMatrix Z = z := ⟨.of fun a b => ⟨_, i a b⟩, rfl⟩
  obtain ⟨⟨-, h, hm⟩, pd, -⟩ := output.2 p e
  rw [← map_one e.W.subtype.mapMatrix] at s k ⊢
  rw [← map_sub] at s
  refine congrArg _ (PureShimura2.Reduction16.eq_one_of_pow_eq_one_of_reduction e.v.hp.1 h2 pd.1.ne_zero (hm.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))) m0 Z ?_
    (Matrix.map_injective Subtype.val_injective ((map_pow e.W.subtype.mapMatrix Z m).trans k)))
  rw [← map_one (IsLocalRing.residue e.W).mapMatrix, ← sub_eq_zero, ← map_sub]
  refine Matrix.ext fun a b => (IsLocalRing.residue_eq_zero_iff _).2 fun u => ?_
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have := congrArg (fun x : e.W => e.v.ν x.1.1) hy
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (s a b) ((e.hMemIff14 _).1 y.2)).ne this
theorem bounded_index_of_group_inputs (grp : compatibleLevelsExist) (red : AdaptedPolynomialBasis) (rat : RationalImageAndCanonicalHeightBound) (output : boundedFiberWitnesses) : BoundedStabilizerCard := fun D C g hg => by
  obtain ⟨c1, -, grp⟩ := grp D C g hg
  obtain ⟨c2, -, red⟩ := red D C g hg
  obtain ⟨ratConst, -, rat⟩ := rat D C g hg
  refine ⟨c1 + c2 + ratConst + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J hIndexJ using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have hMulRel := fun η η' => (r1 _ _ (hIndexJ η)).1 _ _ (hIndexJ η')
  have hMem := fun η : S => (r1 _ _ (hIndexJ η)).2 (h η η.2).2.2.1
  have hJMul : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (hIndexJ _)).1 _ _ (hMulRel η η').1).2.1 rfl
  let φ : S →* SquareMatrix e.s.N e.K := ⟨⟨J, by
    have := (inv_mem_and_mul_inv e.hH.1 (hMem 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← hJMul, one_mul]⟩, hJMul⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, boundedOne_iff_forall_prime.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (congruentMod_iff_entry_bounds.1 b q).entry_bound_one_of_close (norm_natCast_le_one5 q 3) one_entries_norm_le_one⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) (hMem η).1
  obtain ⟨f, hf⟩ := e.weightLevelSet e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := eq_one_of_pow_eq_one_near_one output e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (hMem _).2.1 (hMem _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((hMulRel _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

end PureShimura2.LatticeModel.Reduction16
