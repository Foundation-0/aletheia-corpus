/- Reading edition
Develops Zariski-type closures relative to automorphic function families, orbit invariance
under congruence subgroups, double-coset stability of height and residue conditions, and
the descent of closed sets along congruence levels.
-/

import P.PureShimura.T.TraceNondegeneracyAndStepBounds
import P.PureShimura.S.SubvarietyIrreducibleCoreAssembly
import P.PureShimura.L.LocalDifferentialModelConstruction

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
open Matrix Complex Filter Topology Metric PureShimura2.E.TorsionApproximation PureShimura2.Z.logT PureShimura2.scaleFactor5.K
open PureShimura2.L (hgZero2 cast_integral_matrix_mul cast_integral_matrix_inv_products cast_integral_matrix_one cayley_param_bijection lie_domain_chart_structure canonical_heights_holds3 lie_domain_transport_by_isomorphism2)
open PureShimura2.E (UniformResiduesBelowDepth FormAlgebra toPadicSquareMatrix)
open PureShimura2.Transfer4 (queryKey Lower2)
open PureShimura2.H (modularAction)
open PureShimura2.LinearGroup (arithmetic_action_inv_apply2 approxClosure)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mul_apply arithmeticAction_one_apply)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open Siegel2.F (coordForm)
variable {l M N N' : ℕ} {D : Datum2} {α β : SquareMatrix D.n ℚ} {γ γ' : IntGL D.n} {B T W : Set (Vec2 D.n ℝ)} {g : SquareMatrix D.n ℝ} {U : RationalSubspace D.n}
  {b y : Vec2 D.n ℝ}

theorem exists_closed_superset_of_irreducible (ir : D.IsAnalyticallyIrreducible B) (m : b ∈ B) (hSubset35 : B ⊆ D.X) {𝒞 : Set (Set (Vec2 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions Y) (h : ∀ f ∈ D.polynomialGrowthFunctions, (∀ x ∈ ⋃₀ 𝒞, f x = 0) → ∀ x ∈ B, f x = 0) :
    ∃ Y ∈ 𝒞, B ⊆ Y := by
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact absurd (h 1 (relMatrix D).one_mem (by simp) b m) one_ne_zero
  | @insert Y 𝒞 _ _ ih =>
    by_cases s : B ⊆ Y
    · exact ⟨Y, Set.mem_insert _ _, s⟩
    obtain ⟨x, p, q⟩ := Set.not_subset.1 s
    obtain ⟨f', a, c, d⟩ := (closed_iff.1 (cl Y (Set.mem_insert _ _))).2 x (hSubset35 p) q
    exact (ih (fun Z u => cl Z (Set.mem_insert_of_mem _ u)) fun f u v => (ir f' f a.1 u.1 (h _ ((relMatrix D).mul_mem a u) fun x w =>
      mul_eq_zero.2 (((Set.sUnion_insert _ _).le w).imp (c x) (v x)))).resolve_left fun z => d (z x p)).imp
        fun Z u => ⟨Set.mem_insert_of_mem _ u.1, u.2⟩
def extended_group_law_consequences (T : Set (Vec2 D.n ℝ)) : Set (Vec2 D.n ℝ) := {x ∈ D.X | ∀ f ∈ {f ∈ D.polynomialGrowthFunctions | ∀ y ∈ T, f y = 0}, f x = 0}
theorem mem_closure_of_mem (h : y ∈ D.X) (m : y ∈ T) : y ∈ extended_group_law_consequences T := ⟨h, fun _ a => a.2 y m⟩
theorem closure_subset_of_closed (h : Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W) (s : T ⊆ W) : extended_group_law_consequences T ⊆ W := fun x m => by_contra fun n =>
  let ⟨f, a, b, c⟩ := (closed_iff.1 h).2 x m.1 n; c (m.2 f ⟨a, fun y u => b y (s u)⟩)
theorem invariantClosed_of_closed_homogeneous (h : Siegel2.F.Closed2 D.X {f | ∃ k, D.IsAutomorphicForm N k f} W) : approxClosure D N W := by
  obtain ⟨a, c⟩ := closed_iff.1 h
  refine ⟨closed_iff.2 ⟨a, fun y m n => (c y m n).imp fun f e => ⟨e.1.choose_spec.1, e.2⟩⟩, Set.Subset.antisymm ?_ fun _ => mem_orbit_self2⟩
  rintro _ ⟨γ, u, y, m, rfl⟩
  by_contra n
  obtain ⟨f, ⟨k, p⟩, q, r⟩ := c _ (action_mem_domain2 u (a m)) n
  exact r (vanish_on_orbit2 (Γ := D.level2 N) p a q _ ⟨γ, u, y, m, rfl⟩)
theorem orbit_subset_domain (h : B ⊆ D.X) : orbitSet (D.level2 N) B ⊆ D.X := by rintro _ ⟨γ, u, y, m, rfl⟩; exact action_mem_domain2 u (h m)
theorem action_mem_orbit (u : γ ∈ D.level2 N) (m : y ∈ orbitSet (D.level2 N) B) : act2 γ y ∈ orbitSet (D.level2 N) B :=
  let ⟨δ, v, x, p, e⟩ := m; ⟨γ * δ, mul_mem u v, x, p, by rw [e, arithmeticAction_mul_apply]⟩
theorem inv_doubleCoset_eq : (castMap2 γ * α * castMap2 γ')⁻¹ = castMap2 γ'⁻¹ * α⁻¹ * castMap2 γ⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, show (castMap2 γ)⁻¹ = castMap2 γ⁻¹ from inv_eq_right_inv (cast_integral_matrix_inv_products γ).1,
    show (castMap2 γ')⁻¹ = castMap2 γ'⁻¹ from inv_eq_right_inv (cast_integral_matrix_inv_products γ').1]
theorem lower_doubleCoset (γ γ' : IntGL D.n) (h : Lower2 N α) : Lower2 N (castMap2 γ * α * castMap2 γ') := by
  obtain ⟨hPos13, d, A, A', a, a'⟩ := h
  have k : ∀ (γ γ' : IntGL D.n) {A α}, queryKey A = (N : ℚ) • α → queryKey (γ.1 * A * γ'.1) = (N : ℚ) • (castMap2 γ * α * castMap2 γ') := fun γ γ' A α e => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
    exact (map_mul (height_mul2 _) _ _).trans (congrArg (· * _) (map_mul (height_mul2 _) _ _))
  have z : ∀ γ : IntGL D.n, (castMap2 γ).det ≠ 0 := fun γ => (isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1).ne_zero
  exact ⟨hPos13, by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (z γ) d) (z γ'), _, _, k γ γ' a,
    (k γ'⁻¹ γ⁻¹ a').trans (congrArg _ inv_doubleCoset_eq.symm)⟩
theorem map_inv_map_cancel (i : D.EquivariantBasisChanges D α) (U : RationalSubspace D.n) : (U.map α⁻¹.mulVecLin).map α.mulVecLin = U ∧
    (U.map α.mulVecLin).map α⁻¹.mulVecLin = U := by
  simp only [← Submodule.map_comp, ← mulVecLin_mul, mul_nonsing_inv _ (isUnit_det_of_basisChange i), nonsing_inv_mul _ (isUnit_det_of_basisChange i),
    mulVecLin_one, Submodule.map_id, and_self]
theorem map_eq_bot_or_top_of_equivariant (i : D.EquivariantBasisChanges D α) : (U.map α.mulVecLin = ⊥ → U = ⊥) ∧ (U.map α.mulVecLin = ⊤ → U = ⊤) :=
  ⟨fun e => by rw [← (map_inv_map_cancel i U).2, e, Submodule.map_bot], fun e => top_unique (by
    rw [← (map_inv_map_cancel i U).2, e]; exact (map_inv_map_cancel i ⊤).2.ge.trans (Submodule.map_mono le_top))⟩
section
variable [Fact l.Prime] {ε : SquareMatrix D.n ℚ_[l]} {j : ℕ}
theorem boundedStepSet_of_doubleCoset_reps {A A' : Set (SquareMatrix D.n ℚ)} (h : HasBoundedDenominators (l := l) A') (k : ∀ α ∈ A, ∃ γ γ', castMap2 γ * α * castMap2 γ' ∈ A') : HasBoundedDenominators (l := l) A :=
  h.imp fun j a α m => by
    obtain ⟨γ, γ', e⟩ := k α m
    have := lower_doubleCoset γ⁻¹ γ'⁻¹ (a _ e)
    rwa [mul_assoc, mul_assoc _ (castMap2 γ'), show castMap2 γ' * castMap2 γ'⁻¹ = 1 from (cast_integral_matrix_inv_products γ').1, mul_one, ← mul_assoc,
      show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products γ).2, one_mul] at this
theorem padic_norm_bounds_of_congruence (h : γ ∈ D.level2 (M * l ^ j)) : ‖ratMatrixCastHom ℚ_[l] (castMap2 γ) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j ∧ ‖ratMatrixCastHom ℚ_[l] (castMap2 γ)‖ ≤ 1 := by
  have z : ∀ A : SquareMatrix D.n ℤ, ‖ratMatrixCastHom ℚ_[l] (height_mul2 _ A)‖ ≤ 1 := fun A => (matrix_norm_le_iff zero_le_one).2 fun p q =>
    (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := exists_integral_of_congr_one (LinearGroup.sameValueAt_of_dvd (dvd_mul_left _ M) (congr_one_of_mem_congruence h))
  refine ⟨?_, z _⟩
  rw [show castMap2 γ = _ from e, map_add, map_one, add_sub_cancel_left, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (z S)
theorem doubleCoset_mem_uniformResidues (h : γ ∈ D.level2 (M * l ^ j)) (h' : γ' ∈ D.level2 (M * l ^ j)) (a : α ∈ UniformResiduesBelowDepth D l M) : castMap2 γ * α * castMap2 γ' ∈ UniformResiduesBelowDepth D l M :=
  mul_mem_uniform2 (mul_mem_uniform2 (intCast_mem_residues_of_congruence (Fact.out : l.Prime).pos (LinearGroup.roundedWeight_le_scaled (dvd_mul_right _ _) h)) a)
    (intCast_mem_residues_of_congruence (Fact.out : l.Prime).pos (LinearGroup.roundedWeight_le_scaled (dvd_mul_right _ _) h'))
theorem doubleCoset_mem_of_rankDistance (p : Place2 D ε) (h : γ ∈ D.level2 (M * l ^ (j + 1))) (h' : γ' ∈ D.level2 (M * l ^ (j + 1))) (a : α ∈ boundedTwistedSet D M ε) :
    castMap2 γ * α * castMap2 γ' ∈ boundedTwistedSet D M ε := by
  have e1 := (matrix_norm_le_iff zero_le_one).2 p.2
  have k : ∀ γ ∈ D.level2 (M * l ^ (j + 1)), ∀ γ' ∈ D.level2 (M * l ^ (j + 1)), ∀ α, EntriesBounded2 1 (ε + (1 - ε) * toPadicSquareMatrix α) →
      EntriesBounded2 1 (ε + (1 - ε) * toPadicSquareMatrix (castMap2 γ * α * castMap2 γ')) := fun γ h γ' h' α a => by
    obtain ⟨n1, hN⟩ := padic_norm_bounds_of_congruence h
    obtain ⟨hEmb, hInvEmb⟩ := padic_norm_bounds_of_congruence (inv_mem h)
    have i : ratMatrixCastHom ℚ_[l] (castMap2 γ) * ratMatrixCastHom ℚ_[l] (castMap2 γ⁻¹) = 1 := by rw [← map_mul, show castMap2 γ * castMap2 γ⁻¹ = 1 from (cast_integral_matrix_inv_products γ).1, map_one]
    have hm : L.harm D.L (ratMatrixCastHom ℚ_[l] (castMap2 γ)) := isAut_map_ringHom _ (basisChange_of_mem_congruence h).2.2.1
    change EntriesBounded2 1 (ε + (1 - ε) * ratMatrixCastHom ℚ_[l] _)
    rw [map_mul, map_mul]
    generalize ratMatrixCastHom ℚ_[l] (castMap2 γ) = G, ratMatrixCastHom ℚ_[l] (castMap2 γ⁻¹) = G' at n1 hN hEmb hInvEmb i hm
    have i' := mul_eq_one_comm.1 i
    have c := scaleFactor5.SpanProjection.IsAdCompatible.mul_eq_smul_one_of_reverse (D := D) (S := ε) (T := G' * ε * G) (fun x => (p.1.2.1 x).symm) fun x => by
      rw [mul_assoc (G' * ε), hm x, ← mul_assoc (G' * ε), mul_assoc G' ε (ad _ _ _), p.1.2.1, ← mul_assoc G', hm.inv2 i,
        mulVec_mulVec, i', one_mulVec]
      simp only [mul_assoc]
    have s : G' * ε * G * (G' * ε * G) = G' * ε * G := by
      rw [mul_assoc _ G, ← mul_assoc G, ← mul_assoc G, i, one_mul, ← mul_assoc, mul_assoc G', p.1.1]
    have d : ‖ε - G' * ε * G‖ < 1 := by
      rw [show ε - G' * ε * G = -((G' - 1) * ε + G' * (ε * (G - 1))) by noncomm_ring, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le ((hProd5 e1 _).trans hEmb) ((norm_mul_le_of_norm_le_one hInvEmb _).trans
        ((norm_mul_le_of_norm_le_one e1 _).trans n1))).trans_lt (pow_lt_one₀ (norm_nonneg _) trace_duality_and_real_span j.succ_ne_zero))
    have z : ε = G' * ε * G := by
      generalize G' * ε * G = ε' at c s d
      have := norm_le_norm_add_small_mul (w := -((ε - ε') * (ε - ε'))) (by rw [norm_neg]; exact (norm_mul_le_of_norm_le_one d.le _).trans_lt d) (ε - ε')
      rw [show (ε - ε') * (ε - ε') = ε - ε * ε' - ε * ε' + ε' by rw [mul_sub, sub_mul, sub_mul, p.1.1, s, ← c]; abel,
        show -(ε - ε * ε' - ε * ε' + ε') * (ε - ε') = -(ε - ε') by
          simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc, p.1.1, s, ← c]
          rw [← mul_assoc, p.1.1]; abel, add_neg_cancel, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have z' : ε * G = G * ε := (congrArg (G * ·) z).symm ▸ by
      beta_reduce
      rw [← mul_assoc, ← mul_assoc, i, one_mul]
    rw [show (1 - ε) * (G * ratMatrixCastHom ℚ_[l] α * ratMatrixCastHom ℚ_[l] (castMap2 γ')) = G * ((ε + (1 - ε) * ratMatrixCastHom ℚ_[l] α + -ε) * ratMatrixCastHom ℚ_[l] (castMap2 γ')) by
      rw [add_neg_cancel_comm]; simp only [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, z']]
    exact (matrix_norm_le_iff zero_le_one).1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ((norm_mul_le_of_norm_le_one hN _).trans ((hProd5 (padic_norm_bounds_of_congruence h').2 _).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((matrix_norm_le_iff zero_le_one).2 a) ((norm_neg _).trans_le e1)))))))
  exact ⟨doubleCoset_mem_uniformResidues h h' a.1, k γ h γ' h' α a.2.1, by rw [inv_doubleCoset_eq]; exact k _ (inv_mem h') _ (inv_mem h) _ a.2.2⟩
theorem generalPosition_of_action (p : Place2 D ε) (h : γ ∈ D.level2 (M * l ^ (j + 1))) (m : y ∈ D.X) (a : GeneralPosition2 D M ε (act2 γ y)) : GeneralPosition2 D M ε y :=
  ⟨m, boundedStepSet_of_doubleCoset_reps a.2.1 fun α u => ⟨γ, γ⁻¹, doubleCoset_mem_of_rankDistance p h (inv_mem h) u.1, show modularAction D _ _ = _ by
    rw [action_mul4, action_mul4, actOn_intCast_eq_arithmeticAction, actOn_intCast_eq_arithmeticAction, arithmetic_action_inv_apply2, show modularAction D α y = y from u.2]⟩, fun U t n n' => boundedStepSet_of_doubleCoset_reps (a.2.2 _
      (actOn_intCast_eq_arithmeticAction γ y ▸ (lie_domain_transport_by_isomorphism2 D D _ U y (basisChange_of_mem_congruence h) t.1).2.2.2.2 t) (mt (map_eq_bot_or_top_of_equivariant (basisChange_of_mem_congruence h)).1 n) (mt (map_eq_bot_or_top_of_equivariant (basisChange_of_mem_congruence h)).2 n'))
    fun α u => ⟨γ, γ⁻¹, doubleCoset_mem_of_rankDistance p h (inv_mem h) u.1, by
      rw [← Submodule.map_comp, ← mulVecLin_mul, mul_assoc, show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products γ).2, mul_one, mulVecLin_mul,
        Submodule.map_comp, u.2]⟩⟩
theorem exists_level_orbit_containment (c : M.Coprime l) (M0 : 0 < M) (hCubeMul : 3 ∣ M * l ^ j) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ
    {A | ∃ γ, (γ ∈ D.level2 (M * l ^ j) ∧ ∀ y ∈ B, act2 γ y ∈ B) ∧ A = queryKey γ.1 - 1}) :
    ∃ j₀, ∀ i, orbitSet (D.level2 (M * l ^ (j + j₀))) B ⊆ orbitSet (D.level2 (M * l ^ i)) B := by
  have le : Subgroup.closure {γ ∈ D.level2 (M * l ^ j) | ∀ y ∈ B, act2 γ y ∈ B} ≤ D.level2 (M * l ^ j) :=
    (Subgroup.closure_le _).2 fun _ a => a.1
  obtain ⟨ε, e, H⟩ := E.LevelThreeApproximation.exists_finite_valuation_conditions D l _ (le.trans (LinearGroup.roundedWeight_le_scaled hCubeMul)) fun x => Submodule.span_mono
    (fun A => Exists.imp fun γ => And.imp_left fun a => Subgroup.subset_closure a) (s x)
  obtain ⟨j₀, h0⟩ := (eventually_norm_pow_mul_lt (l := l) (‖(l : ℚ_[l])‖ ^ j) e).exists
  refine ⟨j₀, fun i => ?_⟩
  haveI : NeZero (M * l ^ i) := ⟨mul_ne_zero M0.ne' (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have st : ∀ γ ∈ Subgroup.closure {γ ∈ D.level2 (M * l ^ j) | ∀ y ∈ B, act2 γ y ∈ B}, ∀ y ∈ orbitSet (D.level2 (M * l ^ i)) B,
      act2 γ y ∈ orbitSet (D.level2 (M * l ^ i)) B := fun γ a => by
    induction a using Subgroup.closure_induction with
    | mem γ a =>
      rintro _ ⟨δ, u, y, m, rfl⟩
      exact ⟨_, conj_mem_principal a.1 u, _, a.2 y m, by rw [← arithmeticAction_mul_apply, ← arithmeticAction_mul_apply, inv_mul_cancel_right]⟩
    | one => exact fun y m => by rwa [arithmeticAction_one_apply]
    | mul γ δ _ _ p q => exact fun y m => by rw [arithmeticAction_mul_apply]; exact p _ (q y m)
    | inv γ a p =>
      obtain ⟨r, hrZeroCond, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
        (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom γ))
      rw [← map_pow, ← map_one (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom)] at hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hrZeroCond.ne'
      intro y m
      rw [show γ⁻¹ = (γ ^ (r + 1))⁻¹ * γ ^ r by group, arithmeticAction_mul_apply]
      refine action_mem_orbit (inv_mem (mem_congruence_of_congr (pow_mem (le a) _) (LinearGroup.congr_iff_reduce_eq2.2 (congrArg Units.val hr)))) ?_
      clear hr hrZeroCond
      induction r with
      | zero => rwa [pow_zero, arithmeticAction_one_apply]
      | succ r ih => rw [pow_succ', arithmeticAction_mul_apply]; exact p _ ih
  rintro _ ⟨δ, u, y, m, rfl⟩
  obtain ⟨γ, a, d⟩ := H (ratMatrixCastHom ℚ_[l] (castMap2 δ)) ⟨(δ.isUnit.map (height_mul2 _)).map _, isAut_map_ringHom _ (basisChange_of_mem_congruence u).2.2.1⟩ ((norm_lt_iff_entries e).1
    ((padic_norm_bounds_of_congruence u).1.trans_lt (by rwa [pow_add, mul_comm]))) _ (pow_pos (hrZeroCond (l := l)) i)
  rw [← inv_mul_cancel_right δ γ, arithmeticAction_mul_apply]
  refine action_mem_orbit ((mul_inv_mem_iff_congr (mem_level_one3 u) (mem_level_one3 (le a))).2 (LinearGroup.sameValueAt_symm fun p q => ?_)) (st γ a y (mem_orbit_self2 m))
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.isCoprime_iff_coprime.2 c).pow_right.mul_dvd (LinearGroup.sameValueAt_trans (LinearGroup.sameValueAt_of_dvd (dvd_mul_right _ _) (congr_one_of_mem_congruence (le a)))
    (LinearGroup.sameValueAt_symm (LinearGroup.sameValueAt_of_dvd (dvd_mul_right _ _) (congr_one_of_mem_congruence u))) p q) (coordWeight (le_of_eq_of_le (congrArg norm ((Int.cast_sub _ _).trans
      (congrArg₂ _ (Rat.cast_intCast _).symm (Rat.cast_intCast _).symm))) (d p q).le))
end

variable (cn : ProjectiveThetaImageInvariance) (c : ThetaCoordinateChange D)
include c
theorem closed_preimage_of_sizeBound (a : hasFamilySizeWithAdvice D g) (h : Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W) : Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions {x ∈ D.X | g *ᵥ x ∈ W} :=
  closed_iff.2 ⟨fun _ m => m.1, fun y m n => let ⟨_, p, q, r⟩ := (closed_iff.1 h).2 _ (a.2 y m) fun z => n ⟨m, z⟩
    ⟨_, growth_function_comp_automorphism cayley_param_bijection lie_domain_chart_structure c a p, fun x u => q _ u.2, r⟩⟩
theorem mulVec_mem_closure_of_image {T' : Set (Vec2 D.n ℝ)} (a : hasFamilySizeWithAdvice D g) (h : ∀ y ∈ T, g *ᵥ y ∈ extended_group_law_consequences T') (m : y ∈ extended_group_law_consequences T) : g *ᵥ y ∈ extended_group_law_consequences T' :=
  ⟨a.2 y m.1, fun f p => m.2 _ ⟨growth_function_comp_automorphism cayley_param_bijection lie_domain_chart_structure c a p.1, fun x u => (h x u).2 f p⟩⟩
include cn
theorem closure_orbit_invariantClosed (h : B ⊆ D.X) : approxClosure D N (extended_group_law_consequences (orbitSet (D.level2 N) B)) := ⟨⟨_, fun _ a => a.1, rfl⟩, Set.Subset.antisymm (by
  rintro _ ⟨γ, u, y, m, rfl⟩
  exact mulVec_mem_closure_of_image c (realAut_of_intAut cn u) (fun x v => mem_closure_of_mem (action_mem_domain2 u (orbit_subset_domain h v)) (action_mem_orbit u v)) m) fun _ => mem_orbit_self2⟩
theorem leaf_closed (overflow_le_bucket_capacity : F.SpecialLieStructure) (h : D.TorsionMatrixCompatibility U y) : Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions (D.subspaceSlice U y) := closed_iff.2 ⟨fun _ m => m.1, fun x m n => by
  have e := (overflow_le_bucket_capacity D U y h).2.2.2.2.2.1
  obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem (mt (e x m).2 n)
  refine ⟨fun x => φ (D.co y x), ?_, fun x u => q ((e x u.1).1 u), p⟩
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.Lattice5.exists_inverse_pair_moving_base h.1
  obtain ⟨C, _, rowSchedule, -⟩ := (cn D).2.2.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : Vec2 D.n ℂ →L[ℂ] ℂ, ∀ v, μ v = φ (a.map ofReal *ᵥ v) :=
    ⟨(φ ∘ₗ (a.map ofReal).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  exact EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn (growth_function_comp_automorphism cayley_param_bijection lie_domain_chart_structure c r' (f := fun x => μ (D.co D.y₀ x)) ⟨⟨μ, μ.differentiableOn, fun _ _ => rfl⟩,
    ‖μ‖ * C, 0, fun x m => by rw [pow_zero, mul_one]; exact μ.le_opNorm_of_le (rowSchedule x m).2.2.2.2⟩) fun x m => by
      beta_reduce
      rw [hμ, ← heightSubmodule.Q.coord_mulVec r.1, mulVec_mulVec x, u, one_mulVec]⟩
theorem exists_level_element_moving_into (hPos13 : 0 < N') (ir : D.IsAnalyticallyIrreducible B) (m : b ∈ B) (hSubset35 : B ⊆ D.X) (a : hasFamilySizeWithAdvice D g) (cl : approxClosure D N' W)
    (h : ∀ x ∈ B, g *ᵥ x ∈ extended_group_law_consequences (orbitSet (D.level2 N) W)) : ∃ γ ∈ D.level2 N, ∀ x ∈ B, act2 γ (g *ᵥ x) ∈ W := by
  obtain ⟨Q, _, r, r1, r2, -⟩ := exists_finite_coset_representatives3 hPos13 le_rfl (le_refl (D.level2 N))
  have a' := ((cn D).2.1 g a).1
  obtain ⟨_, ⟨q, rfl⟩, s⟩ := exists_closed_superset_of_irreducible ir m hSubset35 (Set.finite_range fun q => {x ∈ D.X | g *ᵥ x ∈ {x ∈ D.X | hgZero2 ℝ (r q) *ᵥ x ∈ W}})
    (Set.forall_mem_range.2 fun q => closed_preimage_of_sizeBound c a (closed_preimage_of_sizeBound c (realAut_of_intAut cn (r1 q)) cl.1)) fun f p z x u => by
      have := (h x u).2 _ ⟨growth_function_comp_automorphism cayley_param_bijection lie_domain_chart_structure c a' p, fun y v => z _ (by
        have hS := orbit_subset_domain (closed_iff.1 cl.1).1 v
        obtain ⟨δ, d, w, hMemSet2, rfl⟩ := v
        obtain ⟨q, e⟩ := r2 _ (inv_mem d)
        refine ⟨_, ⟨q, rfl⟩, a'.2 _ hS, ?_⟩
        rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]
        exact ⟨hS, cl.2.le ⟨_, inv_mem e, w, hMemSet2, (arithmeticAction_mul_apply _ _ _).symm.trans (congrArg (act2 · w) (by group))⟩⟩)⟩
      beta_reduce at this
      rwa [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec] at this
  exact ⟨r q, r1 q, fun x u => (s u).2.2⟩
omit c

theorem boundedStepPoints (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hDistLe6 : ThetaBaseExistence) (algRoot : CharacterizationStatement) (al : ThetaAlgebraicityFromTorsion) (hInput30 : PrimeFiltrationFamily) (hReductionInput7 : H.SubvarietyAssembly.SubvarietyIrreducibleCore) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties)
    (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (ta : KernelSquareTorsionApproximation) (bu : TraceBoundedMonoidBounded) (id : LatticeIndexBound) : BoundedLevelDescent := by
  intro D l _ M ε s hCubeMul cp d pl y j W ge firstCost my hW3
  obtain ⟨c, -⟩ := ch D
  have M0 : 0 < M := by omega
  have hPos13 : ∀ i, 0 < M * l ^ i := fun i => mul_pos M0 (pow_pos (Fact.out : l.Prime).pos i)
  have hDvd := d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))
  obtain ⟨_, θ, 𝒯, hB⟩ := hDistLe6 D _ (hPos13 _) hDvd
  obtain ⟨K, G⟩ := exists_graded_framework hB
  have algRoot := algRoot D _ _ θ 𝒯 (hPos13 _) hDvd hB
  have hW2 := invariantClosed_of_closed_homogeneous firstCost.1
  have hMem := (closed_iff.1 hW2.1).1
  have up : ∀ Y, Siegel2.F.Closed2 D.X (coordForm θ) Y → Siegel2.F.Closed2 D.X {f | ∃ k, D.IsAutomorphicForm (M * l ^ (j + 1)) k f} Y := fun Y =>
    Exists.imp fun T => And.imp_left fun a f m => by
      obtain ⟨k, P, p, -, rfl⟩ := a m
      exact ⟨_, doubleCoverPoly G.inducedMap G.hFinMod.2.2 p⟩
  have hW : Siegel2.F.Subvariety2 D.X (coordForm θ) W := ⟨(algRoot W).2 hW2, firstCost.2.1, fun Y Z p q => firstCost.2.2 Y Z (up Y p) (up Z q)⟩
  have hSep : ∀ h ∈ coordForm θ, (∃ y ∈ W, h y ≠ 0) → ∀ Z, Siegel2.F.Closed2 D.X (coordForm θ) Z → (∀ y ∈ W, h y ≠ 0 → y ∈ Z) → W ⊆ Z :=
    fun h p ⟨y, q, r⟩ Z u v => (hW.2.2 Z {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} u ⟨_, Set.singleton_subset_iff.2 p, rfl⟩
      fun x m => (ne_or_eq (h x) 0).imp (v x m) fun k => ⟨hMem m, fun f e => e ▸ k⟩).resolve_right fun k => r ((k q).2 h rfl)
  have om : ∀ {B T : Set (Vec2 D.n ℝ)} {N}, B ⊆ T → orbitSet (D.level2 N) B ⊆ orbitSet (D.level2 N) T := fun e x ⟨γ, p, y, q, r⟩ => ⟨γ, p, y, e q, r⟩
  have step : ∀ B b, D.IsAnalyticallyIrreducible B → b ∈ B → B ⊆ W → ∀ α : SquareMatrix D.n ℚ, (∃ j' W', IsIrreducibleClosed D (M * l ^ (j + 1 + j')) W' ∧
      orbitSet (D.level2 (M * l ^ (j + 1))) W' = W ∧ modularAction D α '' W' ⊆ W) → ∃ γ ∈ D.level2 (M * l ^ (j + 1)), ∀ x ∈ B, modularAction D (α * castMap2 γ) x ∈ W :=
    fun B b ir m le α ⟨j', W', p, q, r⟩ => (exists_level_element_moving_into cn c (hPos13 _) ir m (le.trans hMem) (isGood_realMatrix_of_rational basisChange_one) (invariantClosed_of_closed_homogeneous p.1) fun x u =>
      Set.mem_of_eq_of_mem (modularAction_one2 x) (mem_closure_of_mem (hMem (le u)) (q.ge (le u)))).imp fun γ e => ⟨e.1, fun x u =>
        r ⟨_, e.2 x u, by rw [action_mul4, actOn_intCast_eq_arithmeticAction, show realMatrix 1 *ᵥ x = x from modularAction_one2 x]⟩⟩
  obtain ⟨B, h, U, hScaledLe, hTagCap, hFirstCard, hConstructCost, ir, hFirstBound, Γ, -, 𝓡, st, curveParamPoint, doubleD⟩ := hReductionInput7 D _ _ θ 𝒯 (hPos13 _) hDvd hB W hW
  obtain ⟨-, -, b, hB2, -⟩ := hConstructCost _ hFirstCard.choose_spec.1 hFirstCard.choose_spec.2
  obtain ⟨t, sub, lc⟩ := hFirstBound b hB2
  have hSubset35 := hScaledLe.trans hMem
  have least : ∀ U' y', B ⊆ D.subspaceSlice U' y' → D.subspaceSlice U b ⊆ D.subspaceSlice U' y' := fun U' y' le x m => ⟨m.1, by_contra fun n => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨z, u, e⟩ := H.SubvarietyAssembly.exists_exp_ad_eq energyBounds t.1 m
    have := doubleD (fun x => (φ (x - y') : ℝ)) (Set.mem_of_eq_of_mem (funext fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ]; simp [permutationTags]) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (sub_mem (curveParamPoint i)
      (𝓡.algebraMap_mem (y' i))) (𝓡.algebraMap_mem (φ fun j => if i = j then 1 else 0 : ℝ)))) b
      (fun γ v => ofReal_eq_zero.2 (q (le (st γ v b hB2)).2)) b hB2 z u 1 (one_mem _)
    rw [arithmeticAction_one_apply, ← e] at this
    exact p (ofReal_eq_zero.1 this)⟩
  have one : ∀ α U' y', D.EquivariantBasisChanges D α → D.TorsionMatrixCompatibility U' y' → (∀ x ∈ B, modularAction D α x ∈ orbitSet (D.level2 (M * l ^ (j + 1))) (D.subspaceSlice U' y')) →
      ∃ γ ∈ D.level2 (M * l ^ (j + 1)), D.subspaceSlice U b ⊆ modularAction D (castMap2 γ * α)⁻¹ '' D.subspaceSlice U' y' ∧ U ≤ U'.map (castMap2 γ * α)⁻¹.mulVecLin :=
    fun α U' y' i n e => by
    obtain ⟨_, ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩, le⟩ := exists_closed_superset_of_irreducible ir hB2 hSubset35 ((((fieldInput2 D U' y' n).1 _ Set.inter_subset_right
      ((isCompact_closedBall (modularAction D α b) 1).inter_right (cayley_param_bijection _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y =>
        ∃ γ ∈ D.level2 (M * l ^ (j + 1)), Y = act2 γ '' D.subspaceSlice U' y')).image fun Y => {x ∈ D.X | realMatrix α *ᵥ x ∈ Y}) (by
      rintro _ ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩
      obtain ⟨_, p, q⟩ := slotDegree u n
      exact closed_preimage_of_sizeBound c (isGood_realMatrix_of_rational i) (q ▸ leaf_closed cn c overflow_le_bucket_capacity p)) fun f p z => lc f p.1 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((continuous_const.matrix_mulVec continuous_id :
        Continuous (modularAction D α)).continuousAt.preimage_mem_nhds (closedBall_mem_nhds (modularAction D α b) one_pos))] with x p q
      obtain ⟨γ, u, w, hMemSet2, r⟩ := e x p
      exact z x ⟨_, ⟨_, ⟨⟨⟨γ, (((canonical_heights_holds3 D _).1 γ).1 u).1, rfl⟩, _, ⟨w, hMemSet2, r.symm⟩, q, mapsTo2 i (hSubset35 p)⟩, γ, u, rfl⟩, rfl⟩,
        hSubset35 p, w, hMemSet2, r.symm⟩)
    have i' := basisChange_mul (basisChange_of_mem_congruence (inv_mem u)) i
    obtain ⟨p, q, -⟩ := lie_domain_transport_by_isomorphism2 D D _ U' y' (basisChange_inv i') n
    have k := least _ _ fun x v => q.le (let ⟨w, hMemSet2, r⟩ := (le v).2; ⟨w, hMemSet2, show modularAction D _ w = x by
      rw [← arithmetic_action_inv_apply2 γ w, r, ← actOn_intCast_eq_arithmeticAction, show realMatrix α *ᵥ x = modularAction D α x from rfl, ← action_mul4, ← action_mul4, mul_assoc,
        nonsing_inv_mul _ (isUnit_det_of_basisChange i'), modularAction_one2]⟩)
    exact ⟨γ⁻¹, inv_mem u, k.trans q.ge, ((minLie D U b).2 t).2.2 _ _ p k⟩
  by_cases top : U = ⊤
  · obtain ⟨B₁, h₁, U₁, c1, c2, hThirdSpec, hFourthSpec, hBlockAux, hAuxBound, hAuxSpec⟩ := hInput30 D _ _ θ 𝒯 (hPos13 _) hDvd hB W hW
    obtain ⟨-, -, b₁, m₁, -⟩ := hFourthSpec _ hThirdSpec.choose_spec.1 hThirdSpec.choose_spec.2
    obtain ⟨γ, u, -, le⟩ := one 1 U₁ b₁ basisChange_one (hAuxBound _ m₁).1.1 fun x v => Set.mem_of_eq_of_mem (modularAction_one2 x) (hSep _ c2 hThirdSpec _
      (al D _ _ θ 𝒯 (hPos13 _) hDvd hB _ _ (hAuxBound _ m₁).1.1).1.1 (fun y p q => om (hAuxBound _ m₁).2 (hFourthSpec y p q)) (hScaledLe v))
    obtain rfl := (map_eq_bot_or_top_of_equivariant (basisChange_inv (basisChange_mul (basisChange_of_mem_congruence u) basisChange_one))).2 (top_unique (top.ge.trans le))
    obtain ⟨j₀, dp⟩ := exists_level_orbit_containment (B := B₁) cp M0 hDvd fun x => by
      obtain ⟨m, a, γ, p, e⟩ := hAuxSpec x trivial
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, p i, rfl⟩)
    have x1 := c1.trans hMem
    have cl := closure_orbit_invariantClosed cn c (N := M * l ^ (j + 1 + j₀)) x1
    have s1 : ∀ x ∈ B₁, x ∈ extended_group_law_consequences (orbitSet (D.level2 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => mem_closure_of_mem (x1 v) (mem_orbit_self2 v)
    refine boundedStepSet_of_doubleCoset_reps (boundedStepSet_of_proper_closed rowSchedule ta bu id s M0 cp (hDvd.trans (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_add_right _ _)))) cl
      ⟨_, s1 _ m₁⟩ fun e => hW3 (hMem.antisymm (e.ge.trans (closure_subset_of_closed hW2.1 ((dp _).trans ((om c1).trans hW2.2.le)))))) fun α m => ?_
    obtain ⟨γ, u, e⟩ := step B₁ b₁ hBlockAux m₁ c1 α m.2
    obtain ⟨γ', u', e'⟩ := exists_level_element_moving_into cn c (hPos13 _) hBlockAux m₁ x1 (isGood_realMatrix_of_rational (basisChange_mul (equivariant_of_mem_uniform m.1.1) (basisChange_of_mem_congruence u))) cl fun x v => hSep _ c2 hThirdSpec _
      ((algRoot _).2 (closure_orbit_invariantClosed cn c (closed_iff.1 cl.1).1)) (fun y p q => mem_closure_of_mem (hMem p) (om s1 (hFourthSpec y p q))) (e x v)
    have un := doubleCoset_mem_uniformResidues u' u m.1.1
    replace e' : ∀ x ∈ B₁, modularAction D (castMap2 γ' * α * castMap2 γ) x ∈ extended_group_law_consequences (orbitSet (D.level2 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => by
      rw [mul_assoc, action_mul4, actOn_intCast_eq_arithmeticAction]; exact e' x v
    refine ⟨γ', γ, un, Set.image_subset_iff.2 fun x v => mulVec_mem_closure_of_image c (isGood_realMatrix_of_rational (equivariant_of_mem_uniform un)) (fun y p => ?_) v⟩
    generalize castMap2 γ' * α * castMap2 γ = β at un e'
    obtain ⟨i, hi⟩ := (eventually_norm_pow_mul_lt (l := l) (‖ratMatrixCastHom ℚ_[l] β‖ * ‖ratMatrixCastHom ℚ_[l] β⁻¹‖) (pow_pos (hrZeroCond (l := l)) (j + 1 + j₀))).exists
    obtain ⟨δ, o, w, hMemSet2, rfl⟩ := dp i p
    have uβ := isUnit_det_of_basisChange (equivariant_of_mem_uniform un)
    obtain ⟨δ', o', e1⟩ := exists_principal_of_norm_sub_one_le cp (mul_mem_uniform2 (mul_mem_uniform2 un (show castMap2 δ ∈ UniformResiduesBelowDepth D l M from intCast_mem_residues_of_congruence (Fact.out : l.Prime).pos
        (LinearGroup.roundedWeight_le_scaled (dvd_mul_right _ _) o))) (inv_mem_uniform2 un)) (j := j + 1 + j₀) (by
      rw [show ratMatrixCastHom ℚ_[l] (β * castMap2 δ * β⁻¹) - 1 = ratMatrixCastHom ℚ_[l] β * ((ratMatrixCastHom ℚ_[l] (castMap2 δ) - 1) * ratMatrixCastHom ℚ_[l] β⁻¹) by
        rw [sub_mul, mul_sub, one_mul, ← map_mul _ β β⁻¹, mul_nonsing_inv _ uβ, map_one, map_mul, map_mul, mul_assoc]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (padic_norm_bounds_of_congruence o).1 (norm_nonneg _))) (norm_nonneg _)).trans ((mul_left_comm _ _ _).trans_le hi.le)))
    exact cl.2.le ⟨δ', o', _, e' w hMemSet2, show modularAction D β _ = _ by
      rw [← actOn_intCast_eq_arithmeticAction, ← actOn_intCast_eq_arithmeticAction, ← action_mul4, ← action_mul4, e1, nonsing_inv_mul_cancel_right _ _ uβ]⟩
  have hCastVal := hSep _ hTagCap hFirstCard _ (al D _ _ θ 𝒯 (hPos13 _) hDvd hB _ _ t.1).1.1 fun y p q => om sub (hConstructCost y p q)
  obtain ⟨γ₀, u₀, y₀, m₀, rfl⟩ := hCastVal my
  replace ge := generalPosition_of_action pl u₀ m₀.1 ge
  have key : ∀ α ∈ boundedTwistedSet D M ε, (∃ j' W', IsIrreducibleClosed D (M * l ^ (j + 1 + j')) W' ∧ orbitSet (D.level2 (M * l ^ (j + 1))) W' = W ∧
      modularAction D α '' W' ⊆ W) → ∃ γ' γ, castMap2 γ' * α * castMap2 γ ∈ boundedTwistedSet D M ε ∧ modularAction D (castMap2 γ' * α * castMap2 γ) y₀ ∈ D.subspaceSlice U b ∧
        U.map (castMap2 γ' * α * castMap2 γ).mulVecLin = U := fun α m a => by
    obtain ⟨γ, u, e⟩ := step B b ir hB2 hScaledLe α a
    obtain ⟨γ', u', p, q⟩ := one _ U b (basisChange_mul (equivariant_of_mem_uniform m.1) (basisChange_of_mem_congruence u)) t.1 fun x v => hCastVal (e x v)
    have i := equivariant_of_mem_uniform (doubleCoset_mem_uniformResidues u' u m.1)
    rw [← mul_assoc] at p q
    obtain ⟨w, hMemSet2, e⟩ := p m₀
    exact ⟨γ', γ, doubleCoset_mem_of_rankDistance pl u' u m, by rwa [← e, ← action_mul4, mul_nonsing_inv _ (isUnit_det_of_basisChange i), modularAction_one2],
      (congrArg _ (Submodule.eq_of_le_of_finrank_le q (Submodule.finrank_map_le _ _))).trans (map_inv_map_cancel i U).1⟩
  by_cases bot : U = ⊥
  · have e : ∀ x ∈ D.subspaceSlice U b, x = b := fun x v => sub_eq_zero.1 ((L.realSpan_le_iff (W := ⊥)).2 (fun a p => by
      rw [show a = 0 from bot.le p]; exact funext fun _ => Rat.cast_zero) v.2)
    exact boundedStepSet_of_doubleCoset_reps ge.2.1 fun α m => (key α m.1 m.2).imp fun _ => Exists.imp fun _ a => ⟨a.1, (e _ a.2.1).trans (e _ m₀).symm⟩
  · exact boundedStepSet_of_doubleCoset_reps (ge.2.2 U (((minLie D U b).2 t).1 _ m₀) bot top) fun α m => (key α m.1 m.2).imp fun _ =>
      Exists.imp fun _ a => ⟨a.1, a.2.2⟩

end PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
