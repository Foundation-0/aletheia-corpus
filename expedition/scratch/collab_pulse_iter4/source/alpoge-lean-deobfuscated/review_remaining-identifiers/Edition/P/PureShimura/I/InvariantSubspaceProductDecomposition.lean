/- Reading edition
Splits invariant subspaces of rational Lie data into complementary pieces, extracts
finitely many surjective quotient morphisms detecting the adjoint action, and builds
product data from finitely many factors.
-/

import P.PureShimura.R.RationalLieLatticeTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Top.U
open Matrix Module PureShimura2.L
variable {n m : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {D F : Datum2} {U W : RationalSubspace D.n}

theorem Condition.of_dist_le2 (i : Vec2 m ℚ →ₗ[ℚ] Vec2 n ℚ) (p : Vec2 n ℚ →ₗ[ℚ] Vec2 m ℚ) (a : ∀ x, p (i x) = x)
    (b : ∀ x y, ad L ℚ (i x) *ᵥ y = i (ad L' ℚ x *ᵥ p y)) (c : ∀ x y, p (ad L ℚ x *ᵥ y) = ad L' ℚ (p x) *ᵥ p y) :
    Condition L L' (LinearMap.toMatrix' i) (LinearMap.toMatrix' p) := by
  refine ⟨ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, a, b, c, one_mulVec]
theorem Condition.hom {ι π} (s : Condition D.L F.L ι π) (e : realMatrix π *ᵥ D.y₀ = F.y₀) : D.Hom F π := ⟨s.consequence_of_common_and_shared, fun y a => by
  have := map_mem_hermitianDomain (fun _ => (s.splitting_map ℝ).point2) a
  rwa [show hqMem3 ℝ π *ᵥ D.y₀ = F.y₀ from e] at this⟩

variable (D) in
def SupportingConsequences (U : RationalSubspace D.n) : Prop := ∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem SupportingConsequences.torsion_bound_of_projection_inputs (h : SupportingConsequences D U) : ∃ W, SupportingConsequences D W ∧ IsCompl U W := by
  have o : ∀ x, x ∈ (toBilin' (killingMatrix2 D.L ℚ)).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := fun x =>
    forall₂_congr fun u _ => by rw [← toBilin'_apply']
  refine ⟨(toBilin' (killingMatrix2 D.L ℚ)).orthogonal U, fun x y a => (o _).2 fun u b => ?_,
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y a => ?_).2 (Submodule.disjoint_def.2 fun x a b => ?_)⟩
  · exact neg_eq_zero.1 ((killing_ad_mulVec_left x u y).symm.trans ((o y).1 a _ (h x u b)))
  · rwa [toBilin'_apply', killing_symm, ← toBilin'_apply'] at a
  · by_contra z
    have i := bracket_mem_of_generators (L := D.L) (U := ⊤) (V := U) (W := project2 U) (fun x _ y a => cast_mem_realSpan (h x y a)) D.y₀ mem_realSpan_top
    have t : twistMatrix D.L D.y₀ *ᵥ countable_algebraicClosure_rat x ∈ project2 U := by
      rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem (cast_mem_realSpan a) (Submodule.smul_mem _ _ (i _ (i _ (cast_mem_realSpan a))))
    have k := realSpan_le_iff (W := LinearMap.ker (toBilin' (killingMatrix2 D.L ℝ) (countable_algebraicClosure_rat x))).2 (fun u c => by
      have : (((u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x : ℚ)) : ℝ) = 0 := by rw [(o x).1 b u c, Rat.cast_zero]
      rw [LinearMap.mem_ker, toBilin'_apply', killing_symm, ← this]
      simp [killingMatrix2, countable_algebraicClosure_rat, dotProduct, mulVec]) t
    have := D.mem.2.dotProduct_mulVec_pos (x := countable_algebraicClosure_rat x) fun e => z (funext fun i => Rat.cast_eq_zero.1 (congrFun e i))
    rw [LinearMap.mem_ker, toBilin'_apply', mulVec_mulVec] at k
    rw [star_trivial, neg_mulVec, dotProduct_neg] at this
    exact this.ne' (neg_eq_zero.2 k)
theorem SupportingConsequences.chartData2 (h : SupportingConsequences D U) (h' : SupportingConsequences D W) (c : IsCompl U W) : ∃ (F : Datum2) (ι : Matrix (Fin D.n) (Fin F.n) ℚ), ∃ π,
    Condition D.L F.L ι π ∧ realMatrix π *ᵥ D.y₀ = F.y₀ ∧ F.n = finrank ℚ U ∧ (∀ x ∈ U, ι *ᵥ π *ᵥ x = x) ∧ (∀ x ∈ W, π *ᵥ x = 0) ∧
      ∀ x, ι *ᵥ x ∈ U := by
  obtain ⟨L', e, he⟩ := exists_lieLattice_of_bracket (V := U) (LinearMap.mk₂ ℚ (fun x y : U => ⟨ad D.L ℚ x *ᵥ y, h _ _ y.2⟩)
    (fun x y z => Subtype.ext (by simp [ad_add, add_mulVec])) (fun x y z => Subtype.ext (by simp [ad_smul, smul_mulVec]))
    (fun x y z => Subtype.ext (by simp [mulVec_add])) fun x y z => Subtype.ext (by simp [mulVec_smul]))
    (fun x y => Subtype.ext (ad_mul_vec_antisymm _ _)) fun x y z => Subtype.ext (sub_eq_of_eq_add (base_scale_input _ _ _))
  let q := U.projectionOnto W c
  have hProjectionFixesU : ∀ x : U, q x = x := Submodule.projectionOnto_apply_left c
  have hProjectionKillsW : ∀ x ∈ W, q x = 0 := fun x a => Submodule.projectionOnto_apply_right c ⟨x, a⟩
  have d : ∀ x, ∃ u : U, ∃ w ∈ W, u + w = x := fun x =>
    let ⟨u, a, w, b, e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    ⟨⟨u, a⟩, w, b, e⟩
  have z : ∀ u : U, ∀ y, ad D.L ℚ u *ᵥ y = ad D.L ℚ u *ᵥ q y := fun u y => by
    obtain ⟨v, w, a, rfl⟩ := d y
    rw [map_add, hProjectionFixesU, hProjectionKillsW w a, add_zero, mulVec_add, Submodule.disjoint_def.1 c.disjoint _
      (by rw [ad_mul_vec_antisymm]; exact neg_mem (h _ _ u.2)) (h' u w a), add_zero]
  have s : Condition D.L L' _ _ := Condition.of_dist_le2 (U.subtype ∘ₗ e.symm.toLinearMap) (e.toLinearMap ∘ₗ q) (fun x => by simp [hProjectionFixesU]) (fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [← he, ← z]) fun x y => by
      obtain ⟨u, w, a, rfl⟩ := d x
      have : q (ad D.L ℚ w *ᵥ y) = 0 := hProjectionKillsW _ (by rw [ad_mul_vec_antisymm]; exact neg_mem (h' _ _ a))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, map_add q, hProjectionFixesU, hProjectionKillsW w a, add_zero, ad_add, add_mulVec, this]
      rw [z]
      exact congrArg e (hProjectionFixesU ⟨_, h _ _ (q y).2⟩)
  refine ⟨⟨_, L', _, (s.splitting_map ℝ).point2 D.mem⟩, _, _, s, rfl, rfl, fun x a => ?_, fun x a => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp [hProjectionFixesU ⟨x, a⟩]
  · simp [hProjectionKillsW x a]
  · exact (e.symm x).2

theorem eq_zero_of_basepoint_eq_zero (hc : Lie.Comparison2) (h : D.y₀ = 0) {y} (a : y ∈ D.X) : y = 0 := by
  obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y a
  rw [h, mulVec_zero]
theorem exists_finite_irreducible_quotients (hc : Lie.Comparison2) (N : ℕ) : ∀ D : Datum2, D.n = N → ∃ S : Set (Σ F : Datum2, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
    (∀ p ∈ S, Lie.IsIrreducibleRational p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
    ∀ x, (∀ p ∈ S, p.2 *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0 := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro D rfl
  by_cases z : D.y₀ = 0
  · exact ⟨∅, Set.finite_empty, fun _ a => a.elim, fun x _ y a => by rw [eq_zero_of_basepoint_eq_zero hc z a, ad_zero, zero_mulVec]⟩
  by_cases s : Lie.IsIrreducibleRational D.L
  · refine ⟨{⟨D, 1⟩}, Set.finite_singleton _, ?_, fun x a y _ => ?_⟩
    · rintro _ rfl
      exact ⟨s, z, ⟨by simp, fun y a => by rwa [show (1 : SquareMatrix D.n ℚ).map _ = _ from realMatrix_one, one_mulVec]⟩, fun x => ⟨x, one_mulVec x⟩⟩
    · rw [← one_mulVec x, a _ rfl, show countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  have p : 0 < D.n := Nat.pos_of_ne_zero fun e => z (funext fun i => (Fin.cast e i).elim0)
  obtain ⟨U, hU⟩ := not_forall.1 fun a => s ⟨p, a⟩
  obtain ⟨i : SupportingConsequences D U, hU⟩ := Classical.not_imp.1 hU
  obtain ⟨W, i', c⟩ := i.torsion_bound_of_projection_inputs
  have key : ∀ U W, SupportingConsequences D U → SupportingConsequences D W → IsCompl U W → U ≠ ⊤ → ∃ S : Set (Σ F : Datum2, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
      (∀ p ∈ S, Lie.IsIrreducibleRational p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
      ∀ u ∈ U, ∀ w ∈ W, (∀ p ∈ S, p.2 *ᵥ (u + w) = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u = 0 := fun U W i i' c t => by
    obtain ⟨F, ι, π, s, e, f, a, b, -⟩ := i.chartData2 i' c
    obtain ⟨S, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := ih F.n (f ▸ (Submodule.finrank_lt t).trans_eq (finrank_fin_fun ℚ)) F rfl
    refine ⟨(fun p => ⟨p.1, p.2 * π⟩) '' S, x1.image _, ?_, fun u hu w hw k y hy => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨theta_mem_projective_cone, y2, hYPowLe4, hPointwiseAux⟩ := scaled_C_zero_add_beta_le_C_zero_aux p hp
      refine ⟨theta_mem_projective_cone, y2, ⟨s.consequence_of_common_and_shared.mul hYPowLe4.1, fun y hy => ?_⟩, fun x => ?_⟩
      · change realMatrix (p.2 * π) *ᵥ y ∈ _
        rw [ratMatrixToReal_mul, ← mulVec_mulVec]
        exact hYPowLe4.2 _ ((s.hom e).2 y hy)
      · obtain ⟨v, rfl⟩ := hPointwiseAux x
        exact ⟨ι *ᵥ v, by rw [← mulVec_mulVec, s.stack]⟩
    · have := cubic_constant_bound_le_n (π *ᵥ u) (fun p hp => by
        have := k _ ⟨p, hp, rfl⟩
        rwa [← mulVec_mulVec, mulVec_add π, b w hw, add_zero] at this) _ ((s.hom e).2 y hy)
      have t : ad D.L ℝ y * realMatrix ι = realMatrix ι * ad F.L ℝ (realMatrix π *ᵥ y) := (s.splitting_map ℝ).arithmeticAction_inv_apply2 y
      rw [← a u hu, ← realMatrix_mulVec_cast, mulVec_mulVec, t, ← mulVec_mulVec]
      exact (congrArg _ this).trans (mulVec_zero _)
  obtain ⟨S, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := key U W i i' c (not_or.1 hU).2
  obtain ⟨S', theta_mem_projective_cone, y2, hYPowLe4⟩ := key W U i' i c.symm fun e => (not_or.1 hU).1 (eq_bot_of_isCompl_top (e ▸ c))
  refine ⟨S ∪ S', x1.union theta_mem_projective_cone, fun p a => a.elim (scaled_C_zero_add_beta_le_C_zero_aux p) (y2 p), fun x a y b => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [ratCast_add, mulVec_add, cubic_constant_bound_le_n u hu w hw (fun p k => a p (.inl k)) y b,
    hYPowLe4 w hw u hu (fun p k => add_comm u w ▸ a p (.inr k)) y b, add_zero]
theorem exists_scaled_trace_projection (hc : Lie.Comparison2) : boundedQuotientFamily := fun D => by
  obtain ⟨S, a, b, c⟩ := exists_finite_irreducible_quotients hc _ D rfl
  obtain ⟨m, f, -, rfl⟩ := a.fin_param
  refine ⟨m, fun j => (f j).1, fun j => (f j).2, fun j => ?_, fun x h => c x (Set.forall_mem_range.2 h)⟩
  obtain ⟨x, y, z, w⟩ := b _ ⟨j, rfl⟩
  exact ⟨x, y, z, by rw [Matrix.rank, LinearMap.range_eq_top (f := (f j).2.mulVecLin).2 w, finrank_top, finrank_fin_fun]⟩

structure IsDirectSumDecomposition (D : Datum2) (F : Fin m → Datum2) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ) :
    Prop where
  scaleChain : ∀ j, Condition D.L (F j).L (ι j) (π j)
  sum : ∑ j, ι j * π j = 1
  kernel_iff_of_simple_factors : ∀ i j, j ≠ i → π i * ι j = 0
  hyPos : ∀ j, realMatrix (π j) *ᵥ D.y₀ = (F j).y₀
section
variable {R : Type} [Field R] {k : Fin m → ℕ} {ι : ∀ j, Matrix (Fin n) (Fin (k j)) R} {π : ∀ j, Matrix (Fin (k j)) (Fin n) R}
theorem proj_sum_inj (a : ∀ j, π j * ι j = 1) (b : ∀ i j, j ≠ i → π i * ι j = 0) (y : ∀ j, Vec2 (k j) R) (i) :
    π i *ᵥ ∑ j, ι j *ᵥ y j = y i := by
  rw [mulVec_sum, Finset.sum_eq_single i (fun j _ d => by rw [mulVec_mulVec, b i j d, zero_mulVec]) (by simp),
    mulVec_mulVec, a, one_mulVec]
theorem sum_inj_proj (e : ∑ j, ι j * π j = 1) (y : Vec2 n R) : ∑ j, ι j *ᵥ π j *ᵥ y = y := by
  simp only [mulVec_mulVec, ← sum_mulVec, e, one_mulVec]
theorem vec_eq_of_projections_eq (e : ∑ j, ι j * π j = 1) {x y : Vec2 n R} (h : ∀ j, π j *ᵥ x = π j *ᵥ y) : x = y := by
  rw [← sum_inj_proj e x, ← sum_inj_proj e y]; simp only [h]
theorem matrix_eq_of_projections_eq (e : ∑ j, ι j * π j = 1) {c : ℕ} {x y : Matrix (Fin n) (Fin c) R} (h : ∀ j, π j * x = π j * y) : x = y :=
  ext_of_mulVec_single fun _ => vec_eq_of_projections_eq e fun j => by rw [mulVec_mulVec, h, mulVec_mulVec]
end
theorem exists_product_datum (F : Fin m → Datum2) : ∃ D ι π, IsDirectSumDecomposition D F ι π := by
  obtain ⟨L, e, he⟩ := exists_lieLattice_of_bracket (V := ∀ j, Vec2 (F j).n ℚ) (LinearMap.mk₂ ℚ (fun x y j => ad (F j).L ℚ (x j) *ᵥ y j)
    (fun x y z => funext fun j => by simp [ad_add, add_mulVec]) (fun x y z => funext fun j => by simp [ad_smul, smul_mulVec])
    (fun x y z => funext fun j => mulVec_add _ _ _) fun x y z => funext fun j => by simp [mulVec_smul])
    (fun x y => funext fun j => ad_mul_vec_antisymm _ _) fun x y z => funext fun j => sub_eq_of_eq_add (base_scale_input _ _ _)
  let ι := fun j => LinearMap.toMatrix' (e.toLinearMap ∘ₗ LinearMap.single ℚ (fun j => Vec2 (F j).n ℚ) j)
  let π := fun j => LinearMap.toMatrix' (LinearMap.proj (R := ℚ) (φ := fun j => Vec2 (F j).n ℚ) j ∘ₗ e.symm.toLinearMap)
  have s : ∀ j, Condition L (F j).L (ι j) (π j) := fun j => Condition.of_dist_le2 _ _ (fun x => by simp) (fun x y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine (he _ _).symm.trans (congrArg e (funext fun i => ?_))
    by_cases d : i = j
    · subst d; simp
    · simp [Pi.single_eq_of_ne d, ad_zero]) fun x y => by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [← he]
  have t : ∑ j, ι j * π j = 1 := ext_of_mulVec_single fun l => by
    obtain ⟨x, hx⟩ := e.surjective (Pi.single l 1)
    rw [← hx, one_mulVec, sum_mulVec]
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [← map_sum, Finset.univ_sum_single]
  have o : ∀ i j, j ≠ i → π i * ι j = 0 := fun i j d => ext_of_mulVec_single fun l => by
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    simp [Pi.single_eq_of_ne d.symm]
  have y := proj_sum_inj (fun j => ((s j).splitting_map ℝ).one) (fun i j d => by rw [← castMatrix_mul6, o i j d, ratCastMatrix_zero]) fun j => (F j).y₀
  exact ⟨⟨_, L, _, mem_periodPoints_of_projections (fun j => (s j).splitting_map ℝ) (by simp only [← castMatrix_mul6, ← ratCastMatrix_sum, t, castMatrix_one4]) fun j => (y j).symm ▸ (F j).mem⟩,
    ι, π, s, t, o, y⟩
end PureShimura2.Top.U
