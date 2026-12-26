/- Reading edition
Develops l-adic norm control for rational matrices in a congruence set, defines the
resulting bounded subgroup, norm balls and principal level subgroups, and proves
conjugation, covering and general-position stability properties.
-/

import P.PureShimura.S.StructuralHypothesesForZilberPink
import P.PureShimura.R.RegularElementsAndCongruenceSpans
import P.PureShimura.R.RationalMatrixActionsAndCongruence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.LAdicBoundedSubgroup
open Matrix PureShimura2.E PureShimura2.E.TorsionApproximation PureShimura2.Z.logT PureShimura2.L IsUltrametricDist
open Transfer4 (queryKey Lower2 Eqv)
open W (reindexRat isIrreducibleDatum)
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {M a b r j : ℕ} {ε : SquareMatrix D.n ℚ_[l]} {α β : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ}

omit [Fact l.Prime] in
theorem hNormHeight2 (sp : LinearGroup.BoundedSymplecticDiagonalization) (h : isIrreducibleDatum D) : SourceSlot D := fun x z => by
  obtain ⟨⟨U, c, e, t⟩, -⟩ := sp D
  obtain ⟨t1, t2, -⟩ := t _ (show D.y₀ ∈ D.X from mem_connectedComponentIn D.mem)
  rcases h.2 U fun x y m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [ad_mul_vec_antisymm, mulVec_add, show ad D.L ℚ y *ᵥ v = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 q y) m, add_zero]
    exact neg_mem (t1.1.2.1 y m u p) with rfl | rfl
  · exact (h.1 ((realSpan_le_iff (W := ⊥)).2 (fun v m => by rw [(Submodule.mem_bot ℚ).1 m]; ext; simp [countable_algebraicClosure_rat]) t2)).elim
  · exact (Submodule.disjoint_def.1 c.disjoint) x trivial ((e x).2 z)
theorem integerLogHeight : 0 < l := (Fact.out : l.Prime).pos
theorem one_lt_prime_real2 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem norm_le_one_of_mem_integer {n : ℕ} {A : SquareMatrix n ℚ} (h : A ∈ intMatrixSubring n) : ‖ratMatrixCastHom ℚ_[l] A‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (matrix_norm_le_iff zero_le_one).2 fun i j => by simpa using Padic.norm_int_le_one (A i j)
theorem int {n : ℕ} {A : SquareMatrix n ℚ} (h : Support2 (integersAwayFrom l) A) (c : ‖ratMatrixCastHom ℚ_[l] A‖ ≤ 1) : A ∈ intMatrixSubring n := by
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = A i j := fun i j => by
    obtain ⟨k, z, e⟩ := h i j
    obtain ⟨w, rfl⟩ := coordWeight (l := l) (z := z) (j := k) (by
      rw [← Rat.cast_intCast, ← e, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((matrix_norm_le_iff zero_le_one).1 c i j))
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (integerLogHeight (l := l)).ne')) (by rw [e]; push_cast; rfl)⟩
  choose z hz using this
  exact ⟨of z, Matrix.ext hz⟩
theorem norm_zpow_smul {n : ℕ} (A : SquareMatrix n ℚ) (k : ℤ) : ‖ratMatrixCastHom ℚ_[l] ((l : ℚ) ^ k • A)‖ = (l : ℝ) ^ (-k) * ‖ratMatrixCastHom ℚ_[l] A‖ := by
  rw [cast_matrix_smul, norm_smul, Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow]
theorem intMatrixCastLinearMap (k : ℤ) : (l : ℚ) ^ k ∈ integersAwayFrom l := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨0, l ^ m, by simp⟩, ⟨m, 1, by simp [(integerLogHeight (l := l)).ne']⟩]
theorem equivariant_of_mem_congruenceSet (h : α ∈ UniformResiduesBelowDepth D l M) : D.EquivariantBasisChanges D α := h.2.1.elim fun _ d => basisChange_of_unit_det d.2.1.isUnit h.1.1 h.1.2
theorem mul_mem_uniform (h : α ∈ UniformResiduesBelowDepth D l M) (h' : β ∈ UniformResiduesBelowDepth D l M) : α * β ∈ UniformResiduesBelowDepth D l M := by
  obtain ⟨γ, m, e⟩ := (modular_uniform_below_budget l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective Rat.cast_injective ((map_mul (ratMatrixCastHom ℚ_[l]) α β).trans e)]
theorem inv_mem_uniform (h : α ∈ UniformResiduesBelowDepth D l M) : α⁻¹ ∈ UniformResiduesBelowDepth D l M := by
  obtain ⟨-, α', B, i, p, q, s, e⟩ := (mem_congruence_iff2 integerLogHeight).1 h
  refine (mem_congruence_iff2 integerLogHeight).2 ⟨(basisChange_inv (equivariant_of_mem_congruenceSet h)).2.2, α, -(B * α'), ?_⟩
  rw [inv_eq_right_inv i]
  refine ⟨mul_eq_one_comm.1 i, q, p, fun i j => neg_mem (s.mul q i j), ?_⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem lower_iff_norm_le (h : α ∈ UniformResiduesBelowDepth D l M) : Lower2 (l ^ j) α ↔ ‖ratMatrixCastHom ℚ_[l] α‖ ≤ (l : ℝ) ^ j ∧ ‖ratMatrixCastHom ℚ_[l] α⁻¹‖ ≤ (l : ℝ) ^ j := by
  have k : ∀ α ∈ UniformResiduesBelowDepth D l M, (∃ A, queryKey A = ((l ^ j : ℕ) : ℚ) • α) ↔ ‖ratMatrixCastHom ℚ_[l] α‖ ≤ (l : ℝ) ^ j := fun α h => by
    obtain ⟨-, _, _, -, p, -⟩ := (mem_congruence_iff2 integerLogHeight).1 h
    rw [← inv_mul_le_one₀ (pow_pos (zero_lt_one.trans one_lt_prime_real2) j), ← zpow_natCast, ← _root_.zpow_neg, ← norm_zpow_smul, Nat.cast_pow, ← zpow_natCast]
    exact ⟨norm_le_one_of_mem_integer, int (p.smul (intMatrixCastLinearMap _))⟩
  exact ⟨fun ⟨_, _, A, B, p, q⟩ => ⟨(k _ h).1 ⟨A, p⟩, (k _ (inv_mem_uniform h)).1 ⟨B, q⟩⟩, fun ⟨p, q⟩ => let ⟨A, p⟩ := (k _ h).2 p
    let ⟨B, q⟩ := (k _ (inv_mem_uniform h)).2 q; ⟨pow_pos integerLogHeight _, (isUnit_det_of_basisChange (equivariant_of_mem_congruenceSet h)).ne_zero, A, B, p, q⟩⟩
theorem norm_sub_one_le_iff_mem_principal (c : M.Coprime l) (h : α ∈ UniformResiduesBelowDepth D l M) :
    ‖ratMatrixCastHom ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ∃ γ ∈ D.level2 (M * l ^ a), castMap2 γ = α := by
  have k : ∀ S, α = 1 + (M * l ^ a) • S → (‖ratMatrixCastHom ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ‖ratMatrixCastHom ℚ_[l] S‖ ≤ 1) := fun S e => by
    rw [e, map_add, map_one, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ, cast_matrix_smul, norm_smul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul, Padic.norm_p, inv_pow]
    exact mul_le_iff_le_one_right (inv_pos.2 (pow_pos (zero_lt_one.trans one_lt_prime_real2) a))
  refine ⟨fun p => ?_, fun ⟨γ, p, e⟩ => let ⟨S, s, t⟩ := exists_integral_of_congr_one (congr_one_of_mem_congruence p); (k S (e ▸ t)).2 (norm_le_one_of_mem_integer s)⟩
  obtain ⟨-, _, B, -, -, -, s, e⟩ := (mem_congruence_iff2 integerLogHeight).1 h
  replace e : α = 1 + (M * l ^ a) • (l : ℚ) ^ (-a : ℤ) • B := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [(integerLogHeight (l := l)).ne']
  exact exists_mem_congruence_eq_one_add_smul (equivariant_of_mem_congruenceSet h) (int (s.smul (intMatrixCastLinearMap _)) ((k _ e).1 p)) e
theorem coeffValLe_iff_norm_le {n : ℕ} {c : ℝ} {g : SquareMatrix n ℚ_[l]} (h : 0 ≤ c) : EntriesBounded2 c g ↔ ‖g‖ ≤ c := (matrix_norm_le_iff h).symm
theorem stabilizer_proj_eq_of_cond_indep (p : ∀ a, ε * ad D.L ℚ_[l] a = ad D.L ℚ_[l] a * ε) (h : ∀ ω ∈ W.boundedIntegralGeneratorData D, α * ω = ω * α) : ε * ratMatrixCastHom ℚ_[l] α = ratMatrixCastHom ℚ_[l] α * ε := by
  have u : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) A, (ε * ratMatrixCastHom ℚ_[l] A).map φ = ε.map φ * A ∧ (ratMatrixCastHom ℚ_[l] A * ε).map φ = A * ε.map φ := fun φ A =>
    ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (ε _ _), ← Rat.smul_def, mul_comm (φ _)],
      Matrix.ext fun i j => by simp [mul_apply, ← Rat.smul_def]⟩
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun (((u φ α).1.trans (h _ fun z => by rw [← (u φ _).1, ← (u φ _).2, ad_map_ringHom, p]).symm).trans (u φ α).2.symm) i) j
theorem mem_boundedSet_iff (p : Place2 D ε) : α ∈ boundedTwistedSet D M ε ↔ α ∈ UniformResiduesBelowDepth D l M ∧ ‖(1 - ε) * ratMatrixCastHom ℚ_[l] α‖ ≤ 1 ∧ ‖(1 - ε) * ratMatrixCastHom ℚ_[l] α⁻¹‖ ≤ 1 := by
  have e := (coeffValLe_iff_norm_le zero_le_one).1 p.2
  have k : ∀ g, EntriesBounded2 1 (ε + g) ↔ ‖g‖ ≤ 1 := fun g => (coeffValLe_iff_norm_le zero_le_one).trans ⟨fun h => neg_add_cancel_left ε g ▸
    (norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h), fun h => (norm_add_le_max _ _).trans (max_le e h)⟩
  exact and_congr_right fun _ => and_congr (k _) (k _)
theorem norm_one_sub_le_one (p : Place2 D ε) : ‖1 - ε‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le quintic_arith_bound (by rw [norm_neg]; exact (coeffValLe_iff_norm_le zero_le_one).1 p.2))
theorem principal_mem_boundedSet (p : Place2 D ε) {γ : IntGL D.n} (h : γ ∈ D.level2 M) : castMap2 γ ∈ boundedTwistedSet D M ε := (mem_boundedSet_iff p).2 ⟨intCast_mem_residues_of_congruence integerLogHeight h,
  (norm_mul_le _ _).trans (mul_le_one₀ (norm_one_sub_le_one p) (norm_nonneg _) (norm_le_one_of_mem_integer ⟨_, rfl⟩)), (norm_mul_le _ _).trans (mul_le_one₀ (norm_one_sub_le_one p)
    (norm_nonneg _) (norm_le_one_of_mem_integer ⟨γ⁻¹.1, (inv_eq_right_inv (cast_integral_matrix_inv_products γ).1).symm⟩))⟩
variable (D M ε) in
structure withinBounds : Prop where
  hCoprime22 : M.Coprime l
  pl : Place2 D ε
  lin : ∀ α ∈ UniformResiduesBelowDepth D l M, ∀ ω ∈ W.boundedIntegralGeneratorData D, α * ω = ω * α
variable (o : withinBounds D M ε)
include o in
theorem withinBounds.stabilizer_proj_eq_of_cond_indep (h : α ∈ UniformResiduesBelowDepth D l M) : (1 - ε) * ratMatrixCastHom ℚ_[l] α = ratMatrixCastHom ℚ_[l] α * (1 - ε) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, LAdicBoundedSubgroup.stabilizer_proj_eq_of_cond_indep o.pl.1.2.1 (o.lin α h)]
def boundedSubgroup : Subgroup (SquareMatrix D.n ℚ)ˣ where
  carrier := {g | g.1 ∈ boundedTwistedSet D M ε}
  one_mem' := Set.mem_of_eq_of_mem (s := boundedTwistedSet D M ε) cast_integral_matrix_one.symm (principal_mem_boundedSet o.pl (one_mem _))
  inv_mem' := fun {g} h => by
    obtain ⟨p, q, s⟩ := (mem_boundedSet_iff o.pl).1 h
    refine (mem_boundedSet_iff o.pl).2 ?_
    rw [← coe_units_inv g⁻¹, inv_inv, coe_units_inv]
    exact ⟨inv_mem_uniform p, s, q⟩
  mul_mem' := fun {g h} u v => by
    obtain ⟨p, q, s⟩ := (mem_boundedSet_iff o.pl).1 u
    obtain ⟨p', q', s'⟩ := (mem_boundedSet_iff o.pl).1 v
    have k : ∀ α ∈ UniformResiduesBelowDepth D l M, ∀ β, ‖(1 - ε) * ratMatrixCastHom ℚ_[l] α‖ ≤ 1 → ‖(1 - ε) * ratMatrixCastHom ℚ_[l] β‖ ≤ 1 → ‖(1 - ε) * ratMatrixCastHom ℚ_[l] (α * β)‖ ≤ 1 :=
      fun α m β x y => by
        rw [map_mul, ← (IsIdempotentElem.one_sub o.pl.1.1).eq, mul_assoc, ← mul_assoc _ (ratMatrixCastHom _ α), o.stabilizer_proj_eq_of_cond_indep m, mul_assoc, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_one₀ x (norm_nonneg _) y)
    exact (mem_boundedSet_iff o.pl).2 ⟨mul_mem_uniform p p', k _ p _ q q', Matrix.mul_inv_rev g.1 h.1 ▸ k _ (inv_mem_uniform p') _ s' s⟩
theorem mk (h : α ∈ boundedTwistedSet D M ε) : ∃ g : boundedSubgroup o, g.1.1 = α := ⟨⟨nonsingInvUnit α (isUnit_det_of_basisChange (equivariant_of_mem_congruenceSet h.1)), h⟩, rfl⟩
def Q : boundedSubgroup o →* SquareMatrix D.n ℚ_[l] := ((ratMatrixCastHom ℚ_[l]).toMonoidHom.comp (Units.coeHom _)).comp (boundedSubgroup o).subtype
def normFiltration (r : ℕ) : Set (boundedSubgroup o) := {g | ‖Q o g‖ ≤ (l : ℝ) ^ r ∧ ‖Q o g⁻¹‖ ≤ (l : ℝ) ^ r}
def DominatesLogIterates (a : ℕ) : Subgroup (boundedSubgroup o) := ((D.level2 (M * l ^ a)).map (Units.map (height_mul2 D.n).toMonoidHom)).comap (boundedSubgroup o).subtype
instance : MulAction (boundedSubgroup o) (Vec2 D.n ℝ) where
  smul g y := reindexRat g.1.1 y
  one_smul := modularAction_one2
  mul_smul _ _ := action_mul4 _ _
variable {o} {g h : boundedSubgroup o}
theorem adicImage_inv_eq : Q o g⁻¹ = ratMatrixCastHom ℚ_[l] g.1.1⁻¹ := congrArg (ratMatrixCastHom ℚ_[l]) (coe_units_inv g.1)
theorem first_joint_of_inputs (g : boundedSubgroup o) : D.EquivariantBasisChanges D g.1.1 := equivariant_of_mem_congruenceSet g.2.1
theorem mem_filtration_iff2 : g ∈ normFiltration o r ↔ Lower2 (l ^ r) g.1.1 := by rw [lower_iff_norm_le g.2.1, ← adicImage_inv_eq]; rfl
theorem mem_levelSubgroup_iff : g ∈ DominatesLogIterates o a ↔ ∃ γ ∈ D.level2 (M * l ^ a), castMap2 γ = g.1.1 :=
  exists_congr fun _ => and_congr_right fun _ => Units.ext_iff
theorem mem_levelSubgroup_iff_norm : g ∈ DominatesLogIterates o a ↔ ‖Q o g - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ := mem_levelSubgroup_iff.trans (norm_sub_one_le_iff_mem_principal o.hCoprime22 g.2.1).symm
theorem exists_mem_levelSubgroup_of_principal {γ : IntGL D.n} (h : γ ∈ D.level2 (M * l ^ a)) : ∃ g ∈ DominatesLogIterates o a, g.1.1 = castMap2 γ :=
  let ⟨g, e⟩ := mk o (principal_mem_boundedSet o.pl (roundedWeight_le_scaled (dvd_mul_right _ _) h)); ⟨g, mem_levelSubgroup_iff.2 ⟨γ, h, e.symm⟩, e⟩
theorem levelSubgroup_subset_unitBall (h : g ∈ DominatesLogIterates o a) : g ∈ normFiltration o 0 :=
  have k : ∀ g ∈ DominatesLogIterates o a, ‖Q o g‖ ≤ (l : ℝ) ^ 0 := fun _ h => let ⟨γ, _, e⟩ := mem_levelSubgroup_iff.1 h; (norm_le_one_of_mem_integer ⟨γ.1, e⟩).trans_eq (pow_zero _).symm
  ⟨k _ h, k _ (inv_mem h)⟩
theorem inv_mem_centralizer (p : g ∈ normFiltration o r) : g⁻¹ ∈ normFiltration o r := ⟨p.2, by rw [inv_inv]; exact p.1⟩
theorem mul_mem_normBall_add (p : g ∈ normFiltration o r) (q : h ∈ normFiltration o j) : g * h ∈ normFiltration o (r + j) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul p.1 q.1 (norm_nonneg _) (by positivity))
  · rw [_root_.mul_inv_rev, map_mul, add_comm, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul q.2 p.2 (norm_nonneg _) (by positivity))
theorem exists_mem_filtration (g : boundedSubgroup o) : ∃ r, g ∈ normFiltration o r := g.2.1.2.1.imp fun _ => mem_filtration_iff2.2
theorem conj_mem_levelSubgroup_of_normBall (e : a + 2 * r ≤ b) (p : g ∈ normFiltration o r) (q : h ∈ DominatesLogIterates o b) : g * h * g⁻¹ ∈ DominatesLogIterates o a := by
  have := zero_lt_one.trans (one_lt_prime_real2 (l := l))
  rw [mem_levelSubgroup_iff_norm, show Q o (g * h * g⁻¹) - 1 = Q o g * (Q o h - 1) * Q o g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul p.1 ((mem_levelSubgroup_iff_norm.1 q).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_lt_prime_real2.le e)))
    (norm_nonneg _) (by positivity)) p.2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add, two_mul, pow_add]; field_simp
theorem finite_cover_normBall_by_levels (r a : ℕ) : ∃ s : Finset (boundedSubgroup o), ∀ g ∈ normFiltration o r, ∃ t ∈ s, g * t⁻¹ ∈ DominatesLogIterates o a := by
  have := zero_lt_one.trans (one_lt_prime_real2 (l := l))
  obtain ⟨t, t1, t2, hCover⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 ((l : ℝ) ^ r)).totallyBounded.subset
    (show Q o '' normFiltration o r ⊆ _ by rintro _ ⟨g, p, rfl⟩; exact mem_closedBall_zero_iff.2 p.1)) ((l : ℝ) ^ (a + r))⁻¹ (by positivity)
  obtain ⟨s, s1, s2, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, t1, t2, rfl⟩
  refine ⟨s2.toFinset, fun g p => ?_⟩
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := Set.mem_iUnion₂.1 (hCover ⟨g, p, rfl⟩)
  refine ⟨u, s2.mem_toFinset.2 v, ?_⟩
  rw [mem_levelSubgroup_iff_norm, show Q o (g * u⁻¹) - 1 = (Q o g - Q o u) * Q o u⁻¹ by rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine ((norm_mul_le _ _).trans (mul_le_mul (mem_ball_iff_norm.1 w).le (s1 v).2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]; field_simp
theorem boundedStepSet_iff_normBall {P : SquareMatrix D.n ℚ → Prop} : HasBoundedDenominators (l := l) {α ∈ boundedTwistedSet D M ε | P α} ↔ ∃ r, ∀ g : boundedSubgroup o, P g.1.1 → g ∈ normFiltration o r :=
  exists_congr fun _ => ⟨fun h g p => mem_filtration_iff2.2 (h _ ⟨g.2, p⟩), fun h _ m => by
    obtain ⟨g, rfl⟩ := mk o m.1; exact mem_filtration_iff2.1 (h g m.2)⟩
theorem generalPosition_smul (g : boundedSubgroup o) (h : GeneralPosition2 D M ε y) : GeneralPosition2 D M ε (g • y) := by
  obtain ⟨s, e⟩ := exists_mem_filtration g
  have k : ∀ {P P' : SquareMatrix D.n ℚ → Prop}, HasBoundedDenominators (l := l) {α ∈ boundedTwistedSet D M ε | P α} → (∀ u : boundedSubgroup o, P' u.1.1 → P (g⁻¹ * u * g).1.1) →
      HasBoundedDenominators (l := l) {α ∈ boundedTwistedSet D M ε | P' α} := fun b c => let ⟨r, b⟩ := (boundedStepSet_iff_normBall (o := o)).1 b
    (boundedStepSet_iff_normBall (o := o)).2 ⟨_, fun u p => by simpa [mul_assoc] using mul_mem_normBall_add (mul_mem_normBall_add e (b _ (c u p))) (inv_mem_centralizer e)⟩
  have mm : ∀ (u v : boundedSubgroup o) (U : RationalSubspace D.n), U.map (u * v).1.1.mulVecLin = (U.map v.1.1.mulVecLin).map u.1.1.mulVecLin := fun u v U => by
    rw [← Submodule.map_comp, ← mulVecLin_mul]; rfl
  have m1 : ∀ U : RationalSubspace D.n, U.map (1 : boundedSubgroup o).1.1.mulVecLin = U := fun U => by
    rw [show (1 : boundedSubgroup o).1.1 = 1 from rfl, mulVecLin_one, Submodule.map_id]
  refine ⟨mapsTo2 (first_joint_of_inputs g) h.1, k h.2.1 fun u (p : u • g • y = g • y) => show (g⁻¹ * u * g) • y = y by simp [mul_smul, p],
    fun U t u v => k (h.2.2 (U.map g⁻¹.1.1.mulVecLin) ?_ (fun z => u ?_) fun z => v ?_) fun w p => ?_⟩
  · exact inv_smul_smul g y ▸ (lie_domain_transport_by_isomorphism2 D D _ U _ (first_joint_of_inputs g⁻¹) t.1).2.2.2.2 t
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, Submodule.map_bot]
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, eq_top_iff]
    exact ((m1 ⊤).symm.trans (mul_inv_cancel g ▸ mm g g⁻¹ ⊤)).trans_le (Submodule.map_mono le_top)
  · rw [← mm, mul_inv_cancel_right, mm, p]
theorem smul_up_eq_self (h : UniformConjugationBound D M ε) : ∃ c, ∀ H : Subgroup (boundedSubgroup o), (∃ r, ∀ g ∈ H, g ∈ normFiltration o r) → ∃ β, ∀ g ∈ H, β * g * β⁻¹ ∈ normFiltration o c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt c (one_lt_prime_real2 (l := l))
  refine ⟨k, fun H ⟨r, p⟩ => ?_⟩
  obtain ⟨β, m, q⟩ := h (H.map (Q o).toHomUnits) ⟨_, by rintro _ ⟨g, m, rfl⟩; exact (coeffValLe_iff_norm_le (by positivity)).2 (p g m).1⟩ (by
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨Units.isUnit _, isAut_map_ringHom (Rat.castHom ℚ_[l]) (first_joint_of_inputs g).2.2.1⟩, fun ω w => ?_, (coeffValLe_iff_norm_le zero_le_one).2 ((mem_boundedSet_iff o.pl).1 g.2).2.1⟩
    exact (map_mul (ratMatrixCastHom ℚ_[l]) _ _).symm.trans ((congrArg _ (o.lin _ g.2.1 ω w)).trans (map_mul (ratMatrixCastHom ℚ_[l]) _ _)))
  obtain ⟨β, rfl⟩ := mk o m
  have k : ∀ g ∈ H, ‖Q o (β * g * β⁻¹)‖ ≤ (l : ℝ) ^ k := fun g m => (matrix_norm_le_iff (by positivity)).2 fun i j => by
    rw [map_mul, map_mul, adicImage_inv_eq]; exact (q _ ⟨g, m, rfl⟩ i j).trans e.le
  exact ⟨β, fun g m => ⟨k g m, by simpa [mul_assoc] using k _ (inv_mem m)⟩⟩
end PureShimura2.GeometricPointStabilizers.LAdicBoundedSubgroup
