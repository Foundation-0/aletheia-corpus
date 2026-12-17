/- Reading edition
Describes leaves through common fixed points of rational matrices, shows the orbit of such
a leaf is maximal irreducible inside a level-three twisted fixed set, and combines degree
estimates into counting bounds.
-/

import P.PureShimura.M.ModularSectionsAndOrbitDescent

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
open MvPolynomial hiding funext
open Matrix Complex PureShimura2.Z.logT PureShimura2.scaleFactor5.K
open PureShimura2.LinearGroup (roundedWeight_le_scaled arithmetic_action_inv_apply2 congr_iff_reduce_eq2)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance)
open PureShimura2.EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_one_apply)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.scaleFactor5 (certificateBoxes)
open PureShimura2.W (CoordinateRankEmbedding)
open PureShimura2.H (modularAction)
open Siegel2.F (coordForm)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {M N w r Δ s : ℕ} {x y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {z : Vec2 D.n ℝ → Fin r → ℂ}

theorem finrank_div_le_dim : D.hFinMod U x ≤ D.n :=
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem exists_degree_bound_and_linear_dependence (dg : BoundedDegreeAlgebraicRelations) (ind : InducedHomFamilyExists) (overflow_le_bucket_capacity : F.SpecialLieStructure) (E : CoordinateRankEmbedding D 3 w z Δ) (L : GradingRep D Γ M) (h : D.TorsionMatrixCompatibility U x) {δ₀ C₀ : ℕ}
    (b : ∀ k, DimensionAtMost (modularFormSet D Γ k) (D.subspaceSlice U x) (δ₀ * (k + C₀) ^ D.hFinMod U x)) : ∃ δ C, δ ≤ (Δ + D.n) ^ (2 * D.n) * δ₀ ∧ leftKer D Γ U x δ ∧
    (∀ k, hControl4 (modularFormSet D Γ (w * (k + C))) (D.subspaceSlice U x) (δ * (k + D.hFinMod U x).choose (D.hFinMod U x))) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ D.hFinMod U x + 1) → Vec2 D.n ℝ → ℂ), ∀ h ∈ modularFormSet D Γ j, (∃ y ∈ D.subspaceSlice U x, h y ≠ 0) →
      (∀ i, g i ∈ modularFormSet D Γ (j + w * k) ∧ ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ y ∈ D.subspaceSlice U x, ∀ t : ℂ, h y ≠ 0 →
        P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.subspaceSlice U x, ∑ i, a i * g i y = 0 := by
  obtain ⟨-, -, -, w0, wd⟩ := E.pos
  obtain ⟨δ, C, -, a, c⟩ := dg _ _ (modularFormSet D Γ) _ z w _ δ₀ C₀ (inducedMap D Γ) (irreducible_of_analyticallyIrreducible (overflow_le_bucket_capacity D U x h).2.2.2.2.2.2.2.1 ⟨x, self_mem_slice h.1⟩) w0
    (fun i => weighted_sections_antitone L.2.2.2 (E.coordForm i)) (fun k f a => (E.int M k f L.1 (weighted_sections_antitone L.2.2.1 a)).imp fun P p =>
      ⟨p.1, fun m => (p.2.1 m).1, fun y m => p.2.2 y m.1⟩) (ind D 3 w r z Δ U x E h) b
  have k : ∀ t ≤ Δ + D.n, t ^ D.hFinMod U x ≤ (Δ + D.n) ^ D.n := fun t a =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) finrank_div_le_dim)
  exact ⟨δ, C, a.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (k _ (finrank_div_le_dim.trans
    (Nat.le_add_left _ _)))) (k w (by omega))).trans_eq (by rw [two_mul, pow_add]))), c⟩

theorem main_bound_of_auxiliary_inputs (ub : BoundTransferStatement) (dg : BoundedDegreeAlgebraicRelations) (ind : InducedHomFamilyExists) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (overflow_le_bucket_capacity : F.SpecialLieStructure) (generalPosition : F.GeneralPositionDensity) : ChartPointLiftsAlongMorphism := by
  intro D w r z Δ Γ M U x d s E L h dl hLast
  classical
  obtain ⟨y₀, -, hY0Spec, gen⟩ := generalPosition D U x _ h isOpen_univ ⟨x, trivial, self_mem_slice h.1⟩
  obtain ⟨M0, hCubeMul, l1, hL4⟩ := id L
  obtain ⟨Q, _, ρ, r1, r2, -⟩ := exists_finite_coset_representatives3 M0 le_rfl (le_refl (D.level2 3))
  obtain ⟨P, hP⟩ : ∃ P : IntGL D.n → Prop, ∀ γ, P γ ↔ ∃ g ∈ Γ, act2 (g * γ) '' D.subspaceSlice U x = D.subspaceSlice U x := ⟨_, fun _ => Iff.rfl⟩
  have p1 : ∀ g ∈ Γ, ∀ γ, P (g * γ) → P γ := fun g a γ p =>
    let ⟨g', b, e⟩ := (hP _).1 p; (hP _).2 ⟨g' * g, mul_mem b a, by rwa [mul_assoc]⟩
  obtain ⟨Z, hZDef⟩ : ∃ Z : Set (Vec2 D.n ℝ), ∀ y, y ∈ Z ↔ ∃ γ ∈ D.level2 3, ¬ P γ ∧ y ∈ act2 γ '' D.subspaceSlice U x :=
    ⟨{y | ∃ γ ∈ D.level2 3, ¬ P γ ∧ y ∈ act2 γ '' D.subspaceSlice U x}, fun _ => Iff.rfl⟩
  have hZInvariant : ∀ g ∈ Γ, ∀ y ∈ Z, act2 g y ∈ Z := fun g a y m => by
    obtain ⟨γ, b, n, y', m', rfl⟩ := (hZDef _).1 m
    exact (hZDef _).2 ⟨g * γ, mul_mem (hL4 a) b, mt (p1 g a γ) n, y', m', arithmeticAction_mul_apply _ _ _⟩
  have hZStable : ∀ Λ ≤ Γ, orbitSet Λ Z = Z := fun Λ l => Set.Subset.antisymm (by rintro _ ⟨g, a, y, m, rfl⟩; exact hZInvariant g (l a) y m)
    fun _ => mem_orbit_self2
  have hNotMem : ∀ a ∈ D.level2 3, P a → act2 a y₀ ∉ Z := fun a b p m => by
    obtain ⟨γ, c, n, y, m, e⟩ := (hZDef _).1 m
    obtain ⟨g, u, v⟩ := (hP _).1 p
    refine n ((hP _).2 ⟨g, u, Eq.trans ?_ v⟩)
    rw [show g * a = g * γ * (γ⁻¹ * a) by group, PureShimura2.L.arithmeticAction_mul_apply (g * γ),
      gen (γ⁻¹ * a) (mul_mem (inv_mem c) b) (by rwa [arithmeticAction_mul_apply, ← e, arithmetic_action_inv_apply2])]
  obtain ⟨C, hC⟩ := ub D Γ (D.level2 3) M _ Z y₀ (s.filter fun a => a ∈ D.level2 3 ∧ P a) L ⟨M0, hCubeMul, l1.trans hL4, le_rfl⟩ hL4
    (fun _ a => a.1) (irreducible_of_analyticallyIrreducible (overflow_le_bucket_capacity D U x h).2.2.2.2.2.2.2.1 ⟨_, hY0Spec⟩) hY0Spec ⟨closed_iff.2 ⟨fun y m => by
      obtain ⟨γ, b, -, y', m', rfl⟩ := (hZDef _).1 m
      exact action_mem_domain2 b m'.1, fun y m n => by
      obtain ⟨j, f, a, b, c⟩ := exists_function_vanishing_on_union (inducedMap D (D.level2 M)) (y := y) ((Set.toFinite {q | ¬ P (ρ q)}).image fun q =>
        orbitSet (D.level2 M) (act2 (ρ q) '' D.subspaceSlice U x)) (by
          rintro _ ⟨q, v, rfl⟩
          obtain ⟨U', a, b⟩ := slotDegree (r1 q) h
          beta_reduce
          rw [b]
          refine exists_separating_section hDistLe6 al M0 hCubeMul a m ?_
          rintro ⟨g, u, y', m', rfl⟩
          exact n (hZInvariant g (l1 u) y' ((hZDef _).2 ⟨_, r1 q, v, b.ge m'⟩)))
      refine ⟨f, a.1, fun y m => b y ?_, c⟩
      obtain ⟨γ, u, n, y', m', rfl⟩ := (hZDef _).1 m
      obtain ⟨q, v⟩ := r2 γ u
      exact ⟨_, ⟨q, fun p => n (p1 _ (inv_mem (l1 v)) γ (by rwa [show (γ * (ρ q)⁻¹)⁻¹ * γ = ρ q by group])), rfl⟩, _, v, _,
        ⟨y', m', rfl⟩, by rw [← arithmeticAction_mul_apply, inv_mul_cancel_right]⟩⟩, hZStable _ l1⟩ (hZStable _ le_rfl)
    (fun a m => let ⟨u, v⟩ := (Finset.mem_filter.1 m).2; ⟨u, hNotMem a u v⟩)
    (fun m => hNotMem 1 (one_mem _) ((hP _).2 ⟨1, one_mem _, by rw [one_mul, PureShimura2.L.arithmeticAction_one_apply]⟩) (by rwa [arithmeticAction_one_apply]))
    fun γ u => (em (P γ)).symm.imp (fun n y m => (hZDef _).2 ⟨γ, u, n, m⟩) fun p => by
      obtain ⟨g, a, e⟩ := (hP _).1 p
      obtain ⟨t, t1, t2⟩ := hLast _ (mul_mem (hL4 a) u) e
      exact ⟨t, Finset.mem_filter.2 ⟨t1, inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (hL4 a) u)).1 (hL4 t2)),
        (hP _).2 ⟨_, t2, by rwa [inv_mul_cancel_right]⟩⟩, (mul_mem_cancel_left a).1 (by rwa [← mul_assoc])⟩
  obtain ⟨δ, -, a, b, -⟩ := exists_degree_bound_and_linear_dependence dg ind overflow_le_bucket_capacity E L h (δ₀ := s.card * d) (C₀ := C + 1) fun k => dimBound_mono (hC k _ (dl _))
    subset_rfl subset_rfl ((Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans_eq (mul_assoc _ _ _).symm)
  exact fun k => dimBound_mono (b k) subset_rfl subset_rfl (Nat.mul_le_mul_right _ (a.trans_eq (mul_assoc _ _ _).symm))

theorem exists_mem_superset_of_countable_closed_cover (hLower8 : Siegel2.F.ProductExpansionNormBounds) (p2 : Siegel2.F.BinaryPolynomial2) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (h : Siegel2.F.ImportedModel X θ 𝒯)
    (s : Siegel2.F.Subvariety2 X (coordForm θ) W) {𝒞 : Set (Set A)} (c : 𝒞.Countable) (cl : ∀ Y ∈ 𝒞, Siegel2.F.Closed2 X (coordForm θ) Y) (le : W ⊆ ⋃₀ 𝒞) :
    ∃ Y ∈ 𝒞, W ⊆ Y := by
  choose! t ht using fun Y m => ((hLower8 A κ X θ).1 Y (cl Y m)).1
  obtain ⟨p, m, e⟩ := (p2 A κ X θ 𝒯 h).1 W _ s (c.biUnion fun Y _ => show (Subfield.closure (t Y : Set ℂ) : Set ℂ).Countable from
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨Y, a, b⟩ := le m
  refine ⟨Y, a, fun y n => by_contra fun u => ?_⟩
  obtain ⟨_, ⟨k, P, p1, p2, rfl⟩, v, v'⟩ := (closed_iff.1 (ht Y a)).2 y (e n).1 u
  exact v' ((e n).2 _ ⟨k, P, p1, fun m => Set.mem_biUnion a (p2 m), rfl⟩ (v p b))

section
variable {δ δ' : Fin s → SquareMatrix D.n ℚ}
theorem mem_fixedSubmodule_iff {v : Vec2 D.n ℚ} : v ∈ fixedSubspace δ ↔ ∀ j, δ j *ᵥ v = v := by
  simp only [fixedSubspace, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem mem_realSpan_fixedSpace_iff : y ∈ project2 (fixedSubspace δ) ↔ ∀ j, modularAction D (δ j) y = y :=
  ⟨fun h j => (L.realSpan_le_iff (W := LinearMap.eqLocus (realMatrix (δ j)).mulVecLin .id)).2 (fun v a => (L.realMatrix_mulVec_cast _ v).trans
    (congrArg countable_algebraicClosure_rat (mem_fixedSubmodule_iff.1 a j))) h, fun h => L.mem_real_span_iff_rho_add_central.2 fun φ => mem_fixedSubmodule_iff.2 fun j =>
      (L.functional_comp_realMatrix_mulVec φ _ y).symm.trans (congrArg (φ ∘ ·) (h j))⟩
theorem isAdmissible_fixedSpace_of_fixed (i : ∀ j, D.EquivariantBasisChanges D (δ j)) (m : x ∈ D.X) (h : ∀ j, modularAction D (δ j) x = x) : D.IsAdmissibleExtension (fixedSubspace δ) x :=
  ⟨m, fun v a v' a' => mem_fixedSubmodule_iff.2 fun j => (L.harm.monoElt (i j).2.2.1 v v').trans (by rw [mem_fixedSubmodule_iff.1 a j, mem_fixedSubmodule_iff.1 a' j]), mem_realSpan_fixedSpace_iff.2 h⟩
theorem mem_leaf_fixedSpace_iff (h : ∀ j, modularAction D (δ j) x = x) : y ∈ D.subspaceSlice (fixedSubspace δ) x ↔ y ∈ D.X ∧ ∀ j, modularAction D (δ j) y = y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (mem_realSpan_fixedSpace_iff.2 h)).trans mem_realSpan_fixedSpace_iff
def scaledOrbitSet (δ : Fin s → SquareMatrix D.n ℚ) : Set (Vec2 D.n ℝ) := {y ∈ D.X | ∀ j, ∃ γ ∈ D.level2 3, modularAction D (δ j) y = act2 γ y}
theorem twistedFixedSet_mono (h : ∀ j, ∃ β ∈ D.level2 3, δ' j = castMap2 β * δ j) : scaledOrbitSet δ ⊆ scaledOrbitSet δ' := fun y m => ⟨m.1, fun j =>
  let ⟨β, b, e⟩ := h j; let ⟨γ, c, e'⟩ := m.2 j; ⟨β * γ, mul_mem b c, by rw [e, action_mul4, e', actOn_intCast_eq_arithmeticAction, arithmeticAction_mul_apply]⟩⟩
variable (i : ∀ j, D.EquivariantBasisChanges D (δ j)) (l : ∀ j, ∀ γ ∈ D.level2 M, ∃ β ∈ D.level2 3, δ j * castMap2 γ = castMap2 β * δ j)
include i l
theorem exists_forms_cutting_twistedFixedSet (cn : ProjectiveThetaImageInvariance) (c : ThetaCoordinateChange D) (E : CoordinateRankEmbedding D 3 w z Δ) (hCubeMul : 3 ∣ M) : ∃ T ⊆ modularFormSet D (D.level2 M) (w + w),
    {y ∈ D.X | ∀ f ∈ T, f y = 0} = scaledOrbitSet δ := by
  have f := fun j a b => mul (inducedMap D (D.level2 M)) (weighted_sections_antitone (roundedWeight_le_scaled hCubeMul) (E.coordForm a)) (homogeneousCoefficients_scale cn c (i j) (l j) (E.coordForm b)) rfl
  have n : ∀ y ∈ D.X, z y ≠ 0 := fun y m e => (E.exists_uniform_bound8 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
  refine ⟨Set.range fun p : Fin s × Fin r × Fin r => (fun y => z y p.2.1 * certificateBoxes D (realMatrix (δ p.1)) w (z · p.2.2) y) -
    fun y => z y p.2.2 * certificateBoxes D (realMatrix (δ p.1)) w (z · p.2.1) y, Set.range_subset_iff.2 fun p =>
      (sub2 (inducedMap D (D.level2 M)) _).sub_mem (f _ _ _) (f _ _ _), Set.ext fun y => and_congr_right fun m => ?_⟩
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_eq_zero, certificateBoxes, mul_div_assoc']
  refine forall_congr' fun j => ?_
  simp only [div_left_inj' (pow_ne_zero w (spliceComm cn (isGood_realMatrix_of_rational (i j)) m).1)]
  refine ⟨fun h => E.sep _ m _ (mapsTo2 (i j) m) ?_, fun ⟨γ, g, e⟩ a b => ?_⟩
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 (n y m)
    have a1 : z (modularAction D (δ j) y) a ≠ 0 := fun e => n _ (mapsTo2 (i j) m) (funext fun b =>
      (mul_eq_zero.1 ((h a b).trans (mul_eq_zero_of_right _ e))).resolve_left a0)
    exact proportional_of_div_eq a0 a1 fun b => (div_eq_div_iff a1 a0).2 ((mul_comm _ _).trans (h a b))
  · rw [show realMatrix (δ j) *ᵥ y = _ from e, show z (act2 γ y) a = _ from (E.coordForm a).2 γ g y m,
      show z (act2 γ y) b = _ from (E.coordForm b).2 γ g y m]
    ring
theorem leafOrbit_maximal_in_twistedFixedSet (al : ThetaAlgebraicityFromTorsion) (hLower8 : Siegel2.F.ProductExpansionNormBounds) (p2 : Siegel2.F.BinaryPolynomial2) (M0 : 0 < M) (hCubeMul : 3 ∣ M) {κ : Type} [Fintype κ]
    {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) (m : x ∈ D.X) (h : ∀ j, modularAction D (δ j) x = x) :
    Maximal (fun W => Siegel2.F.Subvariety2 D.X (coordForm θ) W ∧ W ⊆ scaledOrbitSet δ) (orbitSet (D.level2 M) (D.subspaceSlice (fixedSubspace δ) x)) := by
  have A := al D M _ θ 𝒯 M0 hCubeMul b
  have hDeltaConj : ∀ j β γ y, δ j * castMap2 β = castMap2 γ * δ j → modularAction D (δ j) (act2 β y) = act2 γ (modularAction D (δ j) y) := fun j β γ y e => by
    rw [← actOn_intCast_eq_arithmeticAction, ← actOn_intCast_eq_arithmeticAction, ← action_mul4, e, action_mul4]
  refine ⟨⟨(A _ _ (L.compatible_of_admissible (isAdmissible_fixedSpace_of_fixed i m h))).1, ?_⟩, fun W ⟨hWMem, le⟩ ge => ?_⟩
  · rintro _ ⟨β, u, y, n, rfl⟩
    refine ⟨action_mem_domain2 u n.1, fun j => ?_⟩
    obtain ⟨γ, g, e⟩ := l j β u
    exact ⟨γ * β⁻¹, mul_mem g (inv_mem (roundedWeight_le_scaled hCubeMul u)), by rw [hDeltaConj j β γ y e, ((mem_leaf_fixedSpace_iff h).1 n).2, arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩
  haveI : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (IntGL D.n) := Units.val_injective.countable
  obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := exists_mem_superset_of_countable_closed_cover hLower8 p2 b.model hWMem ((Set.to_countable {γ : Fin s → IntGL D.n | (∀ j, γ j ∈ D.level2 3) ∧
      ∃ y ∈ D.X, ∀ j, modularAction D (castMap2 (γ j) * δ j) y = y}).image fun γ => orbitSet (D.level2 M) {y ∈ D.X | ∀ j, modularAction D (castMap2 (γ j) * δ j) y = y}) (by
    rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
    beta_reduce
    rw [← show D.subspaceSlice (fixedSubspace fun j => castMap2 (γ j) * δ j) y = _ from Set.ext fun _ => mem_leaf_fixedSpace_iff e]
    exact (A _ _ (L.compatible_of_admissible (isAdmissible_fixedSpace_of_fixed (fun j => basisChange_mul (basisChange_of_mem_congruence (g j)) (i j)) n e))).1.1) fun y n => by
    choose γ g e using (le n).2
    have : ∀ j, modularAction D (castMap2 (γ j)⁻¹ * δ j) y = y := fun j => by rw [action_mul4, e, actOn_intCast_eq_arithmeticAction, arithmetic_action_inv_apply2]
    exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, (le n).1, this⟩, rfl⟩, mem_orbit_self2 ⟨(le n).1, this⟩⟩
  obtain ⟨β, u, x, n, rfl⟩ := sub (ge (mem_orbit_self2 (self_mem_slice m)))
  refine sub.trans ?_
  rintro _ ⟨β', u', y, n', rfl⟩
  refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, (mem_leaf_fixedSpace_iff h).2 ⟨action_mem_domain2 u n'.1, fun j => ?_⟩, by rw [arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩
  obtain ⟨ε, v, e⟩ := l j β u
  have k : ∀ y, modularAction D (castMap2 (γ j) * δ j) y = y → act2 (β * γ j) (modularAction D (δ j) y) = act2 β y := fun y a => by
    rw [arithmeticAction_mul_apply, ← actOn_intCast_eq_arithmeticAction (γ j), ← action_mul4, a]
  rw [hDeltaConj j β ε y e, eq_of_action_eq v (mul_mem (roundedWeight_le_scaled hCubeMul u) (g j)) (mapsTo2 (i j) n.1)
    ((hDeltaConj j β ε x e).symm.trans ((h j).trans (k x (n.2 j)).symm)), k y (n'.2 j)]
end

theorem group_compatibility_of_lifts (ad : ThetaAdditionFormula) {A κ ι : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯 𝓕 k₀} (G : GradedFunctionFramework X θ 𝒯 𝓕 k₀) (S : Finset ι)
    {W : ι → Set A} {d C : ι → ℕ} {e δ₀ : ℕ} (h : ∀ i ∈ S, Siegel2.F.Subvariety2 X (coordForm θ) (W i) ∧ W i ⊆ Y ∧ (∀ j ∈ S, W i ⊆ W j → i = j) ∧
      ∀ k, hControl4 (𝓕 (w * (k + C i))) (W i) (d i * (k + e).choose e)) (u : extendedDegree 𝓕 Y e δ₀) :
    ∑ i ∈ S, d i ≤ e.factorial * (2 * w + 1) ^ e * δ₀ := by
  obtain ⟨C₁, a⟩ := ad A κ X θ 𝒯 𝓕 k₀ G _ (fun t => W (S.equivFin.symm t)) (fun t => (h _ (Subtype.mem _)).1) fun t t' b =>
    S.equivFin.symm.injective (Subtype.ext ((h _ (Subtype.mem _)).2.2.1 _ (Subtype.mem _) b))
  obtain ⟨K, hC1Le, hCLe⟩ : ∃ K, C₁ ≤ K ∧ ∀ i ∈ S, C i ≤ K := ⟨C₁ + S.sup C, Nat.le_add_right _ _, fun i m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  have b := indep_card_le_of_dependent (a (w * (2 * K)) (fun t => d (S.equivFin.symm t) * (2 * K - C (S.equivFin.symm t) + e).choose e) fun t => by
    have := (h _ (S.equivFin.symm t).2).2.2.2 (2 * K - C (S.equivFin.symm t))
    rwa [Nat.sub_add_cancel ((hCLe _ (Subtype.mem _)).trans (by omega))] at this)
    (dimBound_mono (u _) subset_rfl (Set.iUnion_subset fun t => (h _ (Subtype.mem _)).2.1) le_rfl)
  rw [S.equivFin.symm.sum_comp fun i : S => d i * (2 * K - C i + e).choose e,
    Finset.sum_coe_sort S fun i => d i * (2 * K - C i + e).choose e] at b
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos K.succ_pos e)
  calc _ ≤ e.factorial * ∑ i ∈ S, d i * (2 * K - C i + e).choose e := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i m => ?_
        rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by have := hCLe i m; omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ ≤ e.factorial * (δ₀ * ((2 * w + 1) * (K + 1)) ^ e) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith) _)))
    _ = _ := by rw [mul_pow, Nat.succ_eq_add_one]; ring

theorem ext_fixes_invariant (cn : ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hOrbit6 : FiniteDegreeClosureCardBound) (ad : ThetaAdditionFormula) (dg : BoundedDegreeAlgebraicRelations) (ind : InducedHomFamilyExists) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (overflow_le_bucket_capacity : F.SpecialLieStructure)
    (hLower8 : Siegel2.F.ProductExpansionNormBounds) (p2 : Siegel2.F.BinaryPolynomial2) : FixedPointDegreeSumBound := by
  refine fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), fun D w r z Δ N M m x δ nn E M0 hM0Prop h inj => ?_⟩
  classical
  obtain ⟨c, -⟩ := ch D
  have hCubeMul := (dvd_mul_right 3 _).trans hM0Prop
  obtain ⟨-, -, -, w0, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := hDistLe6 D M M0 hCubeMul
  obtain ⟨K, G⟩ := exists_graded_framework b
  have I := fun i j => basisChange_of_unit_det ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, height_mul2 _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ intMatrixSubring D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.level2 M, ∃ β ∈ D.level2 3, δ i j * castMap2 γ = castMap2 β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := exists_integral_conjugate (I i j) ⟨_, a1 i j⟩ (a2 i j) hM0Prop (congr_one_of_mem_congruence g)
    obtain ⟨β, b1, b2⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul (basisChange_mul (I i j) (basisChange_of_mem_congruence g)) (basisChange_inv (I i j))) s1 s2
    exact ⟨β, b1, by rw [b2, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange (I i j))]⟩
  have am := fun i => isAdmissible_fixedSpace_of_fixed (I i) (h i).1 fun j => ((h i).2 j).2.2
  have hSpecI := fun i => leafOrbit_maximal_in_twistedFixedSet (I i) (l i) al hLower8 p2 M0 hCubeMul b (h i).1 fun j => ((h i).2 j).2.2
  have hAlI := fun i => (al D M _ θ 𝒯 M0 hCubeMul b _ _ (L.compatible_of_admissible (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 hCubeMul b ⊤ D.y₀ ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
  rw [show orbitSet (D.level2 M) (D.subspaceSlice ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact action_mem_domain2 g n.1)
    fun y n => mem_orbit_self2 ⟨n, L.mem_realSpan_top⟩] at t1 t2
  have de : D.hFinMod ⊤ D.y₀ = W.domainComplexDimension D := by rw [Datum2.hFinMod, inf_eq_right.2 fun _ _ => L.mem_realSpan_top]; rfl
  have hVolume : ∀ i e, extendedDegree (modularFormSet D (D.level2 M)) (⋃₀ {W | Siegel2.F.dim D.X (coordForm θ) W = e ∧ Maximal (fun W => Siegel2.F.Subvariety2 D.X (coordForm θ) W ∧ W ⊆ scaledOrbitSet (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.hFinMod ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := exists_forms_cutting_twistedFixedSet (I i) (l i) cn c E hCubeMul
    rw [← v, ← t2]
    refine hOrbit6 _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) w0 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.exists_uniform_bound8 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, weighted_sections_antitone (roundedWeight_le_scaled hCubeMul) (E.coordForm a), a0⟩
  choose d C _ d1 d2 _ using fun i => exists_degree_bound_and_linear_dependence dg ind overflow_le_bucket_capacity E ⟨M0, hCubeMul, le_rfl, roundedWeight_le_scaled hCubeMul⟩ (L.compatible_of_admissible (am i)) fun k =>
    dimBound_mono (hVolume i _ k) subset_rfl (fun y n => ⟨_, ⟨hAlI i, hSpecI i⟩, mem_orbit_self2 n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have hPowLe : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.hFinMod (fixedSubspace (δ i)) (x i),
    Nat.lt_succ_of_le (finrank_div_le_dim.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (hPowLe _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have hSubset : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → scaledOrbitSet (δ i') ⊆ scaledOrbitSet (δ i) :=
    fun i i' e => twistedFixedSet_mono fun j => by
      obtain ⟨S, s1, s2⟩ := congr_iff_exists_integral_diff.1 (LinearGroup.sameValueAt_of_dvd hM0Prop (congr_iff_reduce_eq2.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := eq_of_nat_smul_eq ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, b1, b2⟩ := exists_mem_congruence_eq_one_add_smul (M := 3) (basisChange_mul (I i j) (basisChange_inv (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (isUnit_det_of_basisChange (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, b1, by rw [b2, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange (I i' j))]⟩
  have k : ∀ i, _ → D.hFinMod (fixedSubspace (δ i)) (x i) = D.hFinMod (fixedSubspace (δ i₀)) (x i₀) ∧ scaledOrbitSet (δ i) = scaledOrbitSet (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (hSubset _ _ u.1.symm).antisymm (hSubset _ _ u.1)⟩
  refine (group_compatibility_of_lifts (w := w) (C := C) ad G _ (fun i u => ?_) (hVolume i₀ (D.hFinMod (fixedSubspace (δ i₀)) (x i₀)))
    (W := fun i => orbitSet (D.level2 M) (D.subspaceSlice (fixedSubspace (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(hSpecI i).1.1, Set.subset_sUnion_of_mem ⟨(hAlI i).trans e1, e2 ▸ hSpecI i⟩, fun j v le => inj (le.antisymm ((hSpecI i).2
      ⟨(hSpecI j).1.1, (hSpecI j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (mem_orbit_self2 n)⟩
  · have hwLe : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left hwLe t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (finrank_div_le_dim.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (finrank_div_le_dim.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (hPowLe _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (finrank_div_le_dim.trans nn) 2)))

end PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
