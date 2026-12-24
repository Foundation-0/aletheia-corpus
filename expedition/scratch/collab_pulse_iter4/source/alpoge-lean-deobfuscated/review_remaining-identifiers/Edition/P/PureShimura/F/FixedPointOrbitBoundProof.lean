/- Reading edition
Derives the fixed-point orbit bound from the fixed-point degree sum bound by specializing
to degree two and choosing an explicit polynomial exponent in the dimension.
-/

import P.PureShimura.A.ArithmeticOrbitFixedSpaceCovers
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.PadicLevelBounds.Ab
open Matrix
open L (harm hgZero2 canonical_heights_holds3)
open Transfer4 (Lower2 queryKey)
open W (reindexRat CoordinateRankEmbedding isIrreducibleDatum)
open GeometricPointStabilizers (GradingRep absoluteConstsBounded holdsAfterForwardStep leftKer extendedDegree modularFormSet fixedSubspace DimensionAtMost FixedPointDegreeSumBound ChartPointLiftsAlongMorphism ModularFormSpaceAxioms)
open EntrywiseAnalyticAt (ProjectiveThetaImageInvariance)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {M N d d' : ℕ} {x y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {a g : FiniteGrowthAlgebra D.n} {γ : IntGL D.n}
  {Ξ subXi : Set (Vec2 D.n ℝ)} {δ : FiniteGrowthAlgebra D.n × FiniteGrowthAlgebra D.n}
variable (cn : ProjectiveThetaImageInvariance)
include cn
variable (up : ChartPointLiftsAlongMorphism) (coordForm : ModularFormSpaceAxioms) {w r Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (E : CoordinateRankEmbedding D 3 w z Δ) (lv : GradingRep D Γ M)
include up coordForm E lv
section
variable (n : D.TorsionMatrixCompatibility U x) (pr : D.hFinMod U x < complexDimension2 D.L D.y₀) (dg : leftKer D (D.level2 3) U x d)
include n pr dg
end
omit E lv
theorem fixed_point_orbit_bound_of_degree [PureShimuraBounds2.T.Sc] (fx : PureShimura2.GeometricPointStabilizers.T.FixedPointDegreeSumBound) : PureShimura2.PadicLevelBounds.T.fixedPointOrbitBound := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | hPos13
  · exact covering_mono cover_empty (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have hDeltaAddLe : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ IsTrivialOn (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => orbitSet (D.level2 (3 * N ^ 2)) (D.subspaceSlice (fixedSubspace (matrixPair (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.IsAdmissibleExtension (fixedSubspace (matrixPair (δ i))) (x i) ∧ leftKer D (D.level2 3) (fixedSubspace (matrixPair (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => matrixPair (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨q_le_finitenessEstimates (h1 _ g t).1, (h1 _ g t).2, v.1⟩, q_le_finitenessEstimates (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (principalCongruenceSubgroup_anti (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, absoluteConstsBounded D Γ {y | ∃ δ, IsTrivialOn δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ reindexRat g⁻¹.1 '' D.subspaceSlice (fixedSubspace (matrixPair δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := exists_finset_bounded_stabilizer cn m hPos13
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, IsTrivialOn δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (q_le_finitenessEstimates (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (q_le_finitenessEstimates (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine covering_mono (cover_finset_union ((t ×ˢ t).filter fun δ => IsTrivialOn δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ reindexRat g⁻¹.1 '' D.subspaceSlice (fixedSubspace (matrixPair δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have hLZero := L.compatible_of_admissible (d2 0).1
    refine covering_mono (covering_of_coset_finset cn up coordForm E lv hLZero (period_dim_lt_complexDimension E.pos.1 (q_le_finitenessEstimates (h1 _ _ u₀).1) (h _ _ u₀).2.1 hLZero fun _ a => mem_fixedSpace_iff.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨q_le_finitenessEstimates (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ hDeltaAddLe (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, hyFst, y2⟩ := v.2.ge ((mem_scheme_fixedSpace_iff f).2 ⟨m, f⟩)
    have := ((mem_scheme_fixedSpace_iff f).1 hyFst).2.powAct (std_properties γ)
    rw [reindexRat_mappedLift, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (Vec2 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ IsTrivialOn δ x ∧ (𝒢 δ).Nonempty) ∧
      orbitSet (D.level2 (3 * N ^ 2)) (D.subspaceSlice (fixedSubspace (matrixPair δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 scaled_C_zero_add_beta_le_C_zero_aux using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (Vec2 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((scaled_C_zero_add_beta_le_C_zero_aux _ (v i)).symm.trans (e.trans (scaled_C_zero_add_beta_le_C_zero_aux _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((coordForm D).1 _).constantLift 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((mem_scheme_fixedSpace_iff (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine covering_mono (cover_finset_union fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : IsTrivialOn δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (scaled_C_zero_add_beta_le_C_zero_aux _ v).le ⟨1, one_mem _, _, (mem_scheme_fixedSpace_iff (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _).symm⟩
  have := ((mem_scheme_fixedSpace_iff f).1 b).2.powAct (std_properties γ)
  rw [reindexRat_mappedLift, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, principalCongruenceSubgroup_anti (dvd_mul_right _ _) a, rfl⟩, _,
    (mem_scheme_fixedSpace_iff this).2 ⟨reindexRat_mappedLift γ x ▸ arithmeticAction_mem_of_terms a m, f.powAct _⟩, by rw [_root_.mul_inv_rev, reindexRat_mul, reindexRat_inv_apply]⟩
end PureShimura2.PadicLevelBounds.Ab
