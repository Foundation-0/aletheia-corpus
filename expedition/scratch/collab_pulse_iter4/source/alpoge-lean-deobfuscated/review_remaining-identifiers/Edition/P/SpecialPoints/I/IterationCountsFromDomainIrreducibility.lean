/- Reading edition
Combines irreducibility of the full domain in level three theta coordinates with tower
comparisons to obtain an explicit iteration count for uniform bounds.
-/

import Mathlib
import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements
import P.AdditionalResults.E.EffectiveIrreducibleComponentBounds
import P.AdditionalResults.H.HomogenizedIterationBounds
import P.SpecialSubvarieties.C.CoreAssemblyOfBounds
import P.AdditionalResults.P.PrimeFamilyBoundFromSeparators
import P.AdditionalResults.F.FilteredKernelGenerators
import P.AdditionalResults.D.DerivationsFromBoundedRelations
import P.PureShimura.Z.ZilberPinkReductionInputs
import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U.CoordPolynomial
open PureShimura2 PureShimura2.Datum2 MvPolynomial Finset GrowthBounds.U.IterationCountBound
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open ZilberPink3 (CoordinateRelationDegreeBound)

theorem tower_le_ack_four4 (k x : ℕ) : GrowthBounds.slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, GrowthBounds.tower_succ2, pow_add]
    have h1 : 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega

theorem tower_one_le_ack_six (R : ℕ) : GrowthBounds.E 1 R ≤ ack 6 R := by
  show GrowthBounds.slotDegree R R ≤ ack 6 R
  exact (tower_le_ack_four4 R R).trans ((ack_mono_right 4 (show R + R ≤ ack 2 R by rw [ack_two]; omega)).trans
    (ack_ack_lt_ack_max_add_two 4 2 R).le)

theorem dimension_bound_of_tower_bound {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : GrowthBounds.U.IterationCountBound.BoundedIndex θ w ω W) : CoordinateRelationDegreeBound θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, k1_2, k2⟩, hStep16⟩, transpose_mul_killingForm_comm⟩ := h c; ⟨P, p2, ⟨⟨k, k1_2.trans (Nat.cast_le.1 p1), k2⟩, hStep16⟩, transpose_mul_killingForm_comm⟩

theorem iterate_tower_comp_le_double {f : ℕ → ℕ} (f1 : Monotone f) (evenLinearForm : ∀ x, GrowthBounds.E 1 x ≤ f x) :
    ∀ k y, (fun e => GrowthBounds.E 1 (f e))^[k] y ≤ f^[2 * k] y := by
  intro k y
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (evenLinearForm _).trans (f1 (f1 ih))

theorem iteration_count_of_irreducible_domain (hX : ∀ (D : Datum2) (C : D.ThetaFamilyData), Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm (C.θ 3)) D.X) : IterationCountBound := by
  rintro D C b f hb hr hd f1 hFData hCoverExists δ V ⟨𝒢, g1, hV⟩
  have hM : Siegel2.F.ImportedModel D.X (C.θ 3) (C.𝒯 3) := (C.base 3 (by norm_num) (by norm_num)).1.model
  have fx : GrowthBounds.IsTrivialOn := GrowthBounds.smul_up_eq_self
  have hb' : GrowthBounds.ScaleAtLeast65536 b := hb
  have hn : Fintype.card (Fin (C.r 3)) ≤ b := by simpa using hr
  have hE := ZilberPink3.A.effective_bound_of_degree fx hM (hX D C) (Nat.add_le_add_right hn 2) (ZilberPink3.A.CoordinateRelationDegreeBound.mono hd (Nat.le_add_right b 2))
  have hTowerBound : (b + 2) ^ ZilberPink3.A.levelStepCount (Fintype.card (Fin (C.r 3))) + 1 ≤ GrowthBounds.E 1 b :=
    GrowthBounds.le_E_one_of_Le hb' (GrowthBounds.Le.add (GrowthBounds.Le.pow (GrowthBounds.Le.add (.pairSub le_rfl) .discriminant_estimates_le_bound)
      (GrowthBounds.Le.mul (GrowthBounds.Le.pow .discriminant_estimates_le_bound (GrowthBounds.Le.mul (GrowthBounds.Le.add (.pairSub hn) .discriminant_estimates_le_bound) (GrowthBounds.Le.add (.pairSub hn) .discriminant_estimates_le_bound)))
        (GrowthBounds.Le.pow (GrowthBounds.Le.add (.pairSub hn) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound))) .discriminant_estimates_le_bound)
  generalize (b + 2) ^ ZilberPink3.A.levelStepCount (Fintype.card (Fin (C.r 3))) = b₀ at hE hTowerBound
  have e : Fin (C.r 3) ≃ Fin (C.r 3) := Equiv.refl _
  have hn' : C.r 3 ≤ b := hr
  have f2 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (hFData x)
  have evenLinearForm : ∀ x, GrowthBounds.E 1 x ≤ f x := fun x => (tower_one_le_ack_six x).trans (hFData x)
  have x1 : δ + b ≤ GrowthBounds.E 1 (δ + b) := GrowthBounds.le_E 1 (δ + b)
  have hBZeroSuccLe : b₀ + 1 ≤ GrowthBounds.E 1 (δ + b) := hTowerBound.trans (GrowthBounds.E_mono 1 (Nat.le_add_left b δ))
  have hBLarge : 65536 ≤ b := hb
  generalize hx₀ : GrowthBounds.E 1 (δ + b) = x₀ at x1 hBZeroSuccLe
  have u := GrowthBounds.U.IterationCountBound.discriminant_estimates_le_bound (n := C.r 3) hb' hn' f1 f2 (show b ≤ x₀ by omega)
  have sY : ∀ W, Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W → W ⊆ D.X := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q cartanForm_map_one complement_mul_add theta_structure_properties using fun W (h : Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W) => GrowthBounds.U.IterationCountBound.cone2 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d →
      (∀ W, Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin (C.r 3)) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, EffectiveModularRelations.On2 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W}, p < r → ∃ F ∈ Fs, F ∈ r :=
    fun {d p} G a1 a2 a3 hMulLeftLe =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, hMulLeftLe W h l⟩⟩
  obtain ⟨t1, t2, hRelation⟩ := EffectiveModularRelations.primeFamilyBound_of_decomposition (EffectiveModularRelations.boundedPrimeDecomposition_of_lifts EffectiveModularRelations.kernel_generators EffectiveModularRelations.effective_relation_via_algebraic_closure) (C.r 3) x₀ ⊤ f
    (q '' {W | Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 cartanForm_map_one)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, hWProperty, hWBound⟩ := ex
      obtain ⟨τ, hτ⟩ := hWProperty.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := GrowthBounds.U.IterationCountBound.branchSpace fx hM hE (show b₀ + 1 ≤ d by omega) e hp hR hτ (sY _ hWProperty hτ) hWBound.le
        (theta_structure_properties _ hWProperty)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (complement_mul_add W h) (theta_structure_properties W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1_2, k2⟩, -⟩, ⟨σ, s1, s2⟩, hThetaSpec⟩ := hCoverExists d V' v1 (dimension_bound_of_tower_bound v3)
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2.totalDegree_le.trans k1_2)) (by omega) fun W h l => (theta_structure_properties W h Θ k k2).2 ?_
        have c1 : W ⊆ V' := GrowthBounds.U.IterationCountBound.subset_of_ideal_le v1.1 h.1.1 fun Q k a b => (theta_structure_properties W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine hThetaSpec W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (GrowthBounds.U.IterationCountBound.le_of_bounds (complement_mul_add W h) (theta_structure_properties W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2⟩, -⟩ := g1 P a
        exact (v2 P k k2).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1_2, k2⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (theta_structure_properties W h P k k2).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm (C.θ 3)) W → Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm (C.θ 3)) W' →
      GrowthBounds.U.IterationCountBound.Has2 (C.θ 3) e r W → GrowthBounds.U.IterationCountBound.Has2 (C.θ 3) e r W' → W = W' := fun a b c d =>
    (GrowthBounds.U.IterationCountBound.subset_of_ideal_le b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (GrowthBounds.U.IterationCountBound.subset_of_ideal_le a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W} := fun W h W' h' z =>
    eq h.1 h'.1 (theta_structure_properties W h) (z ▸ theta_structure_properties W' h')
  have hLeIterate : x₀ ≤ (fun e => GrowthBounds.E 1 (f e))^[b + 2] x₀ :=
    Function.monotone_iterate_of_id_le (f := fun e => GrowthBounds.E 1 (f e))
    (fun e => (f2 e).trans (GrowthBounds.le_E 1 _)) (Nat.zero_le (b + 2)) x₀
  have hIterateLe : (fun e => GrowthBounds.E 1 (f e))^[b + 2] x₀ ≤ f^[3 * b + 9] (δ + b) := by
    have h4 : x₀ ≤ f (δ + b) := by rw [← hx₀]; exact evenLinearForm _
    refine ((iterate_tower_comp_le_double f1 evenLinearForm (b + 2) x₀).trans ((f1.iterate _) h4)).trans ?_
    rw [← Function.iterate_succ_apply f]
    exact Function.monotone_iterate_of_id_le f2 (by omega) (δ + b)
  generalize hPos22 : (fun e => GrowthBounds.E 1 (f e))^[b + 2] x₀ = ω at u hLeIterate hIterateLe
  refine ⟨t1.of_finite_image inj, ?_, fun W h => ?_⟩
  · have := (inj.ncard_image.ge.trans t2).trans (u.trans hIterateLe)
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := GrowthBounds.U.IterationCountBound.branchSpace fx hM hE (show b₀ + 1 ≤ ω by omega) e (cartanForm_map_one W h) (EffectiveModularRelations.R.hasBoundedThetaRelations_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (hRelation _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (theta_structure_properties W h)
  · exact absurd (a3 _ W (sY W h) (complement_mul_add W h) (theta_structure_properties W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (theta_structure_properties W h) v2
    intro c
    obtain ⟨e', P, p1, p2, hStep16, transpose_mul_killingForm_comm⟩ := v3 c
    exact ⟨e', P, p1.trans (by exact_mod_cast hIterateLe), p2, hStep16, transpose_mul_killingForm_comm⟩

theorem level_three_domain_irreducible (al : PureShimura2.ThetaAlgebraicityFromTorsion) (lv : PureShimura2.F.CanonicalHeights2) (D : Datum2) (C : D.ThetaFamilyData) :
    Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm (C.θ 3)) D.X := by
  obtain ⟨B, -⟩ := C.base 3 (by norm_num) (by norm_num)
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : orbitSet (D.level2 3) (D.subspaceSlice ⊤ D.y₀) = D.X := by
    refine Set.Subset.antisymm ?_ fun x h => PureShimura2.PrimeFiltrationFamily.subset_arithmetic_saturation _ _ ⟨h, PureShimura2.L.mem_realSpan_top⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact PureShimura2.PrimeFiltrationFamily.arithmetic_action_mem_domain (((lv D 3).1 γ).1 a).1 b.1
  have h := (al D 3 _ _ _ (by norm_num) (by norm_num) B ⊤ D.y₀
    (PureShimura2.L.compatible_of_admissible ⟨x0, fun _ _ _ _ => trivial, PureShimura2.L.mem_realSpan_top⟩)).1
  rwa [e] at h

theorem iteration_count_bound (al : PureShimura2.ThetaAlgebraicityFromTorsion) (lv : PureShimura2.F.CanonicalHeights2) : IterationCountBound := iteration_count_of_irreducible_domain (level_three_domain_irreducible al lv)

end PureShimuraBounds2.U.CoordPolynomial
