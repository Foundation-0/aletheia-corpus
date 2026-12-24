/- Reading edition
Combines a minimal subspace span bound with a torsion level bound and two further inputs
to derive a lattice statement for the base point and arithmetic group.
-/

import P.PureShimura.S.SpecialSetsAndPartnerMembership
import P.PureShimura.G.GraphSpecialPointFiniteness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open Siegel4.FiniteIndexZilberPink (subset_of_closed3)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} (v : Environment) (ar : IsArithmeticSubgroup D.L D.y₀ Γ)
include v ar

theorem lattice_statement_of_bounds (hProd5 : GaloisEquivThetaRatios) (formChar : HasFrameModularForms) (ms : PartnerRowSpanBound) {S : Scheme2} (hcLe2 : torsionLevelFromThreeBounds S) : FiniteGraphPointOrbits D.L D.y₀ Γ := fun c s d x i => by
  classical
  have a := grading_rep v ar
  obtain ⟨u, p, q⟩ := exists_separating_family_of_codes v formChar a.g1 c
  obtain ⟨t, r⟩ := exists_degree_one_witness v formChar a.g1 c i
  obtain ⟨E, e, h⟩ := posDef_succ_smul_sub_of_form_le D D
  obtain ⟨Δ, g, b⟩ := exists_product_arithmetic_subgroup h v ar ar
  obtain ⟨m, ga⟩ := is_galois_of_algebraic_alg_closed v hProd5 b (separatingFamily_product v h g p) ms hcLe2 (s ∪ t)
  replace b := grading_rep v b
  have up : ∀ {s' : Finset ℂ} {d' y}, c.IsDefinedOverDegree s' d' y → s' ⊆ s ∪ t → d' ≤ d + 1 → HasBoundedDuplicationModel (s ∪ t : Finset ℂ) (d + 1) (u y) := fun w l l' =>
    (boundedDuplication_of_supportDegree (p.ne _ w.1) ((q _ _ _).1 w).2).imp fun _ o => ⟨o.1.trans l', fun σ f => o.2 σ fun z k => f z (l k)⟩
  have cp := fun T (k : IsSpecialSet E.L E.y₀ Δ T) => (v.n1 _ _ _ a.n).2.1 _ (closed_fiber_slice h v g a b ((b.snd v).1 T k).1 i)
  refine ⟨_, ((((finite_bounded_generated_subspaces E.n (((d + 1) * (d + 1) + 2) ^ m)).image fun U => orbitSet Δ (domain2 E.L E.y₀ U)).inter_of_left
    {T | IsSpecialSet E.L E.y₀ Δ T}).biUnion fun T k => (cp T k.2).1).image fun Y => Classical.epsilon (· ∈ Y), fun y j w => ?_⟩
  have z := (concat_mem_domain_iff h x y).2 ⟨i, w.1⟩
  obtain ⟨γ, o, k⟩ := ga _ _ z ((funext (product_theta_concat_apply u u)).symm ▸ boundedDuplication_tensor (up r Finset.subset_union_right le_add_self)
    (up w Finset.subset_union_left le_self_add))
  have z' := L.admissible_minimal_subspace (arithmeticAction_mem_of_terms v.lv (b.g1 o) z)
  have l := b.exists_local_minimal_denominator v z
  have l' := b.exists_local_minimal_denominator v z'.1
  have f := (l'.2 ⟨l.1.1, b.inv2 ((b.snd v).1 _ l.1.1).1 o l.1.2⟩).antisymm (l.2 ⟨l'.1.1,
    (congrArg (· ∈ _) (arithmetic_action_inv_apply2 γ _)).mp (b.inv2 ((b.snd v).1 _ l'.1.1).1 (inv_mem o) l'.1.2)⟩)
  obtain ⟨Y, hOneLeY, y2⟩ := (cp _ l.1.1).2.le l.1.2
  obtain ⟨G, g1, g2, hGSpec⟩ := change_support_weight_bound h v g a b l.1.1 hOneLeY.1.1 hOneLeY.1.2 y2
  have hSdEq : E.sd (hJT e x y) = _ := (b.finite_orbit_dim_eq _ _ (L.compatible_of_admissible (L.admissible_minimal_subspace z))).2.symm.trans
    ((congrArg _ g2).trans ((b.finite_orbit_dim_eq _ _ (L.compatible_of_admissible g1)).2.trans (weight_product_eq_add h g1)))
  have hPairSpec := sd_product_le_of_partner h i w.1 j
  have hSdLe : D.sd x ≤ _ := periodCoordinate_mono (partner_le_of_admissible (admissible_firstProj h g1))
  have hTrans := (dim_mono9 v.n1 a.n hGSpec).trans (a.finite_orbit_dim_eq _ _ (secondSlice_fiber_eq h g1).1).2.le
  obtain ⟨β, hBetaBound, _, rfl, hBetaMem⟩ := (eq_of_subset_of_dim_le v.n1 a.n (a.point2 w.1).1 hOneLeY.1.1 (a.orbitSet_subset_of_closed hOneLeY.1.1.1 (singleton_subset_iff.2 y2))
    (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) hOneLeY.1.1.2.1)
  exact ⟨β, hBetaBound, Y, mem_biUnion ⟨⟨_, k, (congrArg (orbitSet Δ) (admissible_compatible_and_domain_eq z').2).trans f⟩, l.1.1⟩ hOneLeY, hBetaMem⟩
theorem finiteOptimal_of_uniform (h : OptimalFiniteness D.L D.y₀ Γ) : UniformMaximalSpecialCount D.L D.y₀ Γ := fun δ => (h.2 δ).imp fun C c V u => by
  have a := grading_rep v ar
  replace c := (c V u).1
  unfold Optimal2 sectionMassDefect at c
  unfold dim chains2 Subvariety2 at c ⊢
  rw [a.e] at c ⊢
  change {W | Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) V W}.encard ≤ C at c
  refine ⟨c.trans' (encard_le_encard fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩), fun S w
    (d : Siegel2.F.dim D.X (adjugateTracePairing D Γ) V = 1) s => ⟨_, (encard_image_le (fun Y => Classical.epsilon (· ∈ Y)) _).trans c,
      fun T t (l : Siegel2.F.dim D.X (adjugateTracePairing D Γ) T + 2 ≤ Siegel2.F.dim D.X (adjugateTracePairing D Γ) S) J j => ?_⟩⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := defect_le_dim_sub2 (X := D.X) (𝓕 := adjugateTracePairing D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨eq_of_subset_of_dim_le v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [defect_eq_of_isLeast v.n1 a.n t]
    omega
  · obtain ⟨p1, p2⟩ := a.point2 (subset_of_closed3 w.1 j.1)
    obtain ⟨γ, g, _, rfl, z⟩ := Classical.epsilon_spec (p := (· ∈ orbitSet Γ {J})) p1.2.1
    refine ⟨γ, g, _, ⟨p1, a.orbitSet_subset_of_closed w.1 (singleton_subset_iff.2 j.1), fun W i k k' => ?_⟩, z⟩
    have := ((v.n1 _ _ _ a.n).2.2.2.2 _ p1).2 W i k
    have := defect_le_dim_sub2 (X := D.X) (𝓕 := adjugateTracePairing D Γ) t (a.orbitSet_subset_of_closed ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [eq_of_subset_of_dim_le v.n1 a.n i w k' (by omega), defect_eq_of_isLeast v.n1 a.n s]
    omega

end PureShimura2.FiniteCoords
