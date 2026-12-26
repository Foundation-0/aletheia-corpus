/- Reading edition
Establishes basic properties of the arithmetic and modular actions, namely identity and
composition laws, orbit closure operations, preservation of canonical slices, and bounds
relating defects of special sets to dimension differences.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.Shimura.U.UltralimitsOfSpecialPointSystems

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 MixedDatum Siegel2.F Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}

theorem arithmetic_action_mul6 {n : ℕ} (γ δ : IntGL n) (y : Vec2 n ℝ) : act2 (δ * γ) y = act2 δ (act2 γ y) := by
  have : (δ * γ).1.map (Int.cast : ℤ → ℝ) = δ.1.map Int.cast * γ.1.map Int.cast := Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [act2, this, mulVec_mulVec]
theorem arithmetic_action_one4 {n : ℕ} (y : Vec2 n ℝ) : act2 1 y = y := by
  have : (1 : IntGL n).1.map (Int.cast : ℤ → ℝ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [act2, this, one_mulVec]
theorem action_one2 (x : B.P r) : modularAction 1 1 x = x := Prod.ext (MixedShimura2.arithmeticAction_one_apply _) (arithmetic_action_one4 _)
theorem actOn_mul (a : OptimalSubvarietyInputs) {γ γ' : Siegel2.SubFamily (g + r)} (h : MixedShimura2.FixesLowVectors γ) (h' : MixedShimura2.FixesLowVectors γ') (δ δ' : IntGL B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    modularAction (γ' * γ) (δ' * δ) x = modularAction γ' δ' (modularAction γ δ x) := Prod.ext (MixedShimura2.arithmeticAction_mul_apply a.G a.l h h' hx.1) (arithmetic_action_mul6 _ _ _)
theorem action_inv_cancel4 (a : OptimalSubvarietyInputs) {γ : Siegel2.SubFamily (g + r)} (h : MixedShimura2.FixesLowVectors γ) (δ : IntGL B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    modularAction γ⁻¹ δ⁻¹ (modularAction γ δ x) = x := by rw [← actOn_mul a h (MixedShimura2.fixes_low_inv a.l h) _ _ hx, inv_mul_cancel, inv_mul_cancel, action_one2]
theorem roundedWeight_le_scaled (lv : F.CanonicalHeights2) (D : Datum2) {M' : ℕ} (h : M' ∣ M) : D.level2 M ≤ D.level2 M' := fun γ u =>
  ((lv D M').1 γ).2 ⟨(((lv D M).1 γ).1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((((lv D M).1 γ).1 u).2 i j)⟩
theorem mem_orbit_hull {W : Set (B.P r)} {x : B.P r} (h : x ∈ W) : x ∈ levelOrbit M W := ⟨1, one_mem _, 1, one_mem _, x, h, (action_one2 x).symm⟩
theorem orbit_hull_mono {W W' : Set (B.P r)} (h : W ⊆ W') : levelOrbit M W ⊆ levelOrbit M W' := fun _ ⟨γ, a, δ, b, x, c, e⟩ => ⟨γ, a, δ, b, x, h c, e⟩
theorem exists_mutual_orbit_mem (a : OptimalSubvarietyInputs) {W : Set (B.P r)} (hW : W ⊆ B.X r) {z : B.P r} (h : z ∈ levelOrbit M W) : ∃ x ∈ W, x ∈ levelOrbit M {z} ∧ z ∈ levelOrbit M {x} :=
  let ⟨γ, u, δ, v, x, c, e⟩ := h
  ⟨x, c, ⟨γ⁻¹, inv_mem u, δ⁻¹, inv_mem v, z, rfl, by rw [e]; exact (action_inv_cancel4 a (MixedShimura2.fixes_low_of_mem_level_group a.l u) δ (hW c)).symm⟩, γ, u, δ, v, x, rfl, e⟩
theorem orbit_is_invariant_family (a : OptimalSubvarietyInputs) {W : Set (B.P r)} (hW : W ⊆ B.X r) : levelOrbit M (levelOrbit M W) ⊆ levelOrbit M W := by
  rintro _ ⟨γ, u, δ, v, _, ⟨γ', u', δ', v', x, c, rfl⟩, rfl⟩
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', x, c, (actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l u') (MixedShimura2.fixes_low_of_mem_level_group a.l u) _ _ (hW c)).symm⟩
theorem canonical_le_of_admissible (a : OptimalSubvarietyInputs) {l : B.L r} {x : B.P r} (h : IsAdmissibleExtension l x) (u : MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1) : specialHull 𝔲 x ≤ l :=
  ⟨sup_le (h.1.partner_le a.l) u, sInf_le ⟨h.2.2.1, h.2.2.2⟩⟩
theorem modular_action_preserves_canonical (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (hyPolar : MixedShimura2.Special2.depth4 𝔲) {γ : Siegel2.SubFamily (g + r)} (h : MixedShimura2.FixesLowVectors γ) {δ : IntGL B.D.n} (h' : δ ∈ B.D.level2 3)
    {x : B.P r} (hx : x ∈ B.X r) : modularAction γ δ x ∈ B.X r ∧ modularAction γ δ '' pairedLocus (specialHull 𝔲 x) x = pairedLocus (specialHull 𝔲 (modularAction γ δ x)) (modularAction γ δ x) ∧
      hFinMod (specialHull 𝔲 (modularAction γ δ x)) (modularAction γ δ x) = hFinMod (specialHull 𝔲 x) x := by
  obtain ⟨η, -, -, t1, t2⟩ := (trace_mul_neg g r B).1 γ h δ h'
  obtain ⟨l', -, -, -, hPointConsequences⟩ := t2 (specialHull 𝔲 x)
  obtain ⟨-, -, hZilberPink, hAllStatements, hBothFinite⟩ := hPointConsequences x (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 hyPolar x hx).1).1
  rw [hBothFinite 𝔲 rfl] at hZilberPink hAllStatements
  exact ⟨(t1 x hx).1, hZilberPink, hAllStatements⟩
theorem MixedDatum.BoxRow.move {l : B.L r} {ambientLie t} {x z : B.P r} {x'} (l1 : SpecialSubvarietyAxioms) (h : BoxRow l ambientLie t x x') (hz : z ∈ pairedLocus l x) : BoxRow l ambientLie t z x' :=
  ⟨((((l1 g r B).2 l x).2 h.1).2.2.1 z hz).1, ⟨h.2.1.1, by simpa using sub_mem h.2.1.2 hz.1.2⟩, h.2.2.1,
    ⟨h.2.2.2.1.1, by simpa using sub_mem h.2.2.2.1.2 hz.2.2⟩, h.2.2.2.2⟩

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {SpecialSet2 : Set A → Prop} (n1 : hNPos4) (no : NoetherianClosedSystem X 𝓕)
theorem defect_le_dim_sub3 {W Z : Set A} (h : SpecialSet2 Z) (s : W ⊆ Z) : sectionMassDefect X 𝓕 SpecialSet2 W ≤ dim X 𝓕 Z - dim X 𝓕 W :=
  sub_le_sub_right (by exact_mod_cast Nat.sInf_le (s := {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨Z, h, s, rfl⟩) _
include n1 no
theorem defect_eq_dim_sub_of_least {W Z : Set A} (h : IsLeast {Z | SpecialSet2 Z ∧ W ⊆ Z} Z) : sectionMassDefect X 𝓕 SpecialSet2 W = dim X 𝓕 Z - dim X 𝓕 W := by
  refine le_antisymm (defect_le_dim_sub3 h.1.1 h.1.2) (sub_le_sub_right ?_ _)
  obtain ⟨Z', u, v, e⟩ := Nat.sInf_mem (s := {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, Z, h.1.1, h.1.2, rfl⟩
  exact_mod_cast ((n1 A X 𝓕 no).2.2.2.1 _ _ (h.2 ⟨u, v⟩)).trans e.le
theorem exists_superset_mass_le (SpecialSet2 : Set A → Prop) {V W₀ : Set A} (h : Subvariety2 X 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ Optimal2 X 𝓕 SpecialSet2 V W ∧ sectionMassDefect X 𝓕 SpecialSet2 W ≤ sectionMassDefect X 𝓕 SpecialSet2 W₀ := by
  have hDimBddAbove : BddAbove (dim X 𝓕 '' {W | Subvariety2 X 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ sectionMassDefect X 𝓕 SpecialSet2 W ≤ sectionMassDefect X 𝓕 SpecialSet2 W₀}) :=
    ⟨dim X 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 A X 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨hWidthBound, periodVector3, cube_apply_eq_zero, hValueLeInitial⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) hDimBddAbove
  refine ⟨W, periodVector3, ⟨hWidthBound, cube_apply_eq_zero, fun W' u v w => lt_of_le_of_lt hValueLeInitial (not_le.1 fun z => ?_)⟩, hValueLeInitial⟩
  exact absurd (((n1 A X 𝓕 no).2.2.2.2 W hWidthBound).2 W' u v) (not_lt.2 ((le_csSup hDimBddAbove ⟨W', ⟨u, periodVector3.trans v.le, w, z⟩, rfl⟩).trans e.ge))
end

theorem SpecialPointSystem.exists_trdeg_zero_mem_locus (G : MixedShimura2.GeometricAndArithmeticHypotheses) (k : MixedShimura2.Inputs2) (S : SpecialPointSystem) {p : S.A} (hp : p ∈ S.X) : ∃ w ∈ S.projectiveLocus AlgNumbers p, S.thetaRatioTrDeg w = 0 := by
  classical
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (S.model.ne p hp)
  obtain ⟨T, hT, h0⟩ := S.model.ratIndicator p hp
  obtain ⟨e, he⟩ := G.f.hFiniteImageEmbed (Finset.univ.image (embed2 S.θ c₀ p))
  have m : ∀ c, embed2 S.θ c₀ p c ∈ Subfield.closure ((Finset.univ.image (embed2 S.θ c₀ p) : Finset ℂ) : Set ℂ) := fun c =>
    Subfield.subset_closure (by simp)
  obtain ⟨x, x1, hPointAux, L, f1, -, f2⟩ := he _ (embed2 S.θ c₀ p) c₀ 1 (∏ i ∈ T, MvPolynomial.X i) (div_self hc)
    ⟨⊥, inferInstance, by simp, fun c c' => IntermediateField.algebraMap_mem _ (⟨_, div_mem (m c') (m c)⟩ : Subfield.closure _)⟩
    (MixedShimura2.over_finset_prod AlgNumbers T) (by
      simp only [map_prod, eval_X, embed2]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 h0 i hi) hc)
  have z : ∀ P, MixedShimura2.Over AlgNumbers P → eval (embed2 S.θ c₀ p) P = 0 → eval x P = 0 := fun P o u => x1 P (Ideal.subset_span ⟨o, u⟩)
  have hHomogeneousVanishing : ∀ j (P : MvPolynomial S.κ ℂ), P.IsHomogeneous j → MixedShimura2.Over AlgNumbers P → eval (S.θ p) P = 0 → eval x P = 0 := fun j P u o v =>
    z P o (by rw [MixedShimura2.normalized_coords_eq_inv_smul, MixedShimura2.toFiltration_smul2 u, v, mul_zero])
  obtain ⟨w, hWidthBound, periodVector3, cube_apply_eq_zero⟩ := MixedShimura2.exists_point_of_vanishing_relations (c₀ := c₀) S.model S.derivation_div_self_sub
    (by
      have := z (MvPolynomial.X c₀ - 1) (MixedShimura2.over_iff_exists_map.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩) (by simp [embed2, show S.θ p c₀ ≠ 0 from hc])
      rwa [map_sub, eval_X, map_one, sub_eq_zero] at this)
    ⟨T, hT, by simpa only [map_prod, eval_X] using hPointAux⟩ fun j P u o v => hHomogeneousVanishing j P u o (v p hp)
  refine ⟨w, ⟨hWidthBound, ?_⟩, (MixedShimura2.ratio_rank_zero_iff_ratios_mem k.hRK (S.model.ne w hWidthBound)).2 fun c i => ?_⟩
  · rintro _ ⟨j, P, u, o, rfl⟩ v
    have := hHomogeneousVanishing j P u o v
    rw [← cube_apply_eq_zero, MixedShimura2.normalized_coords_eq_inv_smul, MixedShimura2.toFiltration_smul2 u] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero periodVector3))
  · have e1 : S.θ w i / S.θ w c = x i / x c := by rw [← cube_apply_eq_zero]; exact (div_div_div_cancel_right₀ periodVector3 _ _).symm
    have al : IsAlgebraic (⊥ : Subfield ℂ) (x i / x c) :=
      (IsAlgebraic.of_finite (⊥ : Subfield ℂ) (⟨_, f2 c i⟩ : L)).algebraMap
    rw [e1]
    exact MixedShimura2.mem_alg_closed_of_is_algebraic (al.ringHom_of_comp_eq (Subfield.inclusion (bot_le (a := AlgNumbers))) (RingHom.id ℂ) (RingHom.injective _) rfl)
end MixedShimura3
