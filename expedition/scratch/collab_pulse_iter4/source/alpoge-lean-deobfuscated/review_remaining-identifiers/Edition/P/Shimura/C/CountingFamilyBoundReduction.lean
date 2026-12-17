/- Reading edition
Combines slice containment, dimension identities and approximation inputs to reduce
counting bounds for points of bounded height to the family bound statement.
-/

import P.Shimura.C.CurvesFromLargeCounts

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 MixedShimura3.L MixedDatum Siegel2.F Matrix Metric MvPolynomial
open Siegel2 (NonzeroScalarProportional HasTranscendenceDegreeAtMost)
open MixedShimura2 (modular_uniform_below_budget FixesLowVectors EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2 toFiltration_smul2)
open MixedShimura2.N (subset_of_closed6 mem_closed_of_proportional projectively_equivalent_symm monomial_map_apply)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {κ κ' S : Type} (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (h3 : 3 ∣ M)
include a x₀ trace_mul_neg l1 h3

theorem eval2 (routing_lower_bound : SpecialLocalParametrization) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (hyPolar : MixedShimura2.Special2.depth4 𝔲) {l : B.L r} {z : B.P r} (n : TorsionMatrixCompatibility l z) (s : pairedLocus l z ⊆ toFamily2 M 𝔲 z) :
    pairedLocus l z ⊆ pairedLocus (specialHull 𝔲 z) z := by
  obtain ⟨⟨Ω, Φ, c1, c2, hOmega, -, hOmegaAux, hOmegaLast, -⟩, -⟩ := routing_lower_bound g r B l z n
  obtain ⟨n1, hNTwo, -⟩ := ((l1 g r B).2 _ _).2 n
  have := countable_group_pairs (B := B) (r := r)
  have t := fun (γ : Siegel2.SubFamily (g + r) × IntGL B.D.n) (h : FixesLowVectors γ.1 ∧ γ.2 ∈ B.D.level2 3) => modular_action_preserves_canonical trace_mul_neg l1 hyPolar h.1 h.2 (hNTwo n1)
  obtain ⟨_, ⟨γ, u, rfl⟩, v⟩ := exists_singleton_norm_lower_bound g r B _ Ω Φ ((fun γ : Siegel2.SubFamily (g + r) × IntGL B.D.n => modularAction γ.1 γ.2 '' pairedLocus (specialHull 𝔲 z) z) ''
    {γ | FixesLowVectors γ.1 ∧ γ.2 ∈ B.D.level2 3}) c1 (c2.isConnected ⟨0, hOmega⟩) hOmegaLast (hOmegaAux.le.trans hNTwo) ((Set.to_countable _).image _)
    (Set.forall_mem_image.2 fun γ u => ⟨_, _, (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 hyPolar _ (t γ u).1).1).1, (t γ u).2.1⟩)
    ⟨0, hOmega, Filter.eventually_of_mem (c1.mem_nhds hOmega) fun w m => let ⟨γ, u, δ, v, p, o, e⟩ := s (hOmegaAux.le ⟨w, m, rfl⟩)
      ⟨_, ⟨(γ, δ), ⟨MixedShimura2.fixes_low_of_mem_level_group a.l u, roundedWeight_le_scaled x₀.lv _ h3 v⟩, rfl⟩, p, o, e.symm⟩⟩
  replace v := (hOmegaAux.ge.trans v).trans (t γ u).2.1.le
  exact v.trans (target_matches a l1 hyPolar (t γ u).1 (v n1) (t γ u).2.2.le).le

theorem top [Fintype κ] {c₀ 𝒯} (hg : MixedShimura2.Good g M c₀ 𝒯) (D : MixedShimura2.AsympMonotone g r M 𝔲) {θ : Vec2 B.D.n ℝ → κ → ℂ} (n0 : ∀ y ∈ B.D.X, θ y ≠ 0)
    (M0 : 0 < M) {Θ : B.P r → κ' → ℂ} (normExponent : ∀ x ∈ B.X r, ∀ z ∈ B.X r, NonzeroScalarProportional (Θ x) (Θ z) ↔ z ∈ levelOrbit M (pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) x))
    (hDimEq17 : ∀ p ∈ B.X r, dim (B.X r) (coordForm Θ) (toFamily2 M 𝔲 p) + Module.finrank ℚ 𝔲 = hFinMod (specialHull 𝔲 p) p)
    (cl : ∀ W, Closed2 (B.X r) (coordForm Θ) W → Closed2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) W)
    (co : ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, IsZeroLocusCorrespondence (B.X r) (coordForm Θ) fun x z => x ∈ B.X r ∧ z = modularAction γ δ x)
    (ju : ∀ V (Z : MixedShimura2.coefficientSpace g r M 𝔲) (x : ℂ → B.P r), Closed2 (B.X r) (coordForm Θ) V → LocalModelGrowth x → (x 0).1 ∈ Z.CoordPolynomial →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, TorsionMatrixCompatibility l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) →
        HasTranscendenceDegreeAtMost (1 + hFinMod (l ⊓ specialHull 𝔲 (x 0)) (x 0)) fun t => lexKey (x t)) → IsOptimalAt (B.X r) Θ (toFamily2 M 𝔲) V (x 0))
    {PP c} (red : ∀ z ∈ B.X r, ∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, LevelFunction PP c (modularAction γ δ z)) {Q : S → ℕ → B.P r → Prop}
    (hC : densityProperty (stateAt (MixedShimura2.co M) θ) 𝔲 PP c Q) (e : ℕ) {V} (hV : Closed2 (B.X r) (coordForm Θ) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s (k N : ℕ) (Y : ℝ) (F : Finset (B.P r)), 1 ≤ Y → N ≤ Y → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (coordForm Θ) (toFamily2 M 𝔲 p) = k ∧
      ∀ z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p, ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, Q s ((N + 2) ^ (e + 1)) (modularAction γ δ z)) →
      (∀ p ∈ F, ∀ q ∈ F, NonzeroScalarProportional (Θ p) (Θ q) → p = q) → C * Y ^ ε < F.card → ∃ p ∈ F, IsOptimalAt (B.X r) Θ (toFamily2 M 𝔲) V p := by
  classical
  have hModel := a.b.hMLeB2 g r M c₀ 𝒯 hg
  have tr : ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, ∀ W, Closed2 (B.X r) (coordForm Θ) W → Closed2 (B.X r) (coordForm Θ) (modularAction γ δ '' W) ∧
      (Subvariety2 (B.X r) (coordForm Θ) W → Subvariety2 (B.X r) (coordForm Θ) (modularAction γ δ '' W)) ∧
        dim (B.X r) (coordForm Θ) (modularAction γ δ '' W) = dim (B.X r) (coordForm Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.hFixedTR _ _ _ _ (co γ i δ d)).2 W hW
    rw [show relImage (fun x z => x ∈ B.X r ∧ z = modularAction γ δ x) W = modularAction γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (subset_of_closed6 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => modular_action_preserves_canonical (γ := γ) (δ := δ) (x := x) (B := B) trace_mul_neg l1 D.symm i d h
  obtain ⟨Γ, hΓ⟩ := hModel.fin
  obtain ⟨T, t1, t2⟩ := exists_finite_coset_reps (roundedWeight_le_scaled x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := a.b.degBound3 g r M c₀ 𝒯 hg 𝔲 D
  let J := {i : (Siegel2.SubFamily (g + r) × IntGL B.D.n) × MixedShimura2.coefficientSpace g r M 𝔲 | i ∈ ((Γ : Set _) ×ˢ T) ×ˢ 𝒮 ∧ FixesLowVectors i.1.1 ∧ i.1.2 ∈ B.D.level2 3}
  have : Fintype J := (((Γ.finite_toSet.prod t1).prod s0).subset fun _ h => h.1).fintype
  choose Z hDataZ using fun i : J => MixedShimura2.N.exists_model_stable_under_translate a.G a.l hModel i.1.2 i.2.2.1
  choose f f1 f2 using fun i : J => MixedShimura2.N.exists_finite_homogeneous_defining_set (stateAt (MixedShimura2.co M) θ) {z ∈ modularAction i.1.1.1 i.1.1.2 '' V | z.1 ∈ (Z i).Z}
  choose C hC using fun i : J => hC (f i) (ε / (e + 1 : ℕ)) (fun P m => (f1 i P m).1) (by positivity)
  refine ⟨|∑ i, C i| * 3 ^ ε, fun s k N Y F hY hYAux h1 h2 h4 => ?_⟩
  obtain ⟨i, F', u1, hF3, hFAux⟩ := MixedShimura2.N.exists_subset_card_gt_of_cover (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (ε / (e + 1 : ℕ))) C (fun i p => ∃ q ∈ B.X r,
      NonzeroScalarProportional (Θ p) (Θ q) ∧ hFinMod (specialHull 𝔲 q) q = hFinMod (specialHull 𝔲 p) p ∧ (modularAction i.1.1.1 i.1.1.2 q).1 ∈ (Z i).CoordPolynomial ∩ (Z i).Z ∧
        LevelFunction PP c (modularAction i.1.1.1 i.1.1.2 q) ∧ Q s ((N + 2) ^ (e + 1)) (modularAction i.1.1.1 i.1.1.2 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := subset_of_closed6 hV a1
    obtain ⟨W, b1, b2⟩ := s1 _ m.1
    obtain ⟨first_index_card_le_two_pow_T, -, -, _, -, hNormPowBound2⟩ := s2 W _ b2
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ : ∃ z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p, z.1 ∈ W.Z := ⟨(_, p.2), ⟨(((a.l.hMatrixInput g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (hNormPowBound2.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => LinearGroup.prob B.e (B.π τ) p.2)
        (by ext i j; simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul])) (PrimeFiltrationFamily.mem_own_lie_domain (paired_point_mem_domain m))⟩, (hNormPowBound2.self_of_nhdsWithin m.1).2⟩
    obtain ⟨hFirst, -, hLast⟩ := vertical_locus_preserves_hull_and_dim a l1 D.symm m hOneLeZ2
    obtain ⟨γ, g1, δ, g2, hComp10⟩ := red z hFirst
    obtain ⟨⟨γ', hComp11, hSizeBound, hGLe⟩, δ', hDoubleG, hDoubleBound, hDelta⟩ := And.intro (hΓ γ g1).2 (t2 δ g2)
    obtain ⟨cartanForm_map_one, -, complement_mul_add⟩ := mm _ (MixedShimura2.fixes_low_of_mem_level_group a.l hGLe) _ (roundedWeight_le_scaled x₀.lv _ h3 hDelta) z hFirst
    have hW2 := hDataZ ⟨((γ', δ'), W), ⟨⟨hComp11, hDoubleG⟩, b1⟩, hSizeBound, hDoubleBound⟩ _ hGLe _ ⟨first_index_card_le_two_pow_T hOneLeZ2.1, dvd_of_hat_eq_zero⟩
    refine ⟨⟨((γ', δ'), W), ⟨⟨hComp11, hDoubleG⟩, b1⟩, hSizeBound, hDoubleBound⟩, _, cartanForm_map_one, (normExponent p m _ cartanForm_map_one).2 ⟨_, hGLe, _, hDelta, z, hOneLeZ2, rfl⟩, complement_mul_add.trans hLast, ?_⟩
    rw [← actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l hGLe) hSizeBound _ _ hFirst]
    refine ⟨hW2, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨hComp10, a3 z hOneLeZ2 γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc,
        ← Real.mul_rpow (by positivity) (by linarith)]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le) (by positivity)
        (abs_nonneg _)) h4)
  choose! q cartanForm_map_one complement_mul_add hW2 hPair7 hPMem11 hDepthLe using hF3
  obtain ⟨hFirst2, hSecond⟩ := i.2.2
  have hPm := fun p m => h1 p (u1 m)
  obtain ⟨x, v1, v2, v3, hScaleEq22⟩ := hC i s (k + Module.finrank ℚ 𝔲) _ (F'.image fun p => modularAction i.1.1.1 i.1.1.2 (q p)) (Nat.one_le_pow _ _ (by omega))
    (Finset.forall_mem_image.2 fun p m => ⟨hPMem11 p m, fun P o => (f1 i P o).2 _ ⟨⟨_, mem_closed_of_proportional hV (hPm p m).1 (cartanForm_map_one p m) (complement_mul_add p m), rfl⟩, (hPair7 p m).2⟩,
      by rw [(mm _ hFirst2 _ hSecond _ (cartanForm_map_one p m)).2.2, hW2 p m, ← hDimEq17 p (subset_of_closed6 hV (hPm p m).1), (hPm p m).2.1], hDepthLe p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, hB, b1⟩ := complement_mul_add p hp
        obtain ⟨b', b2, first_index_card_le_two_pow_T⟩ := projectively_equivalent_symm (complement_mul_add p' hp')
        rw [← action_inv_cancel4 a hFirst2 i.1.1.2 (cartanForm_map_one p' hp'), ← show _ = modularAction _ _ (q p') from e, action_inv_cancel4 a hFirst2 _ (cartanForm_map_one p hp), b1, smul_smul] at first_index_card_le_two_pow_T
        exact ⟨_, mul_ne_zero b2 hB, first_index_card_le_two_pow_T⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ hFirst2 _ hSecond V hV).1
  obtain ⟨W, hWidthBound, periodVector3, hTernary, hW3, hWAux⟩ := ju _ (Z i) x c1 v1 (e0 ▸ (hPair7 p m).1) (fun t o => by
    have k := f2 i _ (v3 t o)
    have y := mem_X2 v1 t o
    obtain ⟨𝓕, hF2, y2⟩ := cl _ c1
    obtain ⟨j, hJ⟩ := Function.ne_iff.1 (n0 _ y.2)
    refine ⟨y2.ge ⟨y, fun f hf => ?_⟩, y.1, funext fun n => ?_⟩
    · obtain ⟨n, P, hBound51, -, rfl⟩ := hF2 hf
      exact k P n hBound51 fun T hT => (y2.le hT.1).2 _ hf
    have hBound51 := (isHomogeneous_monomial (1 : ℂ) ((Z i).deg n)).sub (isHomogeneous_monomial 1 rfl)
    have hTheta : ∀ z : B.P r, stateAt (MixedShimura2.co M) θ z ∘ (·, j) = θ z.2 j • MixedShimura2.co M z.1 := fun z => funext fun _ => mul_comm _ _
    have := k _ _ (hBound51.rename_isHomogeneous (f := (·, j))) fun T hT => by
      rw [eval_rename, hTheta, toFiltration_smul2 hBound51, map_sub, ← monomial_map_apply, ← monomial_map_apply, hT.2.2, sub_self, mul_zero]
    rw [eval_rename, hTheta, toFiltration_smul2 hBound51, map_sub, ← monomial_map_apply, ← monomial_map_apply] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hJ))) hScaleEq22
  obtain ⟨-, b1, b2⟩ := tr _ (MixedShimura2.fixes_low_inv a.l hFirst2) _ (inv_mem hSecond) W hWidthBound.1
  have pm := subset_of_closed6 hV (hPm p m).1
  refine ⟨p, u1 m, _, b1 hWidthBound, mem_closed_of_proportional (b1 hWidthBound).1 ⟨_, periodVector3, e0 ▸ action_inv_cancel4 a hFirst2 _ (cartanForm_map_one p m)⟩ pm (projectively_equivalent_symm (complement_mul_add p m)),
    Set.image_subset_iff.2 fun z o => (hTernary o).elim fun z' h => ?_, hW3.trans b2.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, action_inv_cancel4 a hFirst2 _ (subset_of_closed6 hV h.1)]
    exact h.1
  · obtain ⟨first_index_card_le_two_pow_T, -, hNormPowBound2⟩ := mm _ (MixedShimura2.fixes_low_inv a.l hFirst2) _ (inv_mem hSecond) z (subset_of_closed6 hWidthBound.1 o)
    have hMm := (mm _ hFirst2 _ hSecond _ (cartanForm_map_one p m)).2.2
    rw [e0] at hMm
    have := And.intro (And.intro (hDimEq17 _ first_index_card_le_two_pow_T) (hDimEq17 z (subset_of_closed6 hWidthBound.1 o))) (And.intro (And.intro (hDimEq17 p pm) (hDimEq17 _ (subset_of_closed6 hWidthBound.1 periodVector3)))
      (And.intro (hWAux z o) (hW2 p m)))
    omega
omit trace_mul_neg l1 h3

theorem counting_family_reduction (y₀ : AuxiliaryConstructionInputs) (routing_lower_bound : SpecialLocalParametrization) (finite_integralChange_cover : integralBaseChangeFinite) (product_integralChange_input : integralChangeProduct) : CountingAndFamilyBoundReduction := fun am trace_mul_neg _ l1 exists_singleton_norm_lower_bound normExponent quadratic_limit_of_bounded_defect al two ju cn => by
  have key : ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∀ r 𝔲 (D : MixedShimura2.AsympMonotone g r M 𝔲), 3 ∣ M → ∀ (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (al g)) (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (normExponent g) (quadratic_limit_of_bounded_defect g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨normExponent, quadratic_limit_of_bounded_defect⟩, ju⟩ r 𝔲 D h3 B κ _ θ hTheta2 hb => show (∀ V (ε : ℝ), Closed2 (B.X r) (coordForm (stateAt D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (coordForm (stateAt D.θ θ)) (toFamily2 M 𝔲 p) = k ∧
          MixedShimura2.Special2.smallAdmissibleCorrespondence 𝔲 N s.1 p.1 ∧ levelPowerOperator B.E N (B.flipFirstBlock p) (B.flipFirstBlock s)) → (∀ p ∈ F, ∀ q ∈ F, NonzeroScalarProportional (stateAt D.θ θ p) (stateAt D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, IsOptimalAt (B.X r) (stateAt D.θ θ) (toFamily2 M 𝔲) V p) ∧ largeCountForcesFamily (B.X r) (stateAt D.θ θ) (toFamily2 M 𝔲) (KernelTestBounds M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, LevelFunction PP (min c₀ c₁) (modularAction γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.hSymmetricInput g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => MixedShimura2.N.integralChange_mono_const c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.hSubstitutionInput _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, cartanForm_map_one, complement_mul_add⟩ := quadratic_limit_of_bounded_defect r 𝔲 D h3 B κ θ hTheta2 hb
    have hTop := fun S Q => top (S := S) (Q := Q) a x₀ trace_mul_neg l1 h3 hg D hb.model.ne M0 (normExponent r 𝔲 D h3 B κ θ hTheta2 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ hTheta2 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((cartanForm_map_one ⊤).1 W).1 h).1) complement_mul_add (ju r 𝔲 D h3 B κ θ hTheta2 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := exists_degree_bound a l1 D.symm x₀ y₀ trace_mul_neg two q
      refine (hTop _ _ (curveFromCount_of_product_approx a x₀ l1 D.symm q y₀ two (a.b.hMLeB2 g r M _ _ hg) hb fun β _ δ ε hε => localApprox_product_levels a x₀ l1 routing_lower_bound c0 hε finite_integralChange_cover product_integralChange_input q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, hScaleEq22, hUCondition, v6, hVConclusion⟩ := hF p m
      exact (nb _ s hs p (subset_of_closed6 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, hScaleEq22, hUCondition, Nat.cast_le.2 (Nat.le_floor v6), hVConclusion⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, mono7 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (hTop _ _ (curveFromCount_of_localApprox a l1 D.symm fun β _ δ ε hε => localApprox_of_level c0 hε finite_integralChange_cover cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, hScaleEq22⟩ := hF p m
    obtain ⟨hOneLeZ2, dvd_of_hat_eq_zero, -⟩ := vertical_locus_preserves_hull_and_dim a l1 D.symm (subset_of_closed6 hV v) u
    rw [toFamily2, ← dvd_of_hat_eq_zero] at hScaleEq22
    obtain ⟨γ₀, g1, δ₀, g2, w, hComp10, hComp11⟩ := hScaleEq22.le (mem_orbit_hull ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z hOneLeZ2).1).1).1)
    obtain ⟨hWidthBound, periodVector3, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w hComp10
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((trace_mul_neg g r B).1 γ₀ (MixedShimura2.fixes_low_of_mem_level_group a.l g1) δ₀ (roundedWeight_le_scaled x₀.lv _ h3 g2)) ((trace_mul_neg g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, hRefinedCondition, hRefinedConclusion⟩ := t' l'
    obtain ⟨hTransformedMem, hTransformedCondition, hTransformedSpec, -⟩ := t2 w hWidthBound
    rw [← show z = modularAction γ₀ δ₀ w from hComp11] at hTransformedMem hTransformedCondition hTransformedSpec
    obtain ⟨-, t8, t9, -⟩ := hRefinedConclusion z hTransformedMem
    refine ⟨l'', t8 (hTransformedCondition ((((L _ _).1 v2).2 w).1 hComp10)), mono7 (hRefinedCondition _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (eval2 a x₀ trace_mul_neg l1 h3 routing_lower_bound exists_singleton_norm_lower_bound D.symm hTransformedMem (hTransformedSpec.ge.trans ?_))).trans (modular_action_preserves_canonical trace_mul_neg l1 D.symm i d hOneLeZ2).2.1.le)⟩
    rintro _ ⟨o, hOMem, rfl⟩
    exact hScaleEq22.ge ⟨γ₀, g1, δ₀, g2, o, periodVector3.le hOMem, rfl⟩
  exact ⟨fun g => EventuallyOnPositiveMultiples.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => EventuallyOnPositiveMultiples.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩

end MixedShimura3.J
