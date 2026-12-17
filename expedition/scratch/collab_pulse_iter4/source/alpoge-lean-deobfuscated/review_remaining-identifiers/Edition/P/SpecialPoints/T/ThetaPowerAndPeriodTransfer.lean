/- Reading edition
Establishes proportionality from equal-degree products and compatibility of theta powers,
then combines period estimates under the domain lifting hypothesis.
-/

import P.SpecialPoints.A.ArithmeticBoundsForIntegralDescent
import P.SpecialPoints.P.PeriodAndThetaTransferConditions
import P.SpecialPoints.E.ExplicitBoundAssembly
import P.SpecialPoints.T.ThetaCharacterModularDescent
import P.PureShimura.G.GrowthClassesForPeriodForms
import P.PureShimura.C.CongruenceIndexAndProjectiveAssembly
import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 Matrix MvPolynomial PureShimuraBounds2.B Setup6
open Siegel2 (CoordinateFamily diagonal_equalizer_stable CongruentMod NonzeroScalarProportional thetaConstantAtLevel LayeredIndex)
open GrowthBounds (E)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2)
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
theorem monotone_iterate (j : ℕ) : Monotone (A j) := by unfold A; exact (ack_mono_right 6).iterate j
theorem hPartitionSplit {R a j k x : ℕ} (exists_model_with_given_periods : ScaleAtLeast65536 R) (h : a ≤ E j x) (u : x ≤ A k R) (l : j ≤ 999 := by decide) : a ≤ A (3 + k) R :=
  (le_triple_iterate_of_tower_bound (hundred_le_lam exists_model_with_given_periods) (h.trans (GrowthBounds.E_mono j u)) l).trans_eq A_comp_eq_add
theorem subgroup_bound_of_level_three_le {D : Datum2} {Λ s} (l : Λ ≤ D.level2 3) (h : Index2 D.L D.y₀ Λ s) : SubdataAndModularForms.GradingRep D Λ s := by
  obtain ⟨-, T, t1, t2⟩ := h
  choose f f1 f2 using fun q : D.level2 3 ⧸ Λ.subgroupOf (D.level2 3) => t2 _ (ModularFunctionBounds.GradedRelations.isAut_unipotent_real q.out.2)
  have i : Function.Injective fun q => (⟨f q, f1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (f2 q)) (f2 q')
    rw [show f q = f q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact q.out_eq.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 this)).trans q'.out_eq)
  have := Finite.of_injective _ i
  exact ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective _ i).trans (by simpa using t1)⟩
theorem proportional_of_scaled_products {κ : Type} {n : ℕ} (n0 : 0 < n) {a a' : κ → ℂ} {t : ℂ} (t0 : t ≠ 0) (h : a ≠ 0)
    (e : ∀ I : Fin n → κ, ∏ l, a' (I l) = t * ∏ l, a (I l)) : NonzeroScalarProportional a a' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨o, (u : a o ≠ 0)⟩ := Function.ne_iff.1 h
  have k := fun i => e (Fin.cons i fun _ => o)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at k
  have v : a' o ^ n ≠ 0 := right_ne_zero_of_mul ((k o).trans_ne (mul_ne_zero t0 (mul_ne_zero u (pow_ne_zero _ u))))
  exact ⟨t * a o ^ n / a' o ^ n, div_ne_zero (mul_ne_zero t0 (pow_ne_zero _ u)) v, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v, k]; ring⟩
theorem theta_character_pow {g p : ℕ} {D : Datum2} {τ : _ → CoordinateFamily g} {𝒥} (h : SubdataAndModularForms.thetaChar D 1 τ p 1 𝒥) (b : ℕ) : SubdataAndModularForms.thetaChar D 1 τ (p * b) b (𝒥 ^ b) :=
  ⟨⟨(HasLocalProductExpansion.holomorphic D).pow_mem h.holomorphic.1 b, h.holomorphic.2⟩, let ⟨C, c, e⟩ := h.norm2; ⟨C ^ b, pow_pos c b, fun y u => by
    rw [← mul_pow, ← pow_one (Matrix.det _), ← e y u, Pi.pow_apply, norm_pow]; ring⟩, fun γ a δ c d e y u => by
      have := congrArg (· ^ b) (h.eqv γ a δ c d e y u)
      simpa only [mul_pow, pow_one, ← pow_mul, Pi.pow_apply] using this⟩

theorem torsion_transfer_of_domain_lifts (on : HermitianTransfer.HermitianPointsHaveDomainLifts) : torsionTransferFromPeriodEstimates := by
  rintro hMain bal hConvex hDefect hIdealExists mul hDivBounds hExpBound hHeightPoly explicit_reduction_assembly sep val F hPlaceLabel D R₀ s hScaleChain ⟨g₀, a1, m₀, a2, c₀, h1, h2, -⟩ B l M hMProps
  replace s := bounded_datum_mono4 s l
  have b₀ := s.1
  have ht : ∀ {q : ℚ}, flagWeightsSatisfy R₀ q → HeightAtMost2 (A 1 B) q := fun h =>
    ⟨standardProductBasis ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (den_and_abs_num_le_of_height_bound h).2)).trans l), standardProductBasis ((den_and_abs_num_le_of_height_bound h).1.trans l)⟩
  have n0 : IsBoundedApproximation D (A 1 B) := ⟨hundred_le_lam b₀, (bounded_datum_mono4 s (standardProductBasis le_rfl)).2.1, _, EntrywiseAnalyticAt.P.base_point_mem_domain, fun i => by
    have := (K.everyAtom.algebraic_height_properties B _ (K.EqualityExpansion.height_bound_map Complex.ofRealHom (s.2.2 (i, ())))).1
    exact ((Complex.norm_real _).ge.trans this).trans (by exact_mod_cast Setup6.ad b₀ (j := 0) (standardProductBasis le_rfl) (constantLift b₀ (a := 1) (by decide)))⟩
  obtain ⟨g, m, c, q, q0, hPredsBounded, cs, hShiftedV⟩ := bal D g₀ m₀ c₀ _ n0 ⟨standardProductBasis (a1.trans l), standardProductBasis (a2.trans l), fun _ _ _ => ht (h1 _ _ _),
    fun _ _ _ => ht (h2 _ _ _)⟩
  obtain ⟨y, u, tr, -⟩ := hMain D _ n0
  choose! τ ignoreExtra using on g _ m _ _ c D.mem
  have r1 : E 8 (A 1 B) ≤ A 4 B := hPartitionSplit b₀ le_rfl le_rfl
  have hGLeA : GrowthBounds.level2 g ≤ A 7 B := toPoint2 b₀ ((ack_le_ack (Nat.le_succ 5) (Setup6.ad b₀ (cs.1.trans r1) (constantLift b₀ (by decide)))).trans_eq A_succ_eq.symm)
  have hDivBound := (hDivBounds g _ (Nat.factorial_pos _) dvd_rfl).1
  have hInvPos : (0 : ℝ) < 1 / Siegel2.N.reduce2 g := one_div_pos.2 (by exact_mod_cast Siegel2.N.siegelConstant_pos g)
  have hDiophAll : ∀ k, SiegelReductionBound g (A k (A 10 B)) := fun k => ⟨_, hInvPos, by rw [one_div, inv_inv]; exact_mod_cast standardProductBasis (hPartitionSplit b₀ hDivBound.red.2.2 hGLeA),
    fun σ h => (hDivBound.red.1 σ h).imp fun _ => hDivBound.red.2.1 _⟩
  have n1 := n0.mono (up le_rfl : _ ≤ A 10 B)
  have c1 := hermitianHeight_mono cs (up r1 : _ ≤ A 10 B)
  replace hPredsBounded : q ≤ A 10 B := up (hPredsBounded.trans r1)
  replace hGLeA : GrowthBounds.level2 g ≤ A 10 B := up hGLeA
  have hMLeA : M ≤ A 10 B := standardProductBasis hMProps.2.2
  have ex : ∀ {a B'}, B ≤ B' → a ≤ A 99 (A 10 B') → a ≤ hxPolar F B' := fun _ h => outputMatrix hPlaceLabel (i := 0) (h.trans_eq A_comp_eq_add)
  have hAMono : ∀ {B'}, B ≤ B' → A 10 B ≤ A 10 B' := fun h => monotone_iterate 10 h
  replace ex := And.intro (fun a => ex (a := a) le_rfl) fun B' (h : B ≤ B') => And.intro (hAMono h) fun a => ex (a := a) h
  clear hAMono r1 cs n0
  generalize A 10 B = R at *
  have exists_model_with_given_periods : ScaleAtLeast65536 R := n1.1
  obtain ⟨B', hScaledLe, hBPrimeProp⟩ := hConvex D g m c R n1 c1 q τ q0 hShiftedV ignoreExtra
  obtain ⟨N, hNPos, hHeightPar, sp⟩ := sep D g m c _ (n1.mono (standardProductBasis le_rfl)) (hermitianHeight_mono c1 (standardProductBasis le_rfl)) (hDiophAll 0) τ ignoreExtra
  replace hHeightPar := hPartitionSplit exists_model_with_given_periods hHeightPar le_rfl
  replace hScaledLe := le_triple_iterate_of_tower_bound exists_model_with_given_periods hScaledLe
  obtain ⟨M', hM⟩ : ∃ M', M' = N * M * GrowthBounds.level2 g := ⟨_, rfl⟩
  have M0 : 0 < M' := (Nat.mul_pos (Nat.mul_pos hNPos hMProps.1) (Nat.factorial_pos _)).trans_eq hM.symm
  have hMPrimeLe : M' ≤ A 5 R := hM.trans_le (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  have hDvdTwoM : ((N * M : ℕ) : ℤ) ∣ (2 * M' : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact (dvd_mul_right _ _).mul_left 2)
  have hThreeDvd : 3 ∣ M' := by rw [hM]; exact (hMProps.2.1.mul_left N).mul_right _
  obtain ⟨hDivPart, hT⟩ := hDivBounds g M' M0 (by rw [hM]; exact dvd_mul_left _ _)
  clear hM
  obtain ⟨e, e1, hEProp⟩ := hExpBound g M' _ hDivPart hT
  replace e1 : e ≤ A 38 R := e1.trans ((monotone_iterate 30 (hPartitionSplit exists_model_with_given_periods le_rfl hMPrimeLe)).trans_eq A_comp_eq_add)
  obtain ⟨hMulFst, cg⟩ := mul g M' _ hDivPart.grading_rep
  obtain ⟨𝒥, hIdealProp⟩ := hIdealExists D g _ τ B' q y u hBPrimeProp tr
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (IntGL D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ diagonal_equalizer_stable g M', IsEquivariantLift τ γ δ :=
    ⟨(SubdataAndModularForms.R.pairConsistencyIndicator hBPrimeProp 1 ⊓ (diagonal_equalizer_stable g M').comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x (mem_trivialOn_one hx)⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have hCFst := c1.1
  have nR := n1.2.1.1
  have hUProp := SubdataAndModularForms.U.gradingRep_inf_mul (subgroup_bound_of_level_three_le (fun γ h => ((hΛ γ).1 h).elim fun _ k => k.2.1) (stepIndex (hDefect D g _ τ B' q (2 * M' ^ 2) (A 7 R) Λ
    (n1.mono (standardProductBasis le_rfl)) hBPrimeProp (hDiophAll 7) (standardProductBasis hCFst) (up hScaledLe) (standardProductBasis hPredsBounded) (by positivity) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
    (fun γ h => ((hΛ γ).1 h).elim fun _ k => SubdataAndModularForms.R.isAut_unipotent_real k.2.1) fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩) (hPartitionSplit exists_model_with_given_periods le_rfl le_rfl)))
    (ModularFunctionBounds.GradedRelations.grading_rep hMProps.1 hMProps.2.1)
  have cd : Fintype.card (LayeredIndex g M') ≤ A 6 R := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  have hFactPos : 0 < 8 * M' ^ 2 * (Fintype.card (LayeredIndex g M')).factorial := by positivity
  have hFactLeA : 8 * M' ^ 2 * (Fintype.card (LayeredIndex g M')).factorial ≤ A 9 R := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  have ev : Even (8 * M' ^ 2 * (Fintype.card (LayeredIndex g M')).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M' ^ 2 * (Fintype.card (LayeredIndex g M')).factorial = β at hMulFst hFactPos hFactLeA ev
  have sg := fun y u => (ignoreExtra y u).1.1
  obtain ⟨_, -, hPowNe⟩ := theta_char_norm_identity hIdealProp sg
  replace hPowNe := fun y u => pow_ne_zero β (hPowNe y u).1
  obtain ⟨st, -, -, nz, -⟩ := Siegel2.theta_level_group_properties g M' _ hDivPart.grading_rep
  obtain ⟨r, r1, ⟨ε⟩⟩ : ∃ r ≤ A 12 R, Nonempty (Fin r ≃ (Fin (2 * β) → LayeredIndex g M')) := ⟨_, by
    rw [Fintype.card_fun, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, ⟨(Fintype.equivFin _).symm⟩⟩
  have cn : ∀ y i, 𝒥 y ^ β * ∏ l, thetaConstantAtLevel M' (τ y) (ε (ε.symm fun _ => i) l) = SubdataAndModularForms.totalVariationDistance D τ M' β (𝒥 ^ β) y i := fun y i => by
    rw [ε.apply_symm_apply, Finset.prod_const, Finset.card_fin]; rfl
  have : A (3 + 7) R ≤ A 10 R := le_rfl
  refine ⟨Λ ⊓ D.level2 M, inf_le_right, 2 * q * β, r, fun y i => 𝒥 y ^ β * ∏ l, thetaConstantAtLevel M' (τ y) (ε i l), ⟨⟨hUProp.1, hUProp.2.1, ex.1 _ (hUProp.2.2.trans
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods))⟩, ex.1 _ (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods), fun B₁ l₁ y cm => ?_⟩, ⟨fun i => mem_coefficientSpace_iff2.2 ⟨?_, fun γ v y u => ?_⟩, by positivity, fun j f h => ?_⟩,
    fun x hx x' hx' ⟨t, t0, p⟩ => ?_⟩
  · obtain ⟨l₂, ex⟩ := ex.2 B₁ l₁
    replace cm : ThetaCoordinateBounds.fiberTranslationCentralizer D (A 10 B₁) y := ⟨cm.1, bounded_coords_mono3 cm.2 (standardProductBasis le_rfl)⟩
    generalize A 10 B₁ = R' at l₂ ex cm
    replace exists_model_with_given_periods : ScaleAtLeast65536 R' := exists_model_with_given_periods.trans l₂
    obtain ⟨k, hKBound, hKAddTwo, -, t, t0, hLower⟩ := hEProp _ _ (val D g m c _ (n1.mono l₂) (hermitianHeight_mono c1 l₂) τ ignoreExtra y cm)
    replace e1 := e1.trans (monotone_iterate _ l₂)
    replace hFactLeA := hFactLeA.trans (monotone_iterate _ l₂)
    have : A 30 R' ≤ A 30 R' := le_rfl
    have w : (A 30 R' + 2) ^ e ≤ A 40 R' := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
    obtain ⟨o, (v : _ ≠ (0 : ℂ))⟩ := Function.ne_iff.1 (nz _ (sg y cm.1.1))
    refine ⟨Function.ne_iff.2 ⟨ε.symm fun _ => o, (cn y o).trans_ne (mul_ne_zero (hPowNe y cm.1.1) (pow_ne_zero _ v))⟩, t ^ (2 * β) / 𝒥 y ^ β,
      div_ne_zero (pow_ne_zero _ t0) (hPowNe y cm.1.1), fun i => ?_⟩
    have := AlgebraicHeight.bounded_prod3 (s := .univ) (R := A 43 R') ((Finset.card_fin (2 * β)).trans_le (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)) fun l _ =>
      A_comp_eq_add (j := 3) (k := 40) ▸ hHeightPoly _ k _ (hundred_le_lam exists_model_with_given_periods) hKBound.2.1 (hKAddTwo.trans w) (hLower (ε i l)).1 (W.CramerKernelSpan.mono (hLower _).2 (by exact_mod_cast w))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    rw [← mul_assoc, div_mul_cancel₀ _ (hPowNe y cm.1.1)]
    exact AlgebraicHeight.alg_bound_mono this (ex _ (up ((AlgebraicHeight.iterate_le_A_one_of_large (hundred_le_lam exists_model_with_given_periods)).trans_eq A_comp_eq_add)))
  · have := SubdataAndModularForms.U.mul_eval_mem_polynomialGrowthFunctions hBPrimeProp (theta_character_pow hIdealProp β) hDivPart.grading_rep (P := ∏ l, X (ε i l)) (by
      simpa using IsHomogeneous.prod .univ _ (fun _ => 1) fun l _ => isHomogeneous_X ℂ (ε i l))
    simp only [map_prod, eval_X] at this
    exact this
  · obtain ⟨δ, w, t⟩ := (hΛ γ).1 v.1
    obtain ⟨s, -, e⟩ := (st δ).1 w _ (sg y u)
    have e2 := theta_char_transform hIdealProp sg hDivPart.grading_rep hThreeDvd ev hMulFst w t u e
    simp only [t.2 y u, e, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    linear_combination (∏ l, thetaConstantAtLevel M' (τ y) (ε i l)) * e2
  · obtain ⟨C, k⟩ := explicit_reduction_assembly g M' _ hDivPart.grading_rep D _ τ B' q _ β _ hScaleChain hBPrimeProp (theta_character_pow hIdealProp β) (D.level2 3) 1 j f ⟨le_rfl, by simp⟩ (mem_coefficientSpace_iff2.2 h)
    exact ⟨|C|, fun y u => (k y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i => (congrArg _ (cn y i)).ge.trans (norm_le_pi_norm (fun i => 𝒥 y ^ β * ∏ l, thetaConstantAtLevel M' (τ y) (ε i l)) _)) j)
      (by positivity) (abs_nonneg C))⟩
  obtain ⟨δ, d, e⟩ := hDivPart.base.sep _ (sg x hx) _ (sg x' hx') (proportional_of_scaled_products (n := 2 * β) (by positivity) (div_ne_zero (mul_ne_zero t0 (hPowNe x hx))
    (hPowNe x' hx')) (nz _ (sg x hx)) (ε.surjective.forall.2 fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (hPowNe x' hx'), mul_comm, mul_assoc]; exact congrFun p i))
  obtain ⟨γ, v, t⟩ : ∃ γ ∈ D.level2 M, IsEquivariantLift τ γ δ := by
    obtain k | k := hDivPart.base.hLiftCongr δ d
    · exact sp M hMProps.1 hMProps.2.1 δ (fun i j => hDvdTwoM.trans (k i j)) x hx x' hx' e
    have hTopMem := fun x hx => Siegel4.Top.action_neg Siegel2.gram_bounds δ (sg x hx)
    obtain ⟨γ, v, t⟩ := sp M hMProps.1 hMProps.2.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => hDvdTwoM.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (hTopMem x hx).symm)
    exact ⟨γ, v, t.1, fun x hx => (t.2 x hx).trans (hTopMem x hx)⟩
  exact ⟨γ, ⟨(hΛ γ).2 ⟨δ, d, t⟩, v⟩, HermitianTransfer.B.affine_representation_injective c ((ignoreExtra x' hx').2.symm.trans ((congrArg _ (e.trans (t.2 x hx).symm)).trans
    (ignoreExtra _ ((ModularFunctionBounds.GradedRelations.isAut_unipotent_real t.1).2.le ⟨x, hx, rfl⟩)).2))⟩
end PureShimuraBounds2.Ackermann2
