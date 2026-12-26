/- Reading edition
Derives polynomial bounds for paired admissible loci and constructs bounded-degree
equations for modular translates intersected with a prescribed first-coordinate condition.
-/

import P.SpecialSubvarieties.D.DiagonalProductsAndPairedCounting
import P.Shimura.C.CountingFamilyBoundReduction
import P.MixedShimura.F.FinalCountingAssembly
import P.PureShimura.H.HeightBoundedSubspaceDescent
import P.SpecialPoints.P.PolynomialTestsForSpectrumCardinality
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
section
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum Matrix Polynomial
open PureShimura2.LinearGroup.isChartPlace (hJT concatLinear pair2 action_pair_concat mem_congruence_product_iff exists_concat_eq concat_inj_iff concat_add cast_append concat_mem_domain_iff)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (mono indicator2)
open MixedShimura2 (reindexedBlockDiagonal modular_uniform_below_budget FixesLowVectors)
open PureShimuraBounds2.K (Sc le_affineLineGrading_of_le)
open PureShimuraBounds2.Setup6 (ProjectionAndSpanExponent)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def upperThreshold (D : Datum2) (C : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∀ U N, D.TorsionMatrixCompatibility U (act2 γ y) → D.PrimePowerOrbitLocalSpec U N → LinearGroup.SpannedByBounded U (C * N ^ 2)
theorem upper_threshold_of_core_bounds {D : Datum2} {b c : ℕ} (h : PureShimuraBounds2.fundamentalDomainReach D b) (k : PureShimuraBounds2.projectionEntryBound D b c) : upperThreshold D c := fun y m => (h y m).imp fun _ u =>
  ⟨u.1, fun U N o d => by
    obtain ⟨v, p⟩ := LinearGroup.exists_cell_projection d
    refine LinearGroup.EffectiveHeightBounds4.le_of_basis_mem p o fun i => Submodule.subset_span ⟨(p.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast k U _ N v u.2 o p j i⟩
def levelCount {E E₂ : Datum2} (e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ (N : ℕ) y y', levelPowerOperator E N y y' → ∃ G, E₂.IsAdmissibleExtension G (hJT e y' y) ∧
  (∃ N' ≤ (N + 2) ^ c, E₂.PrimePowerOrbitLocalSpec G N') ∧ ∀ w, E₂.IsAdmissibleExtension G (hJT e y' w) → w ∈ E.subspaceSlice (E.partner y) y
theorem exists_controlled_paired_exponent (𝔰 : Sc) {E E₂ : Datum2} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : LinearGroup.IsProductDatum e) (x : LieAndAnalyticInputs) {c a b : ℕ} (R : upperThreshold E c) (ha : ProjectionAndSpanExponent E a)
    (hb : ProjectionAndSpanExponent E₂ b) (one_le_I_two : PureShimuraBounds2.K.levelPowerOperator 𝔰 c 5) (alpha_add_three_le_two_pow_I_two : PureShimuraBounds2.K.levelPowerOperator 𝔰 a 5) (one_le_second_constant : PureShimuraBounds2.K.levelPowerOperator 𝔰 b 5) : ∃ k, PureShimuraBounds2.K.levelPowerOperator 𝔰 k 12 ∧ levelCount e k := by
  obtain ⟨k, scaled_second_constant_le_aux, hk⟩ : ∃ k, PureShimuraBounds2.K.levelPowerOperator 𝔰 k 12 ∧ ∀ N : ℕ, ((c * N ^ 2 + 2) ^ a + c * N ^ 2 + 2) ^ b ≤ (N + 2) ^ k :=
    ⟨((c * 2 ^ 2 + 2) ^ a + c * 2 ^ 2 + 2) ^ b, ⟨le_affineLineGrading_of_le 𝔰 _ _⟩, fun N => by
      have := (PureShimuraBounds2.LocalizedEtaleBounds.eval_lt_add_two_pow_eval_two (((C c * .X ^ 2 + 2) ^ a + C c * .X ^ 2 + 2) ^ b) N).le
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at this
      exact this⟩
  refine ⟨k, scaled_second_constant_le_aux, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 g o
  have s1 := mono (Y := c * N ^ 2) (r _ n o' (PrimeFiltrationFamily.projection_level_map_aut g d)) (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, hComp10⟩ := exists_bounded_normalizer_pair q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.IsAdmissibleExtension G (hJT e (act2 γ v) (act2 γ y)) := ⟨(concat_mem_domain_iff q _ _).2 ⟨m'.1, o'.1⟩, g1, (hComp10 _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, hNb⟩ := (hb _ _ g2).1 _ (compatible_of_admissible ad)
  have p := (((x.lv E₂ 3).1 _).1 ((mem_congruence_product_iff q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : act2 (pair2 e (η * γ⁻¹) γ⁻¹) (hJT e (act2 γ v) (act2 γ y)) = hJT e (act2 η v) y := by
    rw [action_pair_concat, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have neg_one_zpow_mul_self3 := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 p (compatible_of_admissible ad)).1
  refine ⟨_, e1 ▸ ⟨neg_one_zpow_mul_self3.1, neg_one_zpow_mul_self3.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span ad.2.2⟩, ⟨N', nb.trans (hk _), PrimeFiltrationFamily.projection_level_map_aut p hNb⟩, fun w u => ?_⟩
  have u1 := PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (γ := (pair2 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : hJT e (act2 η v) w = act2 (pair2 e (η * γ⁻¹) γ⁻¹) (hJT e (act2 γ v) (act2 γ w)) := by
    rw [action_pair_concat, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  rw [map_inverse_map_eq_self, e2, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply] at u1
  have hWidthBound := ((concat_mem_domain_iff q _ _).1 u.1).2
  obtain ⟨w', periodVector3, hWPrime⟩ := t.ge (show act2 γ w ∈ _ from ⟨PrimeFiltrationFamily.arithmetic_action_mem_domain g hWidthBound, by simpa using sub_mem m'.2 ((hComp10 _ _).1 u1).2⟩)
  have := congrArg (act2 γ⁻¹) hWPrime
  rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply, PrimeFiltrationFamily.arithmeticAction_one_apply] at this
  exact locus_mono hm (this ▸ periodVector3)
variable {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
theorem controlled_modular_pair_bound (𝔰 : Sc) (a : OptimalSubvarietyInputs) (l1 : SpecialSubvarietyAxioms) (hyPolar : MixedShimura2.Special2.depth4 𝔲) (x : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) {B₂ : MixedDatum (g + g)}
    {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : LinearGroup.IsProductDatum e) {E₂ : Datum2} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n} {c c' N₀ : ℕ} (hc : levelCount e₂ c)
    (slotDegree : ShimuraComponentBounds.diagonalJoinRealizable r B B B₂ e e₂ c') (hOptimal6 : MixedShimura2.SpannedByBounded 𝔲 N₀) (one_le_I_two : PureShimuraBounds2.K.levelPowerOperator 𝔰 c 12) (alpha_add_three_le_two_pow_I_two : PureShimuraBounds2.K.levelPowerOperator 𝔰 c' 3) (one_le_second_constant : PureShimuraBounds2.K.levelPowerOperator 𝔰 N₀ 0) :
    ∃ k : ℕ, PureShimuraBounds2.K.levelPowerOperator 𝔰 k 17 ∧ ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, MixedShimura2.Special2.smallAdmissibleCorrespondence 𝔲 N s.1 p.1 → levelPowerOperator B.E N (B.flipFirstBlock p) (B.flipFirstBlock s) →
      ∀ z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p, ∀ γ₁ γ, FixesLowVectors γ₁ → FixesLowVectors γ → ∀ δ₁ ∈ B.D.level2 3, ∀ δ ∈ B.D.level2 3,
        hasBoundedPairWitness e 𝔲 (modularAction γ₁ δ₁ s) ((N + 2) ^ k) (modularAction γ δ z) := by
  have hRes := MixedShimura2.SymmetricOrbitExtensions.exists_bounded_lie_for_product_orbit (g := g) a.G a.l hyPolar hOptimal6 g r
  obtain ⟨k, scaled_second_constant_le_aux, hk⟩ : ∃ k, PureShimuraBounds2.K.levelPowerOperator 𝔰 k 17 ∧ ∀ N : ℕ, ((N + 2) ^ c + 2) ^ c' + (N + N₀) ≤ (N + 2) ^ k :=
    ⟨((2 + 2) ^ c + 2) ^ c' + (2 + N₀), ⟨le_affineLineGrading_of_le 𝔰 _ _⟩, fun N => by
      simpa only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] using (PureShimuraBounds2.LocalizedEtaleBounds.eval_lt_add_two_pow_eval_two (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀)) N).le⟩
  refine ⟨k, scaled_second_constant_le_aux, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ hS z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, hComp10⟩, hG⟩ := hc N _ _ hS
  obtain ⟨U, u1, hLeMul3⟩ := slotDegree G
  obtain ⟨n₂, hN2, u4⟩ := u1 _ _ (compatible_of_admissible g1) hComp10
  obtain ⟨𝔥, h1, h2⟩ := hRes 𝔮 _ n a1 a2
  obtain ⟨hA, hB, -⟩ := vertical_locus_preserves_hull_and_dim a l1 hyPolar hp hz
  have hMem : IsAdmissibleExtension (𝔥, U) (blockDiagonalPair e s z) := (hLeMul3 𝔥 s z).2 ⟨(h2 _ hs.1 _ hA.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (real_span_bot.le hz.2.2)]⟩
  have hBound : SizeAtMost2 (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨MixedShimura2.budget_mono2 h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((hN2.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.orbitEquiv g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, modularAction γ₂ (pair2 e δ₁ δ) (blockDiagonalPair e s w) = blockDiagonalPair e (modularAction γ₁ δ₁ s) (modularAction γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (action_pair_concat _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (trace_mul_neg _ (r + r) B₂).1 γ₂ i₂ _ ((mem_congruence_product_iff q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, neg_one_zpow_mul_self3⟩ := (L _ _).1 hMem
  obtain ⟨-, hT2_2, hT3, -⟩ := t2 _ n1
  refine ⟨l, e2 z hA ▸ hT2_2 hMem, t1 _ hBound, fun w h u => ?_⟩
  have hWidthBound := (modular_action_preserves_canonical trace_mul_neg l1 hyPolar (MixedShimura2.fixes_low_inv a.l i) (inv_mem d) h).1
  have periodVector3 := action_inv_cancel4 a (MixedShimura2.fixes_low_inv a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at periodVector3
  obtain ⟨v, v1, v2⟩ := hT3.ge ((((L _ _).1 (hT2_2 hMem)).2 _).2 u)
  have v3 := congrArg (modularAction γ₂⁻¹ (pair2 e δ₁ δ)⁻¹) v2
  rw [action_inv_cancel4 a i₂ _ (((L _ _).2 n1).2.1 v1), ← periodVector3, ← e2 _ hWidthBound, action_inv_cancel4 a i₂ _ ⟨((a.l.orbitEquiv g r g r).1 _ _).1.2 ⟨hs.1, hWidthBound.1⟩,
    (concat_mem_domain_iff q _ _).2 ⟨hs.2, hWidthBound.2⟩⟩] at v3
  obtain ⟨hV1, hV2⟩ := (hLeMul3 𝔥 s _).1 (v3 ▸ (neg_one_zpow_mul_self3 v).1 v1)
  obtain ⟨T, v6, hT2⟩ := (h2 _ hs.1 _ hWidthBound.1).1 hV1
  refine (modular_action_preserves_canonical trace_mul_neg l1 hyPolar i d hA).2.1.le ⟨_, hB.ge ⟨⟨hWidthBound.1, ?_⟩, hG _ hV2⟩, periodVector3⟩
  simpa [specialHull] using sub_mem (a3 _ (MixedShimura2.mem_own_lie_domain _ hs.1) T v6.1 hT2).2 (MixedShimura2.complex_lie_span_mono le_sup_right v6.2)
end

open PureShimura2 MixedShimura3.L MixedDatum MvPolynomial
open Siegel2 (NonzeroScalarProportional)
open MixedShimura2 (FixesLowVectors toFiltration_smul2)
open MixedShimura2.N (monomial_map_apply)
open GrowthBounds (CoordDual IsCutOutByHomogeneousEquations)
theorem homogeneous_product_pullback {α κ α' κ' : Type} {u : α' → MvPolynomial α ℂ} {w : κ' → MvPolynomial κ ℂ} {n k : ℕ} (hu : ∀ i, (u i).IsHomogeneous n)
    (hw : ∀ j, (w j).IsHomogeneous 1) {P : MvPolynomial (α' × κ') ℂ} (hP : P.IsHomogeneous k) : ∃ f : α × κ → MvPolynomial (α × κ) ℂ,
      (∀ c, (f c).IsHomogeneous ((n + 1) * k)) ∧ ∀ x y x' y', x ≠ 0 → y ≠ 0 → NonzeroScalarProportional (fun i => eval x (u i)) x' → NonzeroScalarProportional (fun j => eval y (w j)) y' →
        ((∀ c, eval (fun i => x i.1 * y i.2) (f c) = 0) ↔ eval (fun i => x' i.1 * y' i.2) P = 0) := by
  refine ⟨fun c => aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P,
    fun c => hP.aeval _ fun i => (hu _).rename_isHomogeneous.mul (hw _).rename_isHomogeneous, ?_⟩
  rintro x y _ _ x0 hY0 ⟨s, s0, rfl⟩ ⟨t, t0, rfl⟩
  have e1 : ∀ c : α × κ, eval (fun i : α × κ => x i.1 * y i.2) (aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P) =
      (y c.2 ^ n * x c.1) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := fun c => by
    rw [← toFiltration_smul2 hP]
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun i => ?_))
    change eval (fun i : α × κ => x i.1 * y i.2) _ = _
    rw [map_mul, eval_rename, eval_rename, show (fun i : α × κ => x i.1 * y i.2) ∘ (·, c.2) = y c.2 • x from funext fun _ => mul_comm _ _,
      show (fun i : α × κ => x i.1 * y i.2) ∘ Prod.mk c.1 = x c.1 • y from rfl, toFiltration_smul2 (hu _), toFiltration_smul2 (hw _), Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : eval (fun i : α' × κ' => (s • fun i => eval x (u i)) i.1 * (t • fun j => eval y (w j)) i.2) P =
      (s * t) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := by
    rw [← toFiltration_smul2 hP]
    exact congrArg (eval · P) (funext fun i => mul_mul_mul_comm s (eval x (u i.1)) t (eval y (w i.2)))
  obtain ⟨⟨i, hXi⟩, j, yj⟩ := And.intro (Function.ne_iff.1 x0) (Function.ne_iff.1 hY0)
  rw [e2]
  simp only [e1]
  exact ⟨fun h => by rw [(mul_eq_zero.1 (h (i, j))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ yj) hXi)), mul_zero],
    fun h c => by rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (mul_ne_zero s0 t0)), mul_zero]⟩
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
theorem homogeneous_modular_coordinates (Y : MixedShimura2.B.ThetaTransformationHypotheses) (hM : 0 < M) (h2 : 2 ∣ M) (D : MixedShimura2.AsympMonotone g r M 𝔲) {n : ℕ} (d : ∀ i, (D.α i).degree = n) {γ : Siegel2.SubFamily (g + r)}
    (h : FixesLowVectors γ) : ∃ u : Fin D.n → MvPolynomial (MixedShimura2.PreservesUpper g r M) ℂ, (∀ i, (u i).IsHomogeneous n) ∧
      ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, NonzeroScalarProportional (fun i => eval (MixedShimura2.co M T) (u i)) (D.θ (Siegel2.act2 γ.1 T)) := by
  obtain ⟨π, m, H⟩ := Y.exists_coord_permutation_of_fixesLow hM h2 h
  refine ⟨fun i => aeval (fun k => C (Siegel2.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) (monomial (D.α i) (1 : ℂ)),
    fun i => by simpa only [one_mul] using (isHomogeneous_monomial (1 : ℂ) (d i)).aeval _ fun k => isHomogeneous_C_mul_X _ _, fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  refine ⟨s ^ n, pow_ne_zero _ s0, funext fun i => ?_⟩
  have e' : MixedShimura2.co M (Siegel2.act2 γ.1 T) = s • fun k => eval (MixedShimura2.co M T) (C (Siegel2.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) :=
    funext fun k => by
      have := e (k.1, π.symm k.2)
      simp only [Equiv.apply_symm_apply] at this
      refine this.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
  rw [← MixedShimura2.SymmetricOrbitExtensions.epsilon_eq_first_offset_mul_ratio, e']
  exact (toFiltration_smul2 (isHomogeneous_monomial (1 : ℂ) (d i)) _ _).trans (congrArg (s ^ n * ·) (eval₂Hom_bind₁ _ _ _ _).symm)
theorem linear_arithmetic_coordinates (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hAnalytic32 : EntrywiseAnalyticAt.automorphicFormsClosure) {D : Datum2} {k m : ℕ} {θ : Vec2 D.n ℝ → Fin m → ℂ} (bs : scaleFactor5.ExpansionTermIndex M k θ) {δ : IntGL D.n}
    (h : PureShimura2.IsAut2 D.L D.y₀ δ) : ∃ w : Fin m → MvPolynomial (Fin m) ℂ, (∀ j, (w j).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, NonzeroScalarProportional (fun j => eval (θ y) (w j)) (θ (act2 δ y)) := by
  choose w hWidthBound periodVector3 using fun j => bs.2.2.2.2 1 (EntrywiseAnalyticAt.certificateBoxes D δ k (θ · j)) (by rw [mul_one]; exact ((hAnalytic32 D).2.2 δ k _ h).2.1 M (bs.2.2.1 j))
  refine ⟨w, hWidthBound, fun y m => ⟨_, pow_ne_zero k (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn h m).1, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, ← periodVector3 j y m, EntrywiseAnalyticAt.certificateBoxes, mul_div_cancel₀ _ (pow_ne_zero k (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn h m).1)]
theorem modular_image_inter_equations (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (hAnalytic32 : EntrywiseAnalyticAt.automorphicFormsClosure) (hM : 0 < M) (h2 : 2 ∣ M) {𝒯} (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M 𝒯)
    (D : MixedShimura2.AsympMonotone g r M 𝔲) {k₀ m R d : ℕ} {θ : Vec2 B.D.n ℝ → Fin m → ℂ} (bs : scaleFactor5.ExpansionTermIndex M k₀ θ) (d1 : ∀ i, (D.α i).degree ≤ R) {V}
    (hV : IsCutOutByHomogeneousEquations (B.X r) (stateAt D.θ θ) Set.univ R V) (d2 : 4 * M ≤ d) (d3 : (R + 1) * R ≤ d) (γ) (i : FixesLowVectors γ) (δ) (j : δ ∈ B.D.level2 3)
    (Z : MixedShimura2.coefficientSpace g r M 𝔲) (map_four_eq_zero : ∀ i, (Z.β' i).degree = 4 * M) : ∃ (β : Type) (f : β → MvPolynomial (MixedShimura2.PreservesUpper g r M × Fin m) ℂ),
      (∀ k, CoordDual Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (stateAt (MixedShimura2.co M) θ z) (f k) = 0) ↔ z ∈ modularAction γ δ '' V ∧ z.1 ∈ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, neg_one_zpow_mul_self3⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k k1_2 k2 using fun P : 𝒢 => (h1 P.1 P.2).1
  obtain ⟨u, u1, hLeMul3⟩ := homogeneous_modular_coordinates (MixedShimura2.SymmetricOrbitExtensions.toValueContext2 a.G a.l a.b) hM h2 D neg_one_zpow_mul_self3 (MixedShimura2.fixes_low_inv a.l i)
  obtain ⟨w, hWidthBound, periodVector3⟩ := linear_arithmetic_coordinates x₀.cone hAnalytic32 bs (((x₀.lv B.D 3).1 _).1 (inv_mem j)).1
  choose f f1 f2 using fun P : 𝒢 => homogeneous_product_pullback u1 hWidthBound (k2 P)
  have hHomog := fun n => (isHomogeneous_monomial (1 : ℂ) (Z.deg n)).sub (isHomogeneous_monomial 1 rfl)
  refine ⟨_, Sum.elim (fun c : 𝒢 × _ => f c.1 c.2) fun c : _ × Fin m => rename (·, c.2) (monomial (Z.β c.1) 1 - monomial (Z.β' c.1) 1),
    ?_, fun z h => ?_⟩
  · rintro (c | c)
    exacts [⟨⟨_, (Nat.mul_le_mul (Nat.succ_le_succ n1) (k1_2 c.1)).trans d3, f1 _ _⟩, fun _ => trivial⟩,
      ⟨⟨_, (map_four_eq_zero c.1).trans_le d2, (hHomog c.1).rename_isHomogeneous⟩, fun _ => trivial⟩]
  obtain ⟨hBs, hb, -⟩ := bs.1
  have e := action_inv_cancel4 a (MixedShimura2.fixes_low_inv a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at e
  have hEvalIff : ∀ P, (∀ c, eval (stateAt (MixedShimura2.co M) θ z) (f P c) = 0) ↔ eval (stateAt D.θ θ (modularAction γ⁻¹ δ⁻¹ z)) P.1 = 0 := fun P => f2 P _ _ _ _
    (let ⟨_, v⟩ := (blockSumEmbedding.off _ h.1).2 none; Function.ne_iff.2 ⟨_, v⟩) (hb.model.ne _ h.2) (hLeMul3 _ h.1) (periodVector3 _ h.2)
  have hStateComp : ∀ j, stateAt (MixedShimura2.co M) θ z ∘ (·, j) = θ z.2 j • MixedShimura2.co M z.1 := fun j => funext fun _ => mul_comm _ _
  obtain ⟨j₀, hJ0⟩ := Function.ne_iff.1 (hb.model.ne _ h.2)
  refine Sum.forall.trans (and_congr (Prod.forall.trans ((forall_congr' hEvalIff).trans ⟨fun v => ⟨_, ⟨(modular_action_preserves_canonical trace_mul_neg l1 D.symm (MixedShimura2.fixes_low_inv a.l i)
    (inv_mem j) h).1, fun P c => v ⟨P, c⟩⟩, e⟩, ?_⟩)) ⟨fun v => ⟨h.1, funext fun n => ?_⟩, fun v c => ?_⟩)
  · rintro ⟨z', v, rfl⟩ P
    rw [action_inv_cancel4 a i δ v.1]
    exact v.2 P.1 P.2
  · have := v (n, j₀)
    rw [Sum.elim_inr, eval_rename, hStateComp, toFiltration_smul2 (hHomog _), map_sub, ← monomial_map_apply, ← monomial_map_apply] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hJ0))
  · rw [Sum.elim_inr, eval_rename, hStateComp, toFiltration_smul2 (hHomog _), map_sub, ← monomial_map_apply, ← monomial_map_apply, v.2, sub_self, mul_zero]
end MixedShimura3.J
