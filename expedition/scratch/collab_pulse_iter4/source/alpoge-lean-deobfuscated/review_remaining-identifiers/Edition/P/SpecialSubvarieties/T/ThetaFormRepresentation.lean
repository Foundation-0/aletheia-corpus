/- Reading edition
States and proves that theta coordinates at any point are, up to a nonzero scalar, values
of bounded rational automorphic forms. It yields the rational image and canonical height
bound.
-/

import P.SpecialSubvarieties.F.FinitenessStatementInterfaces
import P.SpecialSubvarieties.C.CutOutFromGrowthEstimates
import P.SpecialSubvarieties.M.MonotoneBoundsAndFirstBranch
import P.SpecialSubvarieties.R.RealInequalityAndThetaKernel
import P.SpecialSubvarieties.Z.ZilberPinkLevelProperties

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q.firstRadius
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.EmbeddingCompatibility MixedShimura3.MixedDatum MvPolynomial ShimuraComponentBounds.IsProductDecomp
open MixedShimura2 (co hSignSq PreservesUpper)
open GrowthBounds (E Le ScaleAtLeast65536 le_E_succ_of_Le le_E_of_le)
open PureShimuraBounds2.B (tracedHeight)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram domainActionMatrix)

def ThetaFormRepresentation : Prop := UniformlyHolds fun n D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ, 1 ≤ δ → ∀ μ₁ ∈ hermitianDomain2 D μ₀, ∃ k ≤ E 2 (δ + b),
  ∃ (χ : κ → Vec2 n ℚ) (f : κ → MixedShimura3.Frame2 D μ₀ → ℂ), (∀ i, ShimuraComponentBounds.HeightAtMost2 (E 2 (δ + b)) (χ i) ∧ IsForm2 D μ₀ Γ k (χ i) (f i)) ∧
    ∀ μ Y, IsAdaptedFrame2 D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * Θ (e.σ μ) i

theorem theta_form_representation (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (domainAutProperties : domainAutomorphismProperties) (hProd5 : GaloisEquivThetaRatios) : ThetaFormRepresentation := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 hbLarge ab₁ ab₂ hAbExtra sr fs sc lw δ hDelta μ₁ m₁
  obtain ⟨q, s, hProd5⟩ := hProd5 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨a0, hATwoPos, hJPos, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.holomorphic.1, sc.holomorphic.2.1, hProd5.le.1⟩
  obtain ⟨U, hUFirst, hUSecond, hU⟩ := fs.cusp_of_orders_11223 _ (point2 e m₁).1
  obtain ⟨k', hKSpec, h, hh, h0, hH⟩ := sc.cusp_of_orders_11223 _ (point2 e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (point2 e m₁).1).1)
  obtain ⟨witnessIndex, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (point2 e m₁).2.1).1)
  have d0 : ∀ μ ∈ hermitianDomain2 D μ₀, 0 < hDependsY (e.σ μ).1 := fun μ m => (point2 e m).1.2.2.det_pos
  have hPosDen : ∀ μ ∈ hermitianDomain2 D μ₀, 0 < blockMinGram B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow hJPos.ne' (right_ne_zero_of_mul (z₂ _ (point2 e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + 1 ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ hJPos).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + 1 ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ hATwoPos)))
  let T := AdmissibleSubspaceSequence D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (stepIndex e (MixedShimura2.pairIndicator c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, tracedHeight l b (MixedShimura2.pairIndicator c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [MixedShimura2.pairIndicator], by simp [MixedShimura2.pairIndicator]⟩, .discriminant_estimates_le_bound⟩, .ite6 _ .one2]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .pairSub ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(coord_tagged_character domainAutProperties h₀ e a x M c).ho, (coord_tagged_character domainAutProperties h₀ e a x M c).finiteIndex⟩, hqLower fun i => tracedHeight.heightAtMost_E_succ (k := 0) (j := 50) hbLarge ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [stepIndex, div_eq_mul_inv]
    exact .mul (.neg2 (.sum2 hbLarge cr fun p => .mul (v p) (.sum2 hbLarge cr fun p' => .mul (.pairSub (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, PureShimuraBounds2.B.heightAtMost_iff.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .discriminant_estimates_le_bound⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨equivariant_zero_of_holomorphic a x domainAutProperties h₀ e (sc.holomorphic.2.2.2 c), hqPos2 _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : stepIndex e (MixedShimura2.pairIndicator none) = 0 := funext fun _ => by simp [stepIndex, show MixedShimura2.pairIndicator (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (AdmissibleSubspaceSequence.degree_le_of_bounded_shear (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (AdmissibleSubspaceSequence.sum2 (hqPos2 _ 0) h.support fun β m => by simpa using AdmissibleSubspaceSequence.admissibleSubspaceSequence_monomial T₂ hh m)
  have p := fun c : _ × κ => ((T₁ c.1).mul (T₂ c.2)).mul (((T₁ c₀).pow i₁).mul ((T₂ witnessIndex).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero, smul_zero] at p
  have hPowJ : B.D.IsHolomorphicAtIdentity fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.holomorphic.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose f f₁ f₂ using fun c => exists_form_of_character_equivariant a domainAutProperties h₀ e hProd5 lw (a₁ * (j * (δ + b))) (((p c).mul T₃).hFiberDistSq.mul (equivariant_zero_of_holomorphic a x domainAutProperties h₀ e hPowJ))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (point2 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (point2 e m').2.1
      have y₁ : (e.σ μ).1 = Siegel2.act2 β.1 (e.σ μ').1 := by rw [y, modularAction]
      have y₂ : (e.σ μ).2 = act2 δ' (e.σ μ').2 := by rw [y, modularAction]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show 1 + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show 1 + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c).rowSchedule
      obtain ⟨C₁, b₁⟩ := hU (1 + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (1 + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (combined_growth_bound (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (hPosDen μ m).le hATwoPos.ne' (by ring) (hC μ) (b₁ _ (point2 e m).1 y) (b₂ _ (point2 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (hPosDen μ m) q)
  have rowSchedule := hbLarge.mono (le_add_self : b ≤ δ + b)
  have hLeE : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .pairSub (le_E_of_le 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (hLeE ab₁) (.mul (hLeE hAbExtra) (.pairSub (le_E_of_le 1 le_rfl)))
  have hLeEb : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .pairSub (GrowthBounds.E_mono 1 le_add_self)
  refine ⟨_, le_E_succ_of_Le rowSchedule (.mul (.of_le2 hProd5.le.2 (.add (hLeE sr.2.1) .discriminant_estimates_le_bound)) m1.mono), _, f,
    fun c => ⟨fun i => ?_, by simpa only [add_zero] using f₁ c⟩, fun μ Y c => ⟨co M (e.σ μ).1 c₀ ^ i₁ * t (e.σ μ).2 witnessIndex ^ i₂ *
      ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)) /
        evalMatrix2 s (of Y) ^ (a₁ * (j * (δ + b))), ?_, fun i => (f₂ i μ Y c).trans (by rw [stateAt]; ring)⟩⟩
  · obtain ⟨z, y, w⟩ := (p c).ht i
    exact PureShimuraBounds2.B.heightAtMost_iff.2 ⟨z, _, y.trans (le_E_succ_of_Le rowSchedule (.mul (.of_le2 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .discriminant_estimates_le_bound m1.mono)) (.mul hLeEb hLeEb.factorial3))),
      Nat.factorial_pos _, le_E_succ_of_Le rowSchedule hLeEb.factorial3, w⟩
  · rintro rfl
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀')) (mul_ne_zero hUSecond h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (point2 e m₁).2.1).2)))))
      (pow_ne_zero _ (hProd5.ne _ Y c))

theorem embed2 (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) (hProd5 : GaloisEquivThetaRatios) (chartCover : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (fst : SiegelTestsExist) (sr : ScaledBoundStatement) (F : ℕ → ℕ) (S : Scheme2) (G : PureShimuraBounds2.MonotoneWithAckermannLowerBound F)
    (nm : PureShimuraBounds2.ExplicitInequalities2 F S) : RationalImageAndCanonicalHeightBound (PureShimuraBounds2.hxPolar F) S := by
  intro n D μ₀ p g r B 𝔲 e R M Γ hDatumBounds lv hLevel gp μ₁ m₁
  have hRLarge : 65536 ≤ R := hDatumBounds.2.2.1.1.1
  have hLevelProp := MixedCoordinateModels.residue_zero_iff_exists_nsmul lv
  obtain ⟨-, ⟨k, kl, bs⟩, -⟩ := nm.nm B.D M R hDatumBounds.2.2.1.1 ⟨lv.1, hLevelProp, hLevel⟩
  have r1 := (lt_growth_self G R).le
  have r2 := GrowthBounds.le_E 1 (F R)
  obtain ⟨a₁, al, fs⟩ := fst g M r (F R) lv ⟨(GrowthBounds.E_mono 95 hLevel).trans (iterate_bound_step G (m := 0) hRLarge le_rfl), hDatumBounds.2.1.trans r1⟩
  have hELe : E 3 R ≤ E 1 (F R) := (iterate_bound_step G (m := 0) hRLarge le_rfl).trans r2
  have hIterBound : E 1 (F R) ≤ F^[2] R := iterate_bound_step G (m := 1) (hRLarge.trans r1) le_rfl
  generalize E 1 (F R) = b at r2 al fs hELe hIterBound
  have wronskianProductTerm : 65536 ≤ b := hRLarge.trans (r1.trans r2)
  have l : E 2 (1 + b) ≤ PureShimuraBounds2.hxPolar F R := (iterate_bound_step G (m := 3) (le_add_left wronskianProductTerm) ((show 1 + b ≤ F b by have := lt_growth_self G b; omega).trans
    (apply_le_iterate_succ5 G hIterBound))).trans (iterate_mono_count G (by norm_num) R)
  obtain ⟨j, hjBound, χ, f, u, v⟩ := theta_form_representation a x idealUnit hProd5 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ wronskianProductTerm al (by omega) (kl.trans r2)
    ((sr n D μ₀ p g r B 𝔲 e R hDatumBounds).mono hELe) fs (SpecialSubvarietyBounds.filteredWindow (b := b) x chartCover lv.1 hLevelProp (by omega) bs) (fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩)
    1 le_rfl μ₁ m₁
  exact ⟨j, hjBound.trans l, χ, f, fun i => ⟨fun c => ⟨((u i).1 c).1.trans l, ((u i).1 c).2.trans l⟩, (u i).2⟩, v⟩
end ShimuraComponentBounds.Q.firstRadius
