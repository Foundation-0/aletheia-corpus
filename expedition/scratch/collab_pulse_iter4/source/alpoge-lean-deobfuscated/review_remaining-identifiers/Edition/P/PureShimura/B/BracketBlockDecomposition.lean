/- Reading edition
Decomposes complex matrices into off-diagonal blocks relative to a projection. Proves a
quintic polynomial identity for the bracket operator, and uses connectedness and smallness
to show vanishing of the bracket propagates.
-/

import P.PureShimura.T.TwoSidedOrbitCommutationReduction
import P.PureShimura.H.HeightCountingAffineChart

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.Ab
open Matrix Complex PureShimura2.L PureShimura2.Datum2 Filter
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates cartan_form_lie_y ResidueVector minusProj_idempotent ratEmbed_mul padic_cast_mul mul_projections_of_mul_eq_neg_I mul_plusProj_of_mul_eq_I minusProj_intertwine)
open PureShimura2.N.HolomorphicSliceChart (logHeight2 mul_adjoint_eq_one)
open Siegel2.uniformHeightOrSubspace (Control IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul entryBound_intCast_iff entryBound_ofReal_iff exists_pow_bound_const_mul)
variable {D : Datum2} {y : Vec2 D.n ℝ}

def matrixBlock (y : Vec2 D.n ℝ) (v : SquareMatrix D.n ℂ) : Bool → SquareMatrix D.n ℂ
  | false => D.pm y * v * (1 - D.pm y)
  | true => (1 - D.bracket2 y) * v * D.bracket2 y
theorem block_eq {u v : SquareMatrix D.n ℂ} (h : D.PreservesPeriodFlag (u - v) y) : matrixBlock y u = matrixBlock y v := by
  rw [Datum2.PreservesPeriodFlag, mul_sub _ u, mul_sub _ u, sub_mul (_ * u), sub_mul (_ * u), sub_eq_zero, sub_eq_zero] at h
  exact funext (Bool.rec h.1 h.2)
theorem decompose_mod_cancels (h : y ∈ D.X) (v : SquareMatrix D.n ℂ) : D.PreservesPeriodFlag (v - (matrixBlock y v false + (1 - D.pm y) * matrixBlock y v true)) y := by
  have a : D.pm y * D.pm y = D.pm y := minusProj_idempotent (ResidueVector h)
  have b : D.bracket2 y * D.bracket2 y = D.bracket2 y := mul_plusProj_of_mul_eq_I (padic_cast_mul (ResidueVector h))
  have c : D.pm y * D.bracket2 y = 0 := (mul_projections_of_mul_eq_neg_I (ratEmbed_mul (ResidueVector h))).2
  have d : D.bracket2 y * D.pm y = 0 := (minusProj_intertwine (A := D.complexAdjoint y) (X := cartan_form_lie_y (D.complexAdjoint y)) (by
    simp only [cartan_form_lie_y, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, mul_assoc])).symm.trans c
  simp only [Datum2.PreservesPeriodFlag, matrixBlock]
  generalize D.pm y = m at *
  generalize D.bracket2 y = l at *
  constructor
  · linear_combination (norm := noncomm_ring) a * (1 - l) * v * l * (1 - m) - a * v * (1 - m) * (1 - m) - m * v * a
  · linear_combination (norm := noncomm_ring) m * v * c + d * v * (1 - m) * l - (b + d + (1 - l) * c) * v * l * l -
      (1 - l - m) * v * b
theorem cancels_of_bracket_zero (h : y ∈ D.X) {z : SquareMatrix D.n ℝ} (e : DomainSizeBound y y z = 0) : D.PreservesPeriodFlag (z.map ofReal) y := by
  have c : Commute (D.complexAdjoint y) (z.map ofReal) := by
    rw [Datum2.complexAdjoint, ad_complexify]
    exact Commute.map (sub_eq_zero.1 e : Commute _ z) ofRealHom.mapMatrix
  have a : Commute (D.pm y) (z.map ofReal) := ((c.smul_left I).sub_left (c.pow_left 2)).smul_left _
  have b : Commute (D.bracket2 y) (z.map ofReal) := (((c.smul_left I).add_left (c.pow_left 2)).smul_left _).neg_left
  rw [Datum2.PreservesPeriodFlag, a.eq, mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (1 - _), mul_sub, sub_mul, mul_one, one_mul,
    show D.pm y * D.pm y = D.pm y from minusProj_idempotent (ResidueVector h), show D.bracket2 y * D.bracket2 y = D.bracket2 y from mul_plusProj_of_mul_eq_I (padic_cast_mul (ResidueVector h))]
  simp
theorem bound_bracket_of_blocks {z : SquareMatrix D.n ℝ} {μ : ℝ} (h : Control μ ((2 : ℂ) • (matrixBlock y (z.map ofReal) false + matrixBlock y (z.map ofReal) true))) :
    Control μ (DomainSizeBound y y z) := fun i j => by
  have e : ∀ a w : SquareMatrix D.n ℝ, (2 : ℂ) • (N.ComplexStructureProjections.negIEigenproj (ofRealHom.mapMatrix a) * ofRealHom.mapMatrix w * (1 - N.ComplexStructureProjections.negIEigenproj (ofRealHom.mapMatrix a)) +
      (1 - cartan_form_lie_y (ofRealHom.mapMatrix a)) * ofRealHom.mapMatrix w * cartan_form_lie_y (ofRealHom.mapMatrix a)) =
      ofRealHom.mapMatrix (a * w * a - a * a * w - w * a * a - a * a * w * a * a) + I • ofRealHom.mapMatrix (a * w - w * a) :=
    fun a w => by
    have := I_mul_I
    simp only [map_sub, map_mul, N.ComplexStructureProjections.negIEigenproj, cartan_form_lie_y, pow_two, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc]
    match_scalars <;> grind
  refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (h i j))
  simp only [matrixBlock, Datum2.pm, Datum2.bracket2, Datum2.complexAdjoint, ad_complexify]
  refine Eq.trans ?_ (congrArg (fun A : SquareMatrix D.n ℂ => |(A i j).im|) (e (ad D.L ℝ y) z)).symm
  rw [pairAd_apply]
  generalize ad D.L ℝ y * z - z * ad D.L ℝ y = u
  generalize ad D.L ℝ y * z * ad D.L ℝ y - _ - _ - _ = u'
  simp
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ}
theorem of_ad {ξ : X → Vec2 D.n ℂ} (h : isConjugateInto w 1 fun x => ad D.L ℂ (ξ x)) :
    (isConjugateInto w 1 fun x => D.e2 (ξ x)) ∧ isConjugateInto w 1 fun x => logHeight2 (D.e2 (ξ x)) :=
  have : isConjugateInto w 1 fun x => D.e2 (ξ x) := by
    simp only [Datum2.e2, pow_two]
    exact ((isConjugateInto.const 1).add h).add ((h.mul19 h).smul _)
  ⟨this, ((isConjugateInto.const _).mul19 this.translateWitt).mul19 (.const _)⟩
theorem matrixBlock_conj {y : X → Vec2 D.n ℝ} (h : isConjugateInto w 1 fun x => D.complexAdjoint (y x)) {v : X → SquareMatrix D.n ℂ} (k : isConjugateInto w m v) (b : Bool) :
    isConjugateInto w m fun x => matrixBlock (y x) (v x) b := by
  have a := ((h.smul I).sub2 (h.mul19 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.mul19 h)).smul (2 : ℂ)⁻¹).neg2
  simp only [← pow_two] at a c
  cases b
  exacts [(a.mul19 k).r ((isConjugateInto.const 1).sub2 a), (((isConjugateInto.const 1).sub2 c).mul19 k).r c]
end
theorem exists_fourth_roots {R S : Type} [NormedField R] [Norm S] {z : SquareMatrix D.n R} {A : SquareMatrix D.n S} {K μ : ℝ} (h : Control μ z) (k : Control (K * |μ|) A) :
    Control (K * μ) A := fun i j => (k i j).trans_eq (by rw [abs_of_nonneg ((norm_nonneg _).trans (h i j))])

theorem exists_point_coord (chartBound_scale : FunctionalTranscendence.PeriodCoordinateTopology) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) : gramFH2 := fun D => by
  obtain ⟨c, -⟩ := chartBound_scale D
  obtain ⟨K, hK⟩ := (c.B.mulVecLin.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1).exists_norm_le
  have hCoNormLe : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖D.co D.y₀ y‖ ≤ |K| * B := fun y h B b =>
    ((hK _ ⟨_, (c.bij.2 y h).1, (c.bij.2 y h).2.2⟩).trans (le_abs_self K)).trans (le_mul_of_one_le_right (abs_nonneg K) (by linarith))
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := of_ad (isConjugateInto.adjoin_eq_ev (w := fun (p : Vec2 D.n ℝ × SquareMatrix D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ Control p.2.2 p.2.1) _ fun p B b h => hCoNormLe _ h.1 B b)
  obtain ⟨b1, b2⟩ := of_ad (isConjugateInto.adjoin_eq_ev (w := fun (p : Vec2 D.n ℝ × (Bool → SquareMatrix D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, Control p.2.2 (p.2.1 b)) _ fun p B b h => hCoNormLe _ h.1 B b)
  have hLimitNorm := matrixBlock_conj (y := Prod.fst) (isConjugateInto.adjoin_eq_ev 1 fun p B b h => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (h.2.1.trans_eq (one_mul B).symm)))
    ((b1.mul19 ((isConjugateInto.wt fun _ _ h => h.2.2 false).add ((isConjugateInto.const (1 - D.pm D.y₀)).mul19 (.wt fun _ _ h => h.2.2 true)))).r b2)
  obtain ⟨k, hkSpec, hkAddTwo⟩ := ((eventually_all.2 fun b => (matrixBlock_conj (y := fun _ => D.y₀) (.const _)
    ((a2.mul19 (.wt fun _ _ h => entryBound_ofReal_iff.2 h.2)).r a1) b).ev).and (((hLimitNorm false).add (hLimitNorm true)).smul 2).ev).exists
  refine ⟨k, fun z => ?_⟩
  have g : BoundedEntries (N.HeightCounting.polynomialFunctions2 _) fun ξ => D.e2 ξ := HasPolynomialCoordinates.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((BoundedEntries.const (killingMatrix2 D.L ℂ)⁻¹).mul g.translateWitt).mul (BoundedEntries.const (killingMatrix2 D.L ℂ))).mul (BoundedEntries.const (z.map ofReal))).mul g
  have p : ∀ b, BoundedEntries (N.HeightCounting.polynomialFunctions2 _) fun ξ => matrixBlock D.y₀ (logHeight2 (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((BoundedEntries.const _).mul v).mul (BoundedEntries.const _)) (((BoundedEntries.const _).mul v).mul (BoundedEntries.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ hBaseMemX).2 y h
  have u := (idealUnit D).1 _ (((idealUnit D).2.2 _ hBaseMemX).2.1 _ t1)
  have hAuxEstimate := (((idealUnit D).2.2 _ hBaseMemX).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (mul_adjoint_eq_one u)] at hAuxEstimate
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((hAuxEstimate _).1 (cancels_of_bracket_zero h e)).1 ((hAuxEstimate _).1 (cancels_of_bracket_zero h e)).2),
    fun B μ b => ⟨fun q l => exists_fourth_roots q (hkSpec l (y, z, μ) B b ⟨h, q⟩), fun q r => bound_bracket_of_blocks ?_⟩⟩
  have := exists_fourth_roots (r false) (hkAddTwo (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← block_eq ((hAuxEstimate (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (logHeight2 _), mul_eq_one_comm.1 (mul_adjoint_eq_one u), one_mul, mul_one]
  exact decompose_mod_cancels hBaseMemX _

theorem bracket_quintic_relation (h : y ∈ D.X) (z : SquareMatrix D.n ℝ) : (4 : ℝ) • DomainSizeBound y y z =
    -(DomainSizeBound y y (DomainSizeBound y y (DomainSizeBound y y (DomainSizeBound y y (DomainSizeBound y y z)))) + (5 : ℝ) • DomainSizeBound y y (DomainSizeBound y y (DomainSizeBound y y z))) := by
  have k := (PrimeFiltrationFamily.mem_period_points_of_mem_domain h).1
  simp only [pairAd_apply, ofNat_smul_eq_nsmul]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) (A * A + 4) * k * z - 5 * A * k * z * A - 10 * A * A * z * k + 10 * k * z * A * A +
    5 * A * z * A * k - z * (A * A + 4) * k
theorem small {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {x : Fin n → V} (li : LinearIndependent ℝ x) {d : V →ₗ[ℝ] V}
    (p : ∀ z, (4 : ℝ) • d z = -(d (d (d (d (d z)))) + (5 : ℝ) • d (d (d z)))) {t : Fin n → Fin n → ℝ}
    (e : ∀ i, ∑ j, t i j • x j = d (x i)) {ε : ℝ} (b : ∀ i j, |t i j| ≤ ε) (hε : n * ε ≤ 1 / 2) (i : Fin n) : d (x i) = 0 := by
  let L := Fintype.linearCombination ℝ x
  let T := Fintype.linearCombination ℝ t
  have c : ∀ u, d (L u) = L (T u) := fun u => by
    change d (∑ i, u i • x i) = L (∑ i, u i • t i)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← e]; rfl
  have s : ∀ u, ‖T u‖ ≤ ‖u‖ / 2 := fun u => by
    change ‖∑ j, u j • t j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖u‖ * ε) fun j _ => (norm_smul (u j) (t j)).trans_le
      (mul_le_mul (norm_le_pi_norm u j) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (b j j))).2 (b j)) (norm_nonneg _)
        (norm_nonneg _))).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg u]
  have z : ∀ u, T u = 0 := fun u => norm_le_zero_iff.1 (by
    have := (congrArg norm ((injective_iff_map_eq_zero L).2 (fun u h => funext (Fintype.linearIndependent_iff.1 li u h))
      (show L ((4 : ℝ) • T u) = L (-(T (T (T (T (T u)))) + (5 : ℝ) • T (T (T u)))) by
        simp only [map_smul, map_neg, map_add, ← c]; exact p _))).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat] at this
    linarith [s (T u), s (T (T u)), s (T (T (T u))), s (T (T (T (T u)))), norm_nonneg (T u)])
  rw [show x i = L (Pi.single i 1) by simp [L], c, z, map_zero]
theorem eq_zero_of_small_on_preconnected {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {u : X → E}
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) (hz : ∀ t ∈ 𝒯, ‖u t‖ ≤ ε → u t = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ‖u t₀‖ ≤ ε) :
    ∀ t ∈ 𝒯, u t = 0 := fun t ht => hz t ht (not_lt.1 fun h => by
  obtain ⟨s, hs, e⟩ := hc.intermediate_value h₀ ht hu.norm.continuousOn ⟨h0, h.le⟩
  exact hε.ne' (e.symm.trans (norm_eq_zero.2 (hz s hs e.le))))
def toEntries2 (n : ℕ) : SquareMatrix n ℝ →ₗ[ℝ] Fin n × Fin n → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Pointwise in
theorem vanishingReduction2 : VanishingReduction := fun lv gram schemeBound D => by
  obtain ⟨c₁, hs⟩ := schemeBound D
  obtain ⟨c₂, hg⟩ := gram (Fin D.n × Fin D.n)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := exists_pow_bound_const_mul (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, fun G _ ρ 𝒯 A B F hA hB η v sh hShift τ hτ _ h0 hη hw => ?_⟩
  have hInverseActionBound : TaggedSlotIndex (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨indexType, n, w, hn, hWordWitness, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hShift hInverseActionBound hInverseActionBound
  have st : IsInvariant3 (ρ false) (ρ false) (twoSidedOrbit (ρ false) (ρ false) A⁻¹ v) := fun γ => conj_mem_twoSidedOrbit (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := right_independent_of_basis_change hWordWitness sp
  have s0 : Stab (DomainSizeBound (τ false) (τ false)) (twoSidedOrbit (ρ false) (ρ false) A⁻¹ v) := realSpan_map_mem_of_generators _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact pairing_mem_span_conj lv F st hτ mem_twoSidedOrbit_self (by rw [h0]; exact zero_mem _) γ)
  have hOneLeB : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hOneLeB (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ scale_le_level_bound hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (bound_mono8 (indexType _ _ (hWordWitness i)).1 hBe a.1 a.2))
    (li.map' (toEntries2 _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have hAdFalseContinuous : Continuous fun t : Bool → Vec2 D.n ℝ => ad D.L ℝ (t false) :=
    (adLinear D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := eq_zero_of_small_on_preconnected F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => DomainSizeBound (t false) (t false)
      (toReal2 ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((hAdFalseContinuous.matrix_mul continuous_const).sub (continuous_const.matrix_mul hAdFalseContinuous)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (realSpan_range_eq _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (intCast_mem_realSpan (sub ⟨i, rfl⟩))) (s0 _ (intCast_mem_realSpan (sub ⟨i, rfl⟩)))))
      simp only [pairAd_sub] at hs
      refine funext fun p => congrFun₂ (small li (bracket_quintic_relation ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le hOneLeB) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, hListLengthBound, hListProdEq⟩ := hWordWitness i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact hListLengthBound b hb, by rw [← hListProdEq, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨b1, b2⟩ := (indexType _ _ (hWordWitness i)).2 _ rfl
      have := coeff_degree_bound_mul (coeff_degree_bound_mul (entryBound_intCast_iff.2 (bound_mono8 b1 hBe)) h1) (entryBound_intCast_iff.2 (bound_mono8 b2 hBe)) p q
      refine ((congrArg (fun A : SquareMatrix D.n ℝ => ‖A p q‖) (pairAd_conj_equivariant lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ hOneLeB (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => realSpan_map_mem_of_generators _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (intCast_mem_realSpan mem_twoSidedOrbit_self))

end PureShimura2.FinitenessEstimates.Ab
