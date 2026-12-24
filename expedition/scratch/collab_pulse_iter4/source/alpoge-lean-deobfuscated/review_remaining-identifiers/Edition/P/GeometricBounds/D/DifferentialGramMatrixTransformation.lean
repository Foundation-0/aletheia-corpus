/- Reading edition
Constructs positive definite Gram matrices for differential norms and derives their
determinant transformation law under compatible scaled Laurent series automorphisms.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

namespace gram_change_of_norm_invariance

theorem order_eq_of_first_nonzero_coeff3 {x : ℂ⸨X⸩} {n : ℤ} (hx : ∀ m < n, x.coeff m = 0) (hn : x.coeff n ≠ 0) :
    x.order = n := by
  have h0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.1 fun h => ?_)
  have := HahnSeries.leadingCoeff_ne_zero.2 h0
  rw [HahnSeries.leadingCoeff_eq, hx _ h] at this
  exact this rfl

theorem leading_coeff_mul {x y : ℂ⸨X⸩} {n n' : ℤ} {a b : ℂ} (hx : ∀ m < n, x.coeff m = 0)
    (hxn : x.coeff n = a) (ha : a ≠ 0) (hy : ∀ m < n', y.coeff m = 0) (hyCoeff : y.coeff n' = b)
    (hb : b ≠ 0) : (∀ m < n + n', (x * y).coeff m = 0) ∧ (x * y).coeff (n + n') = a * b := by
  have hOrderX := order_eq_of_first_nonzero_coeff3 hx (hxn ▸ ha)
  have hOrderY := order_eq_of_first_nonzero_coeff3 hy (hyCoeff ▸ hb)
  have hl : x.leadingCoeff * y.leadingCoeff = a * b := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hOrderX, hOrderY, hxn, hyCoeff]
  have hxy := HahnSeries.order_mul_of_ne_zero (x := x) (y := y)
    (by rw [hl]; exact mul_ne_zero ha hb)
  refine ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hxy, hOrderX, hOrderY]; exact hm), ?_⟩
  rw [← hOrderX, ← hOrderY, HahnSeries.coeff_mul_order_add_order, hl]

theorem monic_pole_pow_coeff {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus2.IsMonicPole k φ) (m : ℕ) :
    (∀ n < -(k * m : ℤ), (φ ^ m).coeff n = 0) ∧ (φ ^ m).coeff (-(k * m : ℤ)) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun n hn => ?_, by simp⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | omega | rfl
  | succ m ih =>
    have := leading_coeff_mul ih.1 ih.2 one_ne_zero h.2 h.1 one_ne_zero
    rw [pow_succ]
    have e : -(k * m : ℤ) + -(k : ℤ) = -(k * (m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, one_mul] at this
    exact this

theorem coeff_algebraMap_mul3 (r : ℂ) (y : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ r * y).coeff n = r * y.coeff n := by
  simp [HahnSeries.algebraMap_apply']

theorem aeval_ne_zero_of_monic_pole {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus2.IsMonicPole k φ) (hk : 0 < k) {D : ℂ[X]}
    (hD : D ≠ 0) : aeval φ D ≠ 0 := by
  intro h0
  have hc := congrArg (fun y : ℂ⸨X⸩ => y.coeff (-(k * D.natDegree : ℤ))) h0
  simp only [aeval_eq_sum_range, HahnSeries.coeff_sum, Algebra.smul_def, coeff_algebraMap_mul3,
    HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single D.natDegree] at hc
  · rw [(monic_pole_pow_coeff h _).2, mul_one] at hc
    exact hD (Polynomial.leadingCoeff_eq_zero.1 hc)
  · intro i hi hNonzero
    have hlt : i < D.natDegree := by
      have := Finset.mem_range.1 hi; omega
    have : (k : ℤ) * i < k * D.natDegree :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by exact_mod_cast hk)
    rw [(monic_pole_pow_coeff h i).1 (-(k * D.natDegree : ℤ)) (by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn

theorem order_of_monic_pole {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus2.IsMonicPole k φ) : φ.order = -(k : ℤ) :=
  order_eq_of_first_nonzero_coeff3 h.2 (by rw [h.1]; exact one_ne_zero)


theorem gap_differential_leading_coeff {g : ℕ} {C : SaturatedFiltration ℂ g} (hV : C.IsStandard) (hX : C.IsAdmissibleZeta) (a : Fin g)
    (hp : 1 ≤ nthGap C a) (hIndexMem7 : nthGap C a ∈ C.order_nonpos_and_gap_encard_eq) :
    (∀ m < (nthGap C a : ℤ) - 1, (gapDifferential C a).coeff m = 0) ∧ (gapDifferential C a).coeff ((nthGap C a : ℤ) - 1) = 1 := by
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold gapDifferential
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    rw [PowerSeries.coeff_mk]
    have hn : m.natAbs + 1 < nthGap C a := by omega
    have hc := hX (m.natAbs + 1) (((m.natAbs + 1 : ℕ) : ℤ) - nthGap C a) (by omega)
    simp only [SaturatedFiltration.c] at hc
    rw [show ((m.natAbs + 1 : ℕ) : ℤ) - nthGap C a - ((m.natAbs + 1 : ℕ) : ℤ) = -(nthGap C a : ℤ) by ring]
      at hc
    rw [hc, if_neg (by omega), sub_zero]
  · unfold gapDifferential
    rw [PowerSeries.coeff_coe, if_neg (by omega), PowerSeries.coeff_mk]
    have e : ((nthGap C a : ℤ) - 1).natAbs + 1 = nthGap C a := by omega
    rw [e, hV.zero _ hIndexMem7, if_pos rfl, HahnSeries.coeff_zero, sub_zero]

theorem scaled_differential_leading_coeff {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus2.IsLeadingScaledAuto μ Φ) {y : ℂ⸨X⸩} {n : ℤ}
    (hy : ∀ m < n, y.coeff m = 0) (hyCoeff : y.coeff n = 1) :
    (∀ m < n, (Φ y * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ y * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff n = ((μ ^ (n + 1) : ℂˣ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hch n y hy
  have hs : ∀ m < (1 : ℤ), (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨h3, h4⟩ := hch 1 _ hs
  have hd : ∀ m < (0 : ℤ), (laurentDerivative (Φ (HahnSeries.single 1 1))).coeff m = 0 := fun m hm => by
    simp only [laurentDerivative, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one]
    rw [h3 (m + 1) (by omega), smul_zero]
  have hDerivativeCoeffZero : (laurentDerivative (Φ (HahnSeries.single 1 1))).coeff 0 = ((μ ^ (1 : ℤ) : ℂˣ) : ℂ) := by
    simp only [laurentDerivative, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zero_add,
      Nat.cast_one]
    rw [h4, HahnSeries.coeff_single_same, mul_one]
    simp
  have := leading_coeff_mul h1 (by rw [h2, hyCoeff, mul_one]) (Units.ne_zero _) hd hDerivativeCoeffZero (Units.ne_zero _)
  rw [add_zero] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, ← Units.val_mul, ← zpow_add]

theorem order_map_of_monic_pole {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus2.IsLeadingScaledAuto μ Φ) {y : ℂ⸨X⸩} {k : ℕ}
    (hy : Genus2.IsMonicPole k y) : (Φ y).order = -(k : ℤ) := by
  obtain ⟨h1, h2⟩ := hch _ y hy.2
  exact order_eq_of_first_nonzero_coeff3 h1 (by rw [h2, hy.1, mul_one]; exact Units.ne_zero _)

theorem star_mul_eq_polarization_sum (a b : ℂ) : star a * b = (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.I ^ k * ((‖Complex.I ^ k * a + b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.sq_norm]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, pow_succ] <;> ring

def polarizationVector {g : ℕ} (i j : Fin g) (k : ℕ) : Fin g → ℂ := Pi.single i (Complex.I ^ k) + Pi.single j 1

theorem polarization_vector_sum {g : ℕ} (i j : Fin g) (k : ℕ) (w : Fin g → ℂ) :
    ∑ l, polarizationVector i j k l * w l = Complex.I ^ k * w i + w j := by
  simp [polarizationVector, add_mul, Finset.sum_add_distrib, Pi.single_apply]

open MeasureTheory in
theorem exists_posDef_gram_of_lintegral {g : ℕ} {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (w : Y → Fin g → ℂ)
    (hm : ∀ i, Measurable fun z => w z i)
    (hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤)
    (hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
      ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have hmeas : ∀ c : Fin g → ℂ, Measurable fun z => ∑ i, c i * w z i := fun c =>
    Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hint : ∀ c : Fin g → ℂ, Integrable (fun z => ‖∑ i, c i * w z i‖ ^ 2) μ := by
    intro c
    refine (integrable_toReal_of_lintegral_ne_top ((hmeas c).enorm.pow_const 2).aemeasurable
      (hfin c).ne).congr (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_pow]
  have hPairIntegrable : ∀ i j, Integrable (fun z => star (w z i) * w z j) μ := by
    intro i j
    have e : (fun z => star (w z i) * w z j) = fun z => (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
        Complex.I ^ k * ((‖∑ l, polarizationVector i j k l * w z l‖ ^ 2 : ℝ) : ℂ) := by
      funext z; simp only [polarization_vector_sum]; exact star_mul_eq_polarization_sum _ _
    rw [e]
    exact (integrable_finsetSum _ fun k _ => ((hint (polarizationVector i j k)).ofReal).const_mul _).const_mul _
  let H : Matrix (Fin g) (Fin g) ℂ := fun i j => ∫ z, star (w z i) * w z j ∂μ
  have key : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ∫ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro c
    have e1 : ∀ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * (star (w z i) * w z j) * c j := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.star_def]
      ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hPairIntegrable i j).const_mul _).mul_const _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((hPairIntegrable i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [Pi.star_apply, H]
    ring
  have hDetEq24 : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ((∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro c; rw [key]; exact integral_complex_ofReal
  have hNormSqIntegral : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ) := by
    intro c
    rw [ofReal_integral_eq_lintegral_ofReal (hint c) (ae_of_all _ fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨H, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩, fun c => ?_⟩
  · ext i j
    show star (H j i) = H i j
    simp only [H, Complex.star_def]
    rw [← integral_conj]
    congr 1; funext z
    simp [mul_comm]
  · rw [hDetEq24, Complex.zero_lt_real]
    have := hpos c hc
    rw [hNormSqIntegral] at this
    exact ENNReal.ofReal_pos.1 this
  · rw [hDetEq24, Complex.ofReal_re, hNormSqIntegral]

theorem algebraMap_mul_eq_smul4 (r : ℂ) (y : ℂ⸨X⸩) : algebraMap ℂ ℂ⸨X⸩ r * y = r • y := by
  ext n
  rw [HahnSeries.coeff_smul]
  simp [HahnSeries.algebraMap_apply']

open LaurentBasics in
theorem differential_norm_sq_eq_cover_mass {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {u : WeightedPlaneAndMonicCoefficients k 0}
    {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → A →ₐ[ℂ] ℂ}
    (hsep : ∀ᶠ T in cofinite, (u.F T).Separable)
    (hbij : ∀ T, (u.F T).Separable →
      BijOn (fun x : A →ₐ[ℂ] ℂ => x f) (algHomFiber φ T) ((u.F T).rootSet ℂ))
    (hx : ∀ z ∈ u.separableRootLocus univ, x z φ = z.1 ∧ x z f = z.2) (y : A) (D : ℂ[X]) :
    differentialNormSq φ y D = (planeCurvePropagation u Δ).mass2 (fun z => ‖x z y / D.eval z.1‖ₑ ^ 2) := by
  unfold differentialNormSq BranchedDomain.mass2
  refine Eq.trans ?_ (((volume_preserving_funUnique (Fin 1) ℂ).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) _)
  have hae : ∀ᵐ T : ℂ, (u.F T).Separable := by
    rw [ae_iff]
    exact (Filter.eventually_cofinite.1 hsep).measure_zero _
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with T hs
  have hξ : (MeasurableEquiv.funUnique (Fin 1) ℂ).symm T = fun _ => T := by
    funext i
    rw [MeasurableEquiv.funUnique_symm_apply, Subsingleton.elim i default]
    rfl
  rw [hξ]
  have hmem : ∀ z : (planeCurvePropagation u Δ).stableLead (fun _ => T), z.1 ∈ u.separableRootLocus univ ∧ z.1.1 = T := by
    intro z
    obtain ⟨h1, h2⟩ := z.2
    exact ⟨h1, congrFun h2 0⟩
  let e : (planeCurvePropagation u Δ).stableLead (fun _ => T) → algHomFiber φ T := fun z =>
    ⟨x z.1, by simp only [algHomFiber, Set.mem_ofPred_eq]; rw [(hx _ (hmem z).1).1, (hmem z).2]⟩
  have hinj : Function.Injective e := by
    intro z z' h
    have h' : x z.1 = x z'.1 := congrArg Subtype.val h
    apply Subtype.ext
    have a1 := hx _ (hmem z).1
    have a2 := hx _ (hmem z').1
    refine Prod.ext ?_ ?_
    · rw [← a1.1, ← a2.1, h']
    · rw [← a1.2, ← a2.2, h']
  have hsurj : Function.Surjective e := by
    intro w
    have hr := (hbij T hs).mapsTo w.2
    have hRoot : (u.F T).IsRoot (w.1 f) := by
      rw [Polynomial.mem_rootSet] at hr
      simpa using hr.2
    have hz : ((T, w.1 f) : ℂ × ℂ) ∈ u.separableRootLocus univ := ⟨trivial, hs, hRoot⟩
    have hf : ((T, w.1 f) : ℂ × ℂ) ∈ (planeCurvePropagation u Δ).stableLead (fun _ => T) := ⟨hz, rfl⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    have h3 := hx _ hz
    have hp : x (T, w.1 f) ∈ algHomFiber φ T := by
      simp only [algHomFiber, Set.mem_ofPred_eq]; exact h3.1
    exact (hbij T hs).injOn hp w.2 h3.2
  rw [← (Equiv.ofBijective e ⟨hinj, hsurj⟩).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [(hmem z).2]
  rfl

theorem exists_pos_def_differential_mass_matrix (hL : BoxEstimates) (hE : FieldArithmeticInputs) (hF : FormRepresentationInput) (hD : ResidueDualityAndRepresentation) (hFE : FiniteNormIffRegularForm)
    {g : ℕ} (C : SaturatedFiltration ℂ g) (hV : C.IsStandard) (hI : IsIntegrallyClosed C.ring) :
    ∃ (φ : C.ring) (D : ℂ[X]) (a : Fin g → C.ring), φ.1.order < 0 ∧
      (∀ c : Fin g → ℂ, RepresentsDifferential φ (∑ i, c i • a i) D (∑ i, c i • gapDifferential C i)) ∧
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
        differentialNormSq φ (∑ i, c i • a i) D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have hCurveFunctions := hE.coordinateData3 g ℂ C hV
  have hmem : ∀ j ≥ 2 * g, C.f j ∈ C.ring ∧ Genus2.IsMonicPole j (C.f j) := fun j hj =>
    (hCurveFunctions.2.2.2.1 j hj (C.f j)).2 ⟨0, by simp [LaurentBasics.shift]⟩
  have hk : 0 < 2 * g + 1 := by omega
  let φ : C.ring := ⟨C.f (2 * g + 1), (hmem _ (by omega)).1⟩
  let f : C.ring := ⟨C.f (2 * g + 1 + 1), (hmem _ (by omega)).1⟩
  have hPhiOrder : Genus2.IsMonicPole (2 * g + 1) φ.1 := (hmem _ (by omega)).2
  have hfm : Genus2.IsMonicPole (2 * g + 1 + 1) f.1 := (hmem _ (by omega)).2
  have hRingData := hE.coordinates3.1 g C hV
  obtain ⟨-, ⟨c0, hc0, -⟩, -, hFiberProps⟩ := hE.equationData C.ring g (2 * g + 1) φ f hRingData hk hPhiOrder hfm
  let u : WeightedPlaneAndMonicCoefficients (2 * g + 1) 0 := (c0, fun i => i.elim0)
  obtain ⟨hsep, hFiberAux⟩ := hFiberProps 0 u hc0
  obtain ⟨Δ, x, hLabelHull, -, hx, hEvalData, hEvalAux⟩ :=
    hE.latticeData2 C.ring g (2 * g + 1) 0 φ f u hRingData hk hPhiOrder hfm hc0 hI
  obtain ⟨⟨D, ⟨hDenomData, hDenomAux⟩, -⟩, -⟩ := hE.equations2 C.ring g (2 * g + 1) φ f hRingData hk hPhiOrder hfm
  obtain ⟨hδ, hOrderSpec, -⟩ := hF g C hV
  have hcoeff : ∀ (c : Fin g → ℂ) b, (∑ i, c i • gapDifferential C i).coeff (nthGap C b - 1 : ℤ) = c b := by
    intro c b
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hEtaSumMem : ∀ c : Fin g → ℂ, ∑ i, c i • gapDifferential C i ∈ forms2 C.ring := fun c =>
    (hOrderSpec _).2 (by simp only [hcoeff])
  have hEtaRepresentation : ∀ i, ∃ a, RepresentsDifferential φ a D (gapDifferential C i) := by
    intro i
    have hi : gapDifferential C i ∈ forms2 C.ring := (hOrderSpec _).2 (by simp [hδ])
    exact ((hD C.ring g (2 * g + 1) φ f (gapDifferential C i) hRingData hk hPhiOrder hfm).1 hi.2).1 D hDenomAux
  choose a ha using hEtaRepresentation
  have hrep : ∀ c : Fin g → ℂ, RepresentsDifferential φ (∑ i, c i • a i) D (∑ i, c i • gapDifferential C i) := by
    intro c
    refine ⟨hDenomData.ne_zero, ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    simp only [Algebra.smul_def, algebraMap_mul_eq_smul4, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← algebraMap_mul_eq_smul4]
    rw [mul_assoc, (ha i).2]
    ring
  have hHullData := hL.hAddition3 1 (ℂ × ℂ) (LaurentBasics.planeCurvePropagation u Δ) hLabelHull
  have hcont : ∀ y : C.ring, ContinuousOn (fun z => x z y) (LaurentBasics.planeCurvePropagation u Δ).Ω := fun y =>
    hHullData.2.2.2.2.2.1 _ ((hEvalAux _).1 ⟨y, fun z _ => rfl⟩).1.1
  let _ : MeasurableSpace (LaurentBasics.planeCurvePropagation u Δ).Ω := borel _
  have : BorelSpace (LaurentBasics.planeCurvePropagation u Δ).Ω := ⟨rfl⟩
  obtain ⟨μ, -, hMeasureData, hMeasureAux⟩ := (hL.mass 1 (ℂ × ℂ) (LaurentBasics.planeCurvePropagation u Δ) hLabelHull).1.2.2.2
  have hQuotientMeasurable : ∀ y : C.ring,
      Measurable fun z : (LaurentBasics.planeCurvePropagation u Δ).Ω => x z.1 y / D.eval z.1.1 := by
    intro y
    have h1 : Continuous fun z : (LaurentBasics.planeCurvePropagation u Δ).Ω => x z.1 y := (hcont y).domRestrict
    have h2 : Continuous fun z : (LaurentBasics.planeCurvePropagation u Δ).Ω => D.eval z.1.1 :=
      (Polynomial.continuous D).comp (continuous_fst.comp continuous_subtype_val)
    simp only [div_eq_mul_inv]
    exact h1.measurable.mul h2.measurable.inv
  let w : (LaurentBasics.planeCurvePropagation u Δ).Ω → Fin g → ℂ := fun z i => x z.1 (a i) / D.eval z.1.1
  have hNormIntegral : ∀ c : Fin g → ℂ,
      differentialNormSq φ (∑ i, c i • a i) D = ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c
    rw [differential_norm_sq_eq_cover_mass hsep (fun T hT => (hFiberAux T).2.2 hT) hx,
      (hMeasureAux _ ((hQuotientMeasurable _).enorm.pow_const 2)).2]
    refine lintegral_congr fun z => ?_
    simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤ := fun c => by
    rw [← hNormIntegral]
    exact (hFE C.ring g (2 * g + 1) φ f _ D _ hRingData hk hPhiOrder hfm hI (hrep c)).2 (hEtaSumMem c)
  have hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c hc
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hc
    have hω : ∑ i, c i • gapDifferential C i ≠ 0 := fun h0 =>
      hb (by rw [← hcoeff c b, h0, HahnSeries.coeff_zero]; rfl)
    have hA : aeval φ.1 D ≠ 0 := aeval_ne_zero_of_monic_pole hPhiOrder hk hDenomData.ne_zero
    have ha0 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) ≠ 0 := by
      intro h0
      have h3 := (hrep c).2
      rw [h0, zero_mul, Polynomial.aeval_subalgebra_coe] at h3
      exact mul_ne_zero hA hω h3.symm
    let clearedSum : C.ring := (∑ i, c i • a i) * aeval φ D
    have hClearedSumNeZero : clearedSum ≠ 0 := fun h0 => by
      have h4 : (clearedSum : ℂ⸨X⸩) = 0 := by rw [h0]; rfl
      simp only [clearedSum, Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at h4
      exact mul_ne_zero ha0 hA h4
    obtain ⟨z0, hzMem, hCoordNe2⟩ : ∃ z ∈ u.separableRootLocus univ, x z clearedSum ≠ 0 := by
      by_contra hNonzero
      push Not at hNonzero
      exact hClearedSumNeZero (hEvalData _ hNonzero)
    have := hMeasureData
    let W : Set (LaurentBasics.planeCurvePropagation u Δ).Ω := {z | x z.1 clearedSum ≠ 0}
    have hWOpen : IsOpen W := isOpen_ne_fun (hcont clearedSum).domRestrict continuous_const
    have hWNonempty : W.Nonempty := ⟨⟨z0, hzMem⟩, hCoordNe2⟩
    have hWSubsetSupport : W ⊆ Function.support fun z => ‖∑ i, c i * w z i‖ₑ ^ 2 := by
      intro z hz
      have hsplit : x z.1 clearedSum = x z.1 (∑ i, c i • a i) * D.eval z.1.1 := by
        simp only [clearedSum]
        rw [map_mul, ← Polynomial.aeval_algHom_apply, (hx _ z.2).1, Polynomial.coe_aeval_eq_eval]
      have hw : ∑ i, c i * w z i = x z.1 (∑ i, c i • a i) / D.eval z.1.1 := by
        simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
      have hz' : x z.1 clearedSum ≠ 0 := hz
      rw [hsplit] at hz'
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz'
      simp only [Function.mem_support, hw]
      exact pow_ne_zero _ (enorm_ne_zero.2 (div_ne_zero h1 h2))
    rw [lintegral_pos_iff_support ((Finset.measurable_sum _ fun i _ =>
      (hQuotientMeasurable (a i)).const_mul _).enorm.pow_const 2)]
    exact lt_of_lt_of_le (hWOpen.measure_pos μ hWNonempty) (measure_mono hWSubsetSupport)
  obtain ⟨H, hH, hGramFormula⟩ := exists_posDef_gram_of_lintegral μ w (fun i => hQuotientMeasurable (a i)) hfin hpos
  refine ⟨φ, D, a, ?_, hrep, H, hH, fun c => (hNormIntegral c).trans (hGramFormula c)⟩
  rw [order_of_monic_pole hPhiOrder]
  omega

theorem hermitian_eq_of_re_quad_eq {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ c : Fin g → ℂ, (star c ⬝ᵥ A.mulVec c).re = (star c ⬝ᵥ B.mulVec c).re) : A = B := by
  rw [← sub_eq_zero]
  have hSubHermitian : (A - B).IsHermitian := hA.sub hB
  have h0 : ∀ c : Fin g → ℂ, (star c ⬝ᵥ (A - B).mulVec c).re = 0 := fun c => by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h c, sub_self]
  have hq : ∀ (i j : Fin g) (α : ℂ), i ≠ j →
      star (Pi.single i 1 + Pi.single j α : Fin g → ℂ) ⬝ᵥ
          (A - B).mulVec (Pi.single i 1 + Pi.single j α)
        = (A - B) i i + (A - B) i j * α + star α * (A - B) j i + star α * (A - B) j j * α := by
    intro i j α hij
    have hs : ∀ (l : Fin g) (b : ℂ), star (Pi.single l b : Fin g → ℂ) = Pi.single l (star b) := by
      intro l b; funext x; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
    rw [star_add, hs, hs, star_one]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : ∀ i : Fin g, (A - B) i i = 0 := by
    intro i
    have h1 := h0 (Pi.single i 1)
    have h2 : star (Pi.single i 1 : Fin g → ℂ) ⬝ᵥ (A - B).mulVec (Pi.single i 1) = (A - B) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h2] at h1
    have h3 := hSubHermitian.apply i i
    apply Complex.ext h1
    have := congrArg Complex.im h3
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  have e1 := h0 (Pi.single i 1 + Pi.single j 1)
  have e2 := h0 (Pi.single i 1 + Pi.single j Complex.I)
  rw [hq i j _ hij] at e1 e2
  have h3 := hSubHermitian.apply i j
  rw [hd i, hd j] at e1 e2
  rw [← h3] at e1 e2
  simp only [Complex.star_def, star_one, Complex.conj_I] at e1 e2
  have hz : (A - B) j i = 0 := by
    apply Complex.ext
    · simp at e1
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.zero_re]; linarith
    · simp at e2
      simp only [Matrix.sub_apply, Complex.sub_im, Complex.zero_im]; linarith
  rw [← h3, hz, star_zero]
  rfl

theorem differential_norm_sq_algEquiv {A A' : Subalgebra ℂ ℂ⸨X⸩} (e : A ≃ₐ[ℂ] A') (φ a : A) (D : ℂ[X]) :
    differentialNormSq (e φ) (e a) D = differentialNormSq φ a D := by
  unfold differentialNormSq
  congr 1; funext T
  let q : LaurentBasics.algHomFiber (e φ) T ≃ LaurentBasics.algHomFiber φ T :=
    { toFun := fun x => ⟨(x.1).comp e.toAlgHom, by simpa [LaurentBasics.algHomFiber] using x.2⟩
      invFun := fun x => ⟨(x.1).comp e.symm.toAlgHom, by simpa [LaurentBasics.algHomFiber] using x.2⟩
      left_inv := fun x => by ext y; simp
      right_inv := fun x => by ext y; simp }
  exact Eq.trans (tsum_congr fun x => rfl)
    (q.tsum_eq (fun x : LaurentBasics.algHomFiber φ T => ‖x.1 a / D.eval T‖ₑ ^ 2))

theorem order_map_of_leading_scaled_auto {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus2.IsLeadingScaledAuto μ Φ) {y : ℂ⸨X⸩}
    (hy : y ≠ 0) : (Φ y).order = y.order := by
  obtain ⟨h1, h2⟩ := hch y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  refine order_eq_of_first_nonzero_coeff3 h1 ?_
  rw [h2]
  refine mul_ne_zero (Units.ne_zero _) ?_
  have := HahnSeries.leadingCoeff_ne_zero.2 hy
  rwa [HahnSeries.leadingCoeff_eq] at this

theorem differential_gram_det_change (hL : BoxEstimates) (hE : FieldArithmeticInputs) (hF : FormRepresentationInput) (hD : ResidueDualityAndRepresentation) (hFE : FiniteNormIffRegularForm)
    {g : ℕ} (C : SaturatedFiltration ℂ g) (hV : C.IsStandard) (hI : IsIntegrallyClosed C.ring) (C' : SaturatedFiltration ℂ g)
    (μ : ℂˣ) (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (H H' : Matrix (Fin g) (Fin g) ℂ) (hX : C.IsAdmissibleZeta)
    (hV' : C'.IsStandard) (hRelated5 : C.EquivariantBasisChanges C' μ Φ) (hG : IsDifferentialGramMatrix C H) (hG' : IsDifferentialGramMatrix C' H') :
    H.det.re * ‖columnMinor C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, nthGap C a) * H'.det.re := by
  obtain ⟨φ, D, a, hOrderNeg4, hrep, -, -, -⟩ := exists_pos_def_differential_mass_matrix hL hE hF hD hFE C hV hI
  obtain ⟨hδ, hOrderSpec, ⟨-, hmono, hrange⟩, hiso⟩ := hF g C hV
  obtain ⟨-, hCurveSat, -, -⟩ := hF g C' hV'
  obtain ⟨hIsoData, hfo⟩ := hiso C' μ Φ hRelated5
  let e : C.ring ≃ₐ[ℂ] C'.ring :=
    (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hRelated5.2)
  have he : ∀ y : C.ring, (e y : ℂ⸨X⸩) = Φ y := fun y => rfl
  have hEtaMem : ∀ i, gapDifferential C i ∈ forms2 C.ring := fun i => (hOrderSpec _).2 (by simp [hδ])
  let M : Matrix (Fin g) (Fin g) ℂ := fun b i =>
    (Φ (gapDifferential C i) * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff (nthGap C' b - 1 : ℤ)
  have hEtaExpansion : ∀ i, Φ (gapDifferential C i) * laurentDerivative (Φ (HahnSeries.single 1 1)) = ∑ b, M b i • gapDifferential C' b :=
    fun i => (hCurveSat _).1 (hfo _ (hEtaMem i))
  have hPhiEtaSum : ∀ c : Fin g → ℂ, Φ (∑ i, c i • gapDifferential C i) * laurentDerivative (Φ (HahnSeries.single 1 1)) =
      ∑ b, (M.mulVec c) b • gapDifferential C' b := by
    intro c
    simp only [← algebraMap_mul_eq_smul4, map_sum, map_mul, AlgEquiv.commutes, Finset.sum_mul, Matrix.mulVec,
      dotProduct]
    simp only [mul_assoc, hEtaExpansion, ← algebraMap_mul_eq_smul4, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnn : ∀ (K : Matrix (Fin g) (Fin g) ℂ), K.PosDef → ∀ c : Fin g → ℂ,
      0 ≤ (star c ⬝ᵥ K.mulVec c).re := fun K hK c => by
    have h := hK.posSemidef.dotProduct_mulVec_nonneg c
    simpa using (Complex.le_def.1 h).1
  have hq : ∀ c : Fin g → ℂ, (star c ⬝ᵥ H.mulVec c).re =
      (star c ⬝ᵥ (M.conjTranspose * H' * M).mulVec c).re := by
    intro c
    have h1 := hG.2 c φ (∑ i, c i • a i) D hOrderNeg4 (hrep c)
    have hMappedRepresentation : RepresentsDifferential (e φ) (e (∑ i, c i • a i)) D (∑ b, (M.mulVec c) b • gapDifferential C' b) := by
      refine ⟨(hrep c).1, ?_⟩
      rw [← hPhiEtaSum, he, he, hIsoData, ← mul_assoc, ← map_mul, (hrep c).2, map_mul,
        Polynomial.aeval_subalgebra_coe, Polynomial.aeval_subalgebra_coe, he,
        Polynomial.aeval_algHom_apply]
      ring
    have hPhiNeZero : (φ : ℂ⸨X⸩) ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.order_zero] at hOrderNeg4; exact lt_irrefl _ hOrderNeg4
    have hMappedPhiOrderNeg : (e φ : ℂ⸨X⸩).order < 0 := by rw [he, order_map_of_leading_scaled_auto hRelated5.1 hPhiNeZero]; exact hOrderNeg4
    have h2 := hG'.2 (M.mulVec c) (e φ) (e (∑ i, c i • a i)) D hMappedPhiOrderNeg hMappedRepresentation
    rw [differential_norm_sq_algEquiv, h1] at h2
    rw [(ENNReal.ofReal_eq_ofReal_iff (hnn H hG.1 c) (hnn H' hG'.1 _)).1 h2]
    congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hHK : H = M.conjTranspose * H' * M :=
    hermitian_eq_of_re_quad_eq hG.1.1 (Matrix.isHermitian_conjTranspose_mul_mul M hG'.1.1) hq
  have hIndexPosMem : ∀ i, 1 ≤ nthGap C i ∧ nthGap C i ∈ C.order_nonpos_and_gap_encard_eq := fun i => by
    have hm' : nthGap C i ∈ (C.order_nonpos_and_gap_encard_eq : Set ℕ) := by rw [← hrange]; exact ⟨i, rfl⟩
    have hm : nthGap C i ∈ C.order_nonpos_and_gap_encard_eq := hm'
    exact ⟨(hV.range _ hm).1, hm⟩
  have hlead : ∀ i, (∀ m < (nthGap C i : ℤ) - 1,
      (Φ (gapDifferential C i) * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ (gapDifferential C i) * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff ((nthGap C i : ℤ) - 1) =
        ((μ ^ ((nthGap C i : ℤ) - 1 + 1) : ℂˣ) : ℂ) := fun i =>
    scaled_differential_leading_coeff hRelated5.1 (gap_differential_leading_coeff hV hX i (hIndexPosMem i).1 (hIndexPosMem i).2).1
      (gap_differential_leading_coeff hV hX i (hIndexPosMem i).1 (hIndexPosMem i).2).2
  let P : Matrix (Fin g) (Fin g) ℂ := fun r b => (gapDifferential C' b).coeff (nthGap C r - 1 : ℤ)
  let N : Matrix (Fin g) (Fin g) ℂ := fun r i =>
    (Φ (gapDifferential C i) * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff (nthGap C r - 1 : ℤ)
  have hPMEqN : P * M = N := by
    ext r i
    rw [Matrix.mul_apply]
    have := congrArg (fun y : ℂ⸨X⸩ => y.coeff (nthGap C r - 1 : ℤ)) (hEtaExpansion i)
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [show N r i = _ from this]
    exact Finset.sum_congr rfl fun b _ => mul_comm (P r b) (M b i)
  have hDetN : N.det = (μ : ℂ) ^ (∑ a, nthGap C a) := by
    rw [Matrix.det_of_isLowerTriangular N (fun r i hri => ?_)]
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [N]
      rw [(hlead i).2, sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
    · simp only [N]
      have : nthGap C r < nthGap C i := hmono hri
      exact (hlead i).1 _ (by omega)
  have hDetPEq : columnMinor C' C = P.det := by
    rw [columnMinor, ← Matrix.det_transpose]
    rfl
  have hDetH : H.det = star M.det * H'.det * M.det := by
    rw [hHK, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : ‖columnMinor C' C‖ * ‖M.det‖ = ‖(μ : ℂ)‖ ^ (∑ a, nthGap C a) := by
    rw [hDetPEq, ← norm_mul, ← Matrix.det_mul, hPMEqN, hDetN, norm_pow]
  have hDetEq24 : H.det.re = ‖M.det‖ ^ 2 * H'.det.re := by
    rw [hDetH, show star M.det * H'.det * M.det = star M.det * M.det * H'.det by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hDetEq24, pow_mul', ← hnorm]
  ring

end gram_change_of_norm_invariance

theorem gram_change_of_norm_invariance : GramChangeOfNormInvariance := by
  intro hL hE hF hD hFE hInv g C hV hI
  refine ⟨?_, fun C' μ Φ H H' hX hV' hRelated5 hG hG' =>
    gram_change_of_norm_invariance.differential_gram_det_change hL hE hF hD hFE C hV hI C' μ Φ H H' hX hV' hRelated5 hG hG'⟩
  obtain ⟨φ, D, a, hOrderNeg4, hrep, H, hH, hNormIntegral⟩ := gram_change_of_norm_invariance.exists_pos_def_differential_mass_matrix hL hE hF hD hFE C hV hI
  refine ⟨H, hH, fun c φ' a' D' hφ' hr => ?_⟩
  rw [← hNormIntegral c]
  exact hInv C.ring g φ' a' φ (∑ i, c i • a i) D' D _ (hE.coordinates3.1 g C hV) hI hφ' hOrderNeg4 hr (hrep c)

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
