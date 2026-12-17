/- Reading edition
Assembles analytic chart inputs into a model-level conclusion using a generator family of
chart data and inverse differences, coordinate norm lower bounds, scaled domination
estimates, and an effective energy statement.
-/

import P.GeometricBounds.W.WeightedSectionAndValuationReductions

noncomputable section

open Set ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticModel
open Hyperbolic2 (normSq2 Dominates2)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem nonempty_model_of_finite_over_adjoin {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (ImportedModel k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem mem_valuation_subring_of_integral (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def chartGeneratorFamily2 {d n : ℕ} {y : Fin d → K} (A : MonomialChartModel k y n) (t : Fin 3 → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Fin 3 → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.volume3 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.volume3 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem admissible_of_generators_mem {d n : ℕ} {y : Fin d → K} (A : MonomialChartModel k y n) (t : Fin 3 → K) (R : Subalgebra k K)
    (h : ∀ i, chartGeneratorFamily2 A t i ∈ R) : A.AdmissibleScale R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem val_mul49 (φ : ComplexPoint R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [ComplexPoint.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem val_pow2 (φ : ComplexPoint R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [ComplexPoint.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  simp only [ComplexPoint.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem val_ne_zero_of_inv_mem (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := val_mul49 φ hs hs'
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

private theorem one_le_norm_sq_of_coord_one {d : ℕ} {y : Fin (d + 2) → K} (hy1 : y 1 = 1) (φ : ComplexPoint R) : 1 ≤ normSq2 (φ.evalFamily y) := by
  have h := Finset.single_le_sum (f := fun a => ‖φ.evalFamily y a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ 1)
  show 1 ≤ ∑ a, ‖φ.evalFamily y a‖ ^ 2
  simpa [ComplexPoint.evalFamily, hy1, val_one2] using h

end Points

private theorem exists_coord_norm_bound_of_dominates [Algebra k ℂ] {n d : ℕ} {y : Fin (d + 2) → K} (A : MonomialChartModel k y (n + 1))
    {R : Subalgebra k K} (hR : AdmissibleBounds R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K} {e : ℕ} (hs : s ∈ R)
    (hdom : ∀ i, Dominates2 k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : ComplexPoint R, ‖φ.val s‖ ^ 2 * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) ≤ C * normSq2 (φ.evalFamily y) ^ e := by
  choose B hB using fun i : Fin (n + 2) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have hNormPowLe : normSq2 (φ.evalFamily fun a => y a ^ e) ≤ (d + 2) * normSq2 (φ.evalFamily y) ^ e := by
    calc normSq2 (φ.evalFamily fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [normSq2, ComplexPoint.evalFamily, val_pow2 φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), normSq2 (φ.evalFamily y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.evalFamily y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * normSq2 (φ.evalFamily y) ^ e := by simp
  have hN : 0 ≤ normSq2 (φ.evalFamily fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [val_mul49 φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, val_one2, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * normSq2 (φ.evalFamily fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * normSq2 (φ.evalFamily fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * normSq2 (φ.evalFamily y) ^ e) :=
        mul_le_mul_of_nonneg_left hNormPowLe (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * normSq2 (φ.evalFamily y) ^ e := by ring

private theorem effective_energy_sub_alpha_of_norm_bound [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : BranchedDomain (ComplexPoint R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = ComplexPoint.evalFamily ξ) (hPullback12 : U.IsRegularFunction (ComplexPoint.val s))
    (hNonzero : U.Ω.Nonempty) (hs : ∀ φ : ComplexPoint R, φ.val s ≠ 0) (hy : ∀ φ : ComplexPoint R, 1 ≤ normSq2 (φ.evalFamily y))
    (hC : ∀ φ : ComplexPoint R, ‖φ.val s‖ ^ 2 * (1 + normSq2 (φ.evalFamily ξ)) ≤ C * normSq2 (φ.evalFamily y) ^ e) :
    U.Vojta ((e : ℝ) • energy (ComplexPoint.evalFamily y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (ComplexPoint.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (hPullback12.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < normSq2 (ComplexPoint.evalFamily y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + normSq2 (U.p x) := by
      have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hExpEq : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • energy (ComplexPoint.evalFamily y) - U.α) : ComplexPoint R → ℝ) x) =
        normSq2 (ComplexPoint.evalFamily y x) ^ e / (1 + normSq2 (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, energy, BranchedDomain.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [hExpEq, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := hNonzero
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

theorem assemble_analytic_chart_input : CombinedInputsToLogWronskianBound := by
  intro hDerivationAux hAtlas hBase hGrowth hGroundFamily hRealization hAuxData hConstruction hFormAux formHeight hEstimate hClassFormBounds hPos k K _ _ _ _ n d D y hinj hy0
    hy1 hfin j
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((hDerivationAux k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0, fun a => ?_⟩⟩
    have hy : y a ∈ O := mem_valuation_subring_of_integral O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [placeVolumeSum, Matrix.det_isEmpty] using pow_le_one' (O.valuation_le_one ⟨y a, hy⟩) j
  | succ n =>
    have hTrdeg : HasTrdeg2 k K (n + 1) := ⟨_, hb⟩
    have hModelNonempty : Nonempty (ImportedModel k K) := nonempty_model_of_finite_over_adjoin y
    obtain ⟨A⟩ := hAtlas k K (n + 1) d y hModelNonempty hTrdeg hinj hy0 hy1
    obtain ⟨indexMap, hScaleEq⟩ := ((hDerivationAux k K (n + 1)).2 A.D).1 (d + 2) y halg
    have hDetNeZero : base_scale_input A.D (y ∘ indexMap) ≠ 0 := (((hDerivationAux k K (n + 1)).2 A.D).2.1 hTrdeg _).1 hScaleEq
    obtain ⟨c, hc⟩ := hBase k K (n + 1) (d + 2) y A hinj
    obtain ⟨s, e, hs, hdom⟩ := hGrowth k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    obtain ⟨R, U, hU, hu⟩ := hRealization k K _ (n + 1) A.affineCoordinates3 A.D (chartGeneratorFamily2 A ![(base_scale_input A.D (y ∘ indexMap))⁻¹, s, s⁻¹]) hModelNonempty
      A.basis A.dual
    obtain ⟨hRSpec, ht⟩ := admissible_of_generators_mem A _ R hu
    have hyR : ∀ a, y a ∈ R := fun a => (hRSpec.2.1 a).1
    have hBaseRelation := hFormAux k K (n + 1) d c y A R U hinj hy0 hy1 hc hRSpec hU
    obtain ⟨N, hNSpec, T, hcov, hdisc⟩ := hConstruction k K (n + 1) d c y A R U hinj hy0 hy1 hc hRSpec hU
    have hClassBound := hClassFormBounds (n + 1) d N c (ComplexPoint R) U (ComplexPoint.evalFamily y) (A.lossWeight U c) T _ _ hU.regular8 hBaseRelation.1
      (hBaseRelation.2 N hNSpec T hcov hdisc)
    have hindep := (hAuxData k K (n + 1) R U A.affineCoordinates3 (y ∘ indexMap) A.D hU (fun i => hyR _) hDetNeZero (ht 0)).1
    have hpos := hPos n d (ComplexPoint R) U (ComplexPoint.evalFamily y) (A.lossWeight U c) indexMap hU.regular8 hU.clopen.isOpen hBaseRelation.1 hindep hClassBound
    obtain ⟨C, hC⟩ := exists_coord_norm_bound_of_dominates A hU.bounds2 hyR hRSpec.1 (ht 1) hdom
    have hScaledMem : U.Vojta ((e : ℝ) • energy (ComplexPoint.evalFamily y) - U.α) :=
      effective_energy_sub_alpha_of_norm_bound U A.affineCoordinates3 y hU.proj (hU.hData27 s (ht 1)) hU.regular8.2.nonempty
        (fun φ => val_ne_zero_of_inv_mem φ (ht 1) (ht 2) hs) (one_le_norm_sq_of_coord_one hy1) hC
    obtain ⟨h, hh, hNonzero⟩ := hEstimate (n + 1) d e (ComplexPoint R) U (ComplexPoint.evalFamily y) (A.lossWeight U c) indexMap hU.regular8 hBaseRelation.1 hindep hClassBound
      hpos hScaledMem j
    have hcast : ((j + (n + 1) + 3 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    obtain ⟨f, hf, hfBound⟩ := formHeight k K (n + 1) d c y A R U hinj hy0 hy1 hc hRSpec hU (j + (n + 1) + 3) j
      ⟨h, by rw [hcast]; exact hh, hNonzero⟩
    obtain ⟨cc, hcc, hlv⟩ := ((hDerivationAux k K (n + 1)).2 A.D).2.2 D
    refine ⟨f * cc ^ (j + (n + 1) + 3), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨chartIndex, hChartCover⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := hGroundFamily k K (n + 1) d y (A.ring chartIndex : Set K) (A.z chartIndex) (A.a chartIndex) A.D O hy0 (A.chart2 chartIndex).2
      (fun x hx => hChartCover x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    have hValEq : O.valuation (A.monomialVolumeRatio chartIndex) = O.valuation (placeVolumeSum A.D u) := hu2.symm
    calc O.valuation (y a ^ j * (f * cc ^ (j + (n + 1) + 3)))
        = O.valuation (y a ^ j * f) * O.valuation cc ^ (j + (n + 1) + 3) := by rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (A.monomialVolumeRatio chartIndex) ^ (j + (n + 1) + 3) * O.valuation cc ^ (j + (n + 1) + 3) :=
        mul_le_mul_left (hfBound O chartIndex hChartCover a) _
      _ = O.valuation (placeVolumeSum D u) ^ (j + (n + 1) + 3) := by rw [hlv u, hValEq, map_mul, mul_pow, mul_comm]

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
