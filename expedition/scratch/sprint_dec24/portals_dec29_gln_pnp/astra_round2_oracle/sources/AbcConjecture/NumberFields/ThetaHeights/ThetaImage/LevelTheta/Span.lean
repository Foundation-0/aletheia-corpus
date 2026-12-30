module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Complex Matrix MeasureTheory Set UnitAddTorus

local instance instMeasureSpaceUnitAddCircle_abcConjecture : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleVolume_abcConjecture : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {g : ℕ}

private def realVector (x : Fin g → ℝ) : Fin g → ℂ := fun j => (x j : ℂ)

private def torusProj (x : Fin g → ℝ) : UnitAddTorus (Fin g) := fun j => (x j : UnitAddCircle)

private def unitBox : Set (Fin g → ℝ) := Set.pi univ fun _ => Ioc (0 : ℝ) 1

private def fourierMode (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (intVector k ⬝ᵥ z))

private lemma continuous_realVector : Continuous (realVector (g := g)) :=
  continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)

private lemma realVector_add_int (x : Fin g → ℝ) (m : Fin g → ℤ) :
    realVector (x + fun j => (m j : ℝ)) = realVector x + intVector m := by
  funext j; simp [realVector, intVector]

private lemma isOpenQuotientMap_torusProj : IsOpenQuotientMap (torusProj (g := g)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private def torusLift (P : (Fin g → ℝ) → ℂ) (t : UnitAddTorus (Fin g)) : ℂ :=
  P (Function.surjInv isOpenQuotientMap_torusProj.surjective t)

private lemma torusLift_apply (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (x : Fin g → ℝ) :
    torusLift P (torusProj x) = P x := by
  set y := Function.surjInv isOpenQuotientMap_torusProj.surjective (torusProj x)
  have hy : torusProj y = torusProj x := Function.surjInv_eq _ _
  have hn : ∀ j, ∃ n : ℤ, x j = y j + n := by
    intro j
    have h := congrFun hy j
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    exact ⟨n, by simp at hn; linarith⟩
  choose n hn using hn
  have hx : x = y + fun j => (n j : ℝ) := funext fun j => by simp [hn j]
  change P y = P x
  rw [hx, hP]

private lemma continuous_torusLift (P : (Fin g → ℝ) → ℂ) (hPc : Continuous P)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) : Continuous (torusLift P) := by
  rw [← isOpenQuotientMap_torusProj.continuous_comp_iff]
  have h : torusLift P ∘ torusProj = P := funext (torusLift_apply P hP)
  rw [h]
  exact hPc

private lemma measurableSet_unitBox : MeasurableSet (unitBox (g := g)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma unitBox_subset_Icc : unitBox (g := g) ⊆ Icc 0 1 := fun _ hx =>
  ⟨fun j => ((mem_univ_pi.mp hx) j).1.le, fun j => ((mem_univ_pi.mp hx) j).2⟩

private lemma volume_unitBox : volume (unitBox (g := g)) = 1 := by
  simp [unitBox, volume_pi_pi, Real.volume_Ioc]

private lemma integrableOn_unitBox {E : Type*} [NormedAddCommGroup E] {F : (Fin g → ℝ) → E}
    (hF : Continuous F) :
    IntegrableOn F unitBox :=
  (hF.continuousOn.integrableOn_Icc).mono_set unitBox_subset_Icc

private lemma setOf_Ioc_eq_unitBox :
    {x : Fin g → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin g → ℝ) i) ((0 : Fin g → ℝ) i + 1)} = unitBox := by
  ext x; simp [unitBox]

private lemma integral_torusLift (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) :
    ∫ t, torusLift P t = ∫ x in unitBox, P x := by
  rw [integral_preimage _ 0, setOf_Ioc_eq_unitBox]
  congr 1 with x
  exact torusLift_apply P hP x

private lemma integral_unitBox_add_real (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (t : Fin g → ℝ) :
    ∫ x in unitBox, P (t + x) = ∫ x in unitBox, P x := by
  have hPt : ∀ x (m : Fin g → ℤ), P (t + (x + fun j => (m j : ℝ))) = P (t + x) := by
    intro x m; rw [← add_assoc, hP]
  rw [← integral_torusLift P hP, ← integral_torusLift (fun x => P (t + x)) hPt]
  have h : ∀ s, torusLift (fun x => P (t + x)) s = torusLift P (torusProj t + s) := by
    intro s
    obtain ⟨x, rfl⟩ := isOpenQuotientMap_torusProj.surjective s
    rw [torusLift_apply _ hPt]
    have : torusProj t + torusProj x = torusProj (t + x) := rfl
    rw [this, torusLift_apply _ hP]
  simp_rw [h]
  exact integral_add_left_eq_self (torusLift P) (torusProj t)

private lemma single_eq_smul (j : Fin g) (c : ℂ) : Pi.single j c = c • Pi.single j (1 : ℂ) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma differentiableAt_integral_unitBox (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (w : Fin g → ℂ) (j : Fin g) (s₀ : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => ∫ x in unitBox, h (realVector x + (w + s • Pi.single j 1)))
      s₀ := by
  set e : Fin g → ℂ := Pi.single j 1
  have hmap : Continuous (fun p : (Fin g → ℝ) × ℂ => realVector p.1 + (w + p.2 • e)) :=
    (continuous_realVector.comp continuous_fst).add
      (continuous_const.add (continuous_snd.smul continuous_const))
  have hK : IsCompact ((fun p : (Fin g → ℝ) × ℂ => realVector p.1 + (w + p.2 • e)) ''
      (Icc 0 1 ×ˢ Metric.closedBall s₀ 2)) :=
    (isCompact_Icc.prod (isCompact_closedBall s₀ 2)).image hmap
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hcont : ∀ s : ℂ, Continuous (fun x : Fin g → ℝ => h (realVector x + (w + s • e))) :=
    fun s => hd.continuous.comp (continuous_realVector.add continuous_const)
  have hψ : ∀ x : Fin g → ℝ, Differentiable ℂ (fun s : ℂ => h (realVector x + (w + s • e))) :=
    fun x => hd.comp ((differentiable_id.smul_const e).const_add w |>.const_add (realVector x))
  have hderiv : ∀ (x : Fin g → ℝ) (s : ℂ),
      deriv (fun s : ℂ => h (realVector x + (w + s • e))) s =
        fderiv ℂ h (realVector x + (w + s • e)) e := by
    intro x s
    have h1 : HasDerivAt (fun s : ℂ => realVector x + (w + s • e)) e s := by
      simpa using (((hasDerivAt_id s).smul_const e).const_add w).const_add (realVector x)
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hmeas : Measurable (fun x : Fin g → ℝ =>
      deriv (fun s : ℂ => h (realVector x + (w + s • e))) s₀) := by
    simp_rw [hderiv]
    exact (measurable_fderiv_apply_const ℂ h e).comp
      (continuous_realVector.add continuous_const).measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun s x => deriv (fun s : ℂ => h (realVector x + (w + s • e))) s)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (integrableOn_unitBox (hcont s₀)) hmeas.aestronglyMeasurable ?_ ?_ ?_).2.differentiableAt
  · refine (ae_restrict_mem measurableSet_unitBox).mono fun x hx s hs => ?_
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hψ x).diffContOnCl
      (C := C) (c := s) fun z hz => hC _ ⟨(x, z), ⟨unitBox_subset_Icc hx, ?_⟩, rfl⟩
    · simpa using hb
    · rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_ball] at hs
      linarith [dist_triangle z s s₀]
  · exact integrableOn_unitBox continuous_const
  · exact Filter.Eventually.of_forall fun x s _ => ((hψ x) s).hasDerivAt

private lemma integral_unitBox_add_single (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + intVector m) = h z) (w : Fin g → ℂ) (j : Fin g) (s : ℂ) :
    ∫ x in unitBox, h (realVector x + (w + s • Pi.single j 1)) =
      ∫ x in unitBox, h (realVector x + w) := by
  set φ := fun s : ℂ => ∫ x in unitBox, h (realVector x + (w + s • Pi.single j 1)) with hφ
  have hφd := differentiableAt_integral_unitBox h hd w j
  have hper : ∀ (s : ℂ) (t : ℝ), φ (s + t) = φ s := by
    intro s t
    have hP : ∀ x (m : Fin g → ℤ), h (realVector (x + fun j => (m j : ℝ)) +
        (w + s • Pi.single j 1)) = h (realVector x + (w + s • Pi.single j 1)) := by
      intro x m; rw [realVector_add_int, add_right_comm, hp]
    have key := integral_unitBox_add_real (fun x => h (realVector x + (w + s • Pi.single j 1))) hP
      (Pi.single j t)
    have hv : ∀ x : Fin g → ℝ, realVector (Pi.single j t + x) + (w + s • Pi.single j 1) =
        realVector x + (w + (s + t) • Pi.single j 1) := by
      intro x; funext i
      by_cases hi : i = j
      · subst hi; simp [realVector]; ring
      · simp [realVector, hi]
    simp only [hv] at key
    exact key
  have hderiv : ∀ s₀, deriv φ s₀ = 0 := by
    intro s₀
    obtain ⟨L, hL⟩ : ∃ L, HasDerivAt φ L s₀ := ⟨_, (hφd s₀).hasDerivAt⟩
    have hL' : HasDerivAt φ L (s₀ + ((0 : ℝ) : ℂ)) := by simpa using hL
    have h1 := (hL'.comp_const_add s₀ ((0 : ℝ) : ℂ)).comp_ofReal
    have h2 : (fun r : ℝ => φ (s₀ + r)) = fun _ => φ s₀ := funext fun r => hper s₀ r
    rw [h2] at h1
    rw [hL.deriv]
    exact h1.unique (hasDerivAt_const _ _)
  have := is_const_of_deriv_eq_zero (fun s => hφd s) hderiv s 0
  simpa [hφ] using this

private lemma integral_unitBox_add_eq (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + intVector m) = h z) (w : Fin g → ℂ) :
    ∫ x in unitBox, h (realVector x + w) = ∫ x in unitBox, h (realVector x) := by
  have key : ∀ S : Finset (Fin g), ∫ x in unitBox, h (realVector x + ∑ j ∈ S, Pi.single j (w j)) =
      ∫ x in unitBox, h (realVector x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j (w j) : Fin g → ℂ), single_eq_smul,
        integral_unitBox_add_single h hd hp, ih]
  simpa [Finset.univ_sum_single] using key Finset.univ

private lemma summable_pi_prod_of_nonneg :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have hrest := summable_pi_prod_of_nonneg g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) hrest (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summable_exp_neg_abs :
    Summable fun n : ℤ => Real.exp (-(2 * Real.pi) * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-(2 * Real.pi)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring

private lemma intVector_dotProduct_realVector (k : Fin g → ℤ) (x : Fin g → ℝ) :
    intVector k ⬝ᵥ realVector x = ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [intVector, realVector, dotProduct]

private lemma fourierMode_add (k : Fin g → ℤ) (z z' : Fin g → ℂ) :
    fourierMode k (z + z') = fourierMode k z * fourierMode k z' := by
  simp only [fourierMode, dotProduct_add, mul_add, exp_add]

private lemma fourierMode_add_index (k l : Fin g → ℤ) (z : Fin g → ℂ) :
    fourierMode (k + l) z = fourierMode k z * fourierMode l z := by
  have h : intVector (k + l) = intVector k + intVector l := by funext j; simp [intVector]
  simp only [fourierMode, h, add_dotProduct, mul_add, exp_add]

private lemma fourierMode_zero_index (z : Fin g → ℂ) : fourierMode 0 z = 1 := by
  simp [fourierMode, intVector, dotProduct]

private lemma fourierMode_zero_right (k : Fin g → ℤ) : fourierMode k 0 = 1 := by
  simp [fourierMode]

private lemma fourierMode_neg_mul (k : Fin g → ℤ) (z : Fin g → ℂ) :
    fourierMode (-k) z * fourierMode k z = 1 := by
  rw [← fourierMode_add_index, neg_add_cancel, fourierMode_zero_index]

private lemma fourierMode_intVector (k m : Fin g → ℤ) : fourierMode k (intVector m) = 1 := by
  have h : intVector k ⬝ᵥ intVector m = ((∑ j, k j * m j : ℤ) : ℂ) := by
    simp [intVector, dotProduct]
  rw [fourierMode, h, show 2 * (Real.pi : ℂ) * I * ((∑ j, k j * m j : ℤ) : ℂ) =
    ((∑ j, k j * m j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma norm_fourierMode (k : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖fourierMode k z‖ = Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) := by
  rw [fourierMode, Complex.norm_exp]
  congr 1
  simp [intVector, dotProduct, Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private lemma norm_fourierMode_realVector (k : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖fourierMode k (realVector x)‖ = 1 := by
  rw [norm_fourierMode]
  simp [realVector]

private lemma differentiable_fourierMode (k : Fin g → ℤ) : Differentiable ℂ (fourierMode k) := by
  unfold fourierMode dotProduct
  fun_prop

private lemma mFourier_torusProj (k : Fin g → ℤ) (x : Fin g → ℝ) :
    mFourier k (torusProj x) = fourierMode k (realVector x) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply, fourierMode,
    intVector_dotProduct_realVector]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def torusCoeff (f : (Fin g → ℂ) → ℂ) (k : Fin g → ℤ) : ℂ :=
  ∫ x in unitBox, fourierMode (-k) (realVector x) * f (realVector x)

private lemma integral_fourierMode_mul_add (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + intVector m) = f z) (k : Fin g → ℤ) (w : Fin g → ℂ) :
    ∫ x in unitBox, fourierMode (-k) (realVector x) * f (realVector x + w) =
      fourierMode k w * torusCoeff f k := by
  have hh : Differentiable ℂ (fun z => fourierMode (-k) z * f z) :=
    (differentiable_fourierMode _).mul hd
  have hhp : ∀ z (m : Fin g → ℤ), fourierMode (-k) (z + intVector m) * f (z + intVector m) =
      fourierMode (-k) z * f z := by
    intro z m; rw [fourierMode_add, fourierMode_intVector, mul_one, hp]
  have key := integral_unitBox_add_eq (fun z => fourierMode (-k) z * f z) hh hhp w
  simp only [fourierMode_add] at key
  rw [torusCoeff, ← key, ← integral_const_mul]
  congr 1 with x
  have h1 := fourierMode_neg_mul k w
  linear_combination (-(fourierMode (-k) (realVector x) * f (realVector x + w))) * h1

private lemma torusCoeff_bound (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + intVector m) = f z) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ k, ‖torusCoeff f k‖ ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
  have hmap : Continuous (fun p : (Fin g → ℝ) × (Fin g → ℝ) =>
      realVector p.1 + I • realVector p.2) :=
    (continuous_realVector.comp continuous_fst).add
      ((continuous_realVector.comp continuous_snd).const_smul I)
  have hK : IsCompact ((fun p : (Fin g → ℝ) × (Fin g → ℝ) => realVector p.1 + I • realVector p.2)
      '' (Icc 0 1 ×ˢ Icc (-(fun _ => R)) (fun _ => R))) :=
    (isCompact_Icc.prod isCompact_Icc).image hmap
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨M, fun k => ?_⟩
  set y : Fin g → ℝ := fun j => if 0 ≤ k j then -R else R with hydef
  have hy : y ∈ Icc (-(fun _ => R)) (fun _ => R) := by
    constructor <;> intro j <;> simp only [y, Pi.neg_apply] <;> split_ifs <;> linarith
  have key := integral_fourierMode_mul_add f hd hp k (I • realVector y)
  have hc : torusCoeff f k = fourierMode (-k) (I • realVector y) *
      ∫ x in unitBox, fourierMode (-k) (realVector x) * f (realVector x + I • realVector y) := by
    rw [key, ← mul_assoc, fourierMode_neg_mul, one_mul]
  have hj : ∀ j, (((-k) j : ℤ) : ℝ) * ((I • realVector y) j).im = R * |(k j : ℝ)| := by
    intro j
    simp only [y, realVector, Pi.smul_apply, smul_eq_mul, Complex.mul_im, I_re, I_im,
      ofReal_re, ofReal_im, Pi.neg_apply, Int.cast_neg]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have h1 : ‖fourierMode (-k) (I • realVector y)‖ =
      Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
    rw [norm_fourierMode]
    simp_rw [hj, ← Finset.mul_sum]
    ring_nf
  have h2 : ‖∫ x in unitBox, fourierMode (-k) (realVector x) *
      f (realVector x + I • realVector y)‖ ≤ M := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitBox (g := g))
      (C := M) (by simp [volume_unitBox]) (f := fun x => fourierMode (-k) (realVector x) *
        f (realVector x + I • realVector y)) fun x hx => by
      rw [norm_mul, norm_fourierMode_realVector, one_mul]
      exact hM _ ⟨(x, y), ⟨unitBox_subset_Icc hx, hy⟩, rfl⟩
    simpa [Measure.real, volume_unitBox] using hb
  rw [hc, norm_mul, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma hasSum_torusCoeff (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + intVector m) = f z) (z : Fin g → ℂ) :
    HasSum (fun k => torusCoeff f k * fourierMode k z) (f z) := by
  set P : (Fin g → ℝ) → ℂ := fun x => f (realVector x + z) with hPdef
  have hPc : Continuous P := hd.continuous.comp (continuous_realVector.add continuous_const)
  have hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x := by
    intro x m; simp only [P]; rw [realVector_add_int, add_right_comm, hp]
  set F : C(UnitAddTorus (Fin g), ℂ) := ⟨torusLift P, continuous_torusLift P hPc hP⟩
  have hcoeff : ∀ k, mFourierCoeff F k = torusCoeff f k * fourierMode k z := by
    intro k
    rw [mFourierCoeff_eq_integral F k 0]
    rw [setOf_Ioc_eq_unitBox, mul_comm, ← integral_fourierMode_mul_add f hd hp k z]
    congr 1 with x
    change mFourier (-k) (torusProj x) • torusLift P (torusProj x) = _
    rw [torusLift_apply P hP, mFourier_torusProj, smul_eq_mul]
  set R : ℝ := ∑ j, |(z j).im| + 1 with hRdef
  obtain ⟨M, hM⟩ := torusCoeff_bound f hd hp R (by positivity)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0)
  have hmaj : Summable fun k : Fin g → ℤ => M * ∏ j, Real.exp (-(2 * Real.pi) * |(k j : ℝ)|) :=
    (summable_pi_prod_of_nonneg g (fun _ n => Real.exp (-(2 * Real.pi) * |(n : ℝ)|))
      (fun _ _ => (Real.exp_pos _).le) fun _ => summable_exp_neg_abs).mul_left M
  have hsum : Summable (mFourierCoeff F) := by
    refine Summable.of_norm_bounded hmaj fun k => ?_
    rw [hcoeff, norm_mul, norm_fourierMode, ← Real.exp_sum]
    have hexp : -(2 * Real.pi * R * ∑ j, |(k j : ℝ)|) + -(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)
        ≤ ∑ j, -(2 * Real.pi) * |(k j : ℝ)| := by
      have hle : -(∑ j, (k j : ℝ) * (z j).im) ≤ (R - 1) * ∑ j, |(k j : ℝ)| := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hb : |(z j).im| ≤ R - 1 := by
          rw [hRdef, add_sub_cancel_right]
          exact Finset.single_le_sum (f := fun i => |(z i).im|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h1 : -((k j : ℝ) * (z j).im) ≤ |(k j : ℝ)| * |(z j).im| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (k j : ℝ)]
      rw [← Finset.mul_sum]
      nlinarith [Real.pi_pos]
    calc ‖torusCoeff f k‖ * Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im))
        ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) *
          Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) :=
          mul_le_mul_of_nonneg_right (hM k) (Real.exp_pos _).le
      _ ≤ M * Real.exp (∑ j, -(2 * Real.pi) * |(k j : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hM0
  have key := hasSum_mFourier_series_apply_of_summable hsum (torusProj 0)
  have h0 : realVector (0 : Fin g → ℝ) = 0 := by funext j; simp [realVector]
  convert key using 1
  · funext k
    rw [hcoeff, mFourier_torusProj, smul_eq_mul, h0, fourierMode_zero_right, mul_one]
  · change _ = torusLift P (torusProj 0)
    rw [torusLift_apply P hP]
    simp [P, h0]

private lemma torusCoeff_add_smul {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (hf : IsLevelTheta a τ f) (k m : Fin g → ℤ) :
    fourierMode k (τ *ᵥ intVector m) * torusCoeff f k =
      exp (-(Real.pi * I * a * (intVector m ⬝ᵥ τ *ᵥ intVector m))) *
        torusCoeff f (k + (a : ℤ) • m) := by
  have hp : ∀ z (m : Fin g → ℤ), f (z + intVector m) = f z := fun z m => (hf.2 m z).1
  rw [← integral_fourierMode_mul_add f hf.1 hp k, torusCoeff, ← integral_const_mul]
  congr 1 with x
  rw [(hf.2 m (realVector x)).2]
  have hm : intVector (-((a : ℤ) • m)) = -((a : ℂ) • intVector m) := by
    funext j; simp [intVector]
  have h1 : fourierMode (-(k + (a : ℤ) • m)) (realVector x) = fourierMode (-k) (realVector x) *
      exp (-(2 * Real.pi * I * a * (intVector m ⬝ᵥ realVector x))) := by
    rw [neg_add, fourierMode_add_index]
    congr 1
    rw [fourierMode, hm, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring_nf
  rw [h1, show ∀ A B : ℂ, exp (-A - B) = exp (-A) * exp (-B) from fun A B => by
    rw [sub_eq_add_neg, exp_add]]
  ring

private lemma dotProduct_mulVec_comm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : u ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma quadForm_add_smul {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v u : Fin g → ℂ) (c : ℂ) :
    (v + c • u) ⬝ᵥ τ *ᵥ (v + c • u) =
      v ⬝ᵥ τ *ᵥ v + 2 * c * (v ⬝ᵥ τ *ᵥ u) + c ^ 2 * (u ⬝ᵥ τ *ᵥ u) := by
  have hs := dotProduct_mulVec_comm hτ u v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hs]
  ring

private def levelCoeff (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (k : Fin g → ℤ) : ℂ :=
  torusCoeff f k * exp (-(Real.pi * I / a * (intVector k ⬝ᵥ τ *ᵥ intVector k)))

private lemma levelCoeff_add_smul {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (ha : 0 < a) (hτ : τ.IsSymm) (hf : IsLevelTheta a τ f) (k m : Fin g → ℤ) :
    levelCoeff a τ f (k + (a : ℤ) • m) = levelCoeff a τ f k := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := torusCoeff_add_smul hf k m
  set A := Real.pi * I * a * (intVector m ⬝ᵥ τ *ᵥ intVector m)
  have hc : torusCoeff f (k + (a : ℤ) • m) =
      exp A * fourierMode k (τ *ᵥ intVector m) * torusCoeff f k := by
    rw [mul_assoc, h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hv : intVector (k + (a : ℤ) • m) = intVector k + (a : ℂ) • intVector m := by
    funext j; simp [intVector]
  rw [levelCoeff, levelCoeff, hc, hv, quadForm_add_smul hτ, fourierMode]
  rw [show ∀ X Y c Z : ℂ, X * Y * c * Z = c * (X * Y * Z) from fun _ _ _ _ => by ring,
    ← exp_add, ← exp_add]
  congr 2
  simp only [A]
  field_simp
  ring

theorem levelThetaSpan_holds : LevelThetaSpan := by
  intro g a τ ha hτ f hf
  have hp : ∀ z (m : Fin g → ℤ), f (z + intVector m) = f z := fun z m => (hf.2 m z).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpos : (0 : ℤ) < a := by exact_mod_cast ha
  set idx : (Fin g → Fin a) × (Fin g → ℤ) → (Fin g → ℤ) :=
    fun p => (fun j => ((p.1 j : ℕ) : ℤ)) + (a : ℤ) • p.2 with hidx
  have key : ∀ (r r' : ℕ) (s s' : ℤ), r < a → r' < a → (r : ℤ) + a * s = r' + a * s' →
      r = r' ∧ s = s' := by
    intro r r' s s' hr hr' h
    have h1 : ((r : ℤ) + a * s) % a = ((r' : ℤ) + a * s') % a := by rw [h]
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')] at h1
    have hrr : r = r' := by exact_mod_cast h1
    subst hrr
    exact ⟨rfl, mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne') (by linarith)⟩
  have hbij : Function.Bijective idx := by
    constructor
    · rintro ⟨u, n⟩ ⟨u', n'⟩ h
      have hj : ∀ j, (u j : ℕ) = u' j ∧ n j = n' j := fun j =>
        key _ _ _ _ (u j).2 (u' j).2 (by simpa [idx] using congrFun h j)
      exact Prod.ext (funext fun j => Fin.ext (hj j).1) (funext fun j => (hj j).2)
    · intro k
      refine ⟨(fun j => ⟨(k j % a).toNat, ?_⟩, fun j => k j / a), ?_⟩
      · have := Int.emod_nonneg (k j) hpos.ne'; have := Int.emod_lt_of_pos (k j) hpos; omega
      · funext j
        simp only [idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
        rw [Int.emod_def]
        ring
  set e := Equiv.ofBijective idx hbij
  have hterm : ∀ (z : Fin g → ℂ) (u : Fin g → Fin a) (n : Fin g → ℤ),
      levelCoeff a τ f (fun j => ((u j : ℕ) : ℤ)) *
        (let w : Fin g → ℂ := fun j => n j + (((u j : ℕ) : ℤ) : ℂ) / a;
          exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))) =
      torusCoeff f (idx (u, n)) * fourierMode (idx (u, n)) z := by
    intro z u n
    have hidxu : idx (u, n) = (fun j => ((u j : ℕ) : ℤ)) + (a : ℤ) • n := rfl
    rw [← levelCoeff_add_smul ha hτ.1 hf (fun j => ((u j : ℕ) : ℤ)) n, ← hidxu]
    have hw : (fun j => (n j : ℂ) + (((u j : ℕ) : ℤ) : ℂ) / a) =
        (a : ℂ)⁻¹ • intVector (idx (u, n)) := by
      funext j
      simp only [intVector, hidx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hw, levelCoeff, fourierMode, mul_assoc, ← exp_add]
    congr 2
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hfz : f = ∑ u : Fin g → Fin a, levelCoeff a τ f (fun j => ((u j : ℕ) : ℤ)) •
      levelTheta a τ (fun j => ((u j : ℕ) : ℤ)) := by
    funext z
    have hs := hasSum_torusCoeff f hf.1 hp z
    rw [← e.hasSum_iff] at hs
    have exists_place_above₆ : ∀ u : Fin g → Fin a,
        HasSum (fun n => ((fun k => torusCoeff f k * fourierMode k z) ∘ e) (u, n))
          (levelCoeff a τ f (fun j => ((u j : ℕ) : ℤ)) *
            levelTheta a τ (fun j => ((u j : ℕ) : ℤ)) z) := by
      intro u
      convert (hs.summable.prod_factor u).hasSum using 1
      rw [levelTheta, ← tsum_mul_left]
      exact tsum_congr fun n => hterm z u n
    have hsum := hs.prod_fiberwise exists_place_above₆
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hsum.unique (hasSum_fintype _)
  rw [hfz]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end AbcNumberFields.ThetaHeights
