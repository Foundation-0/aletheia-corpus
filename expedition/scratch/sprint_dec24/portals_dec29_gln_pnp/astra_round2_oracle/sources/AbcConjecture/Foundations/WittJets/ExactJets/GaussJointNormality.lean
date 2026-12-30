module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
import AbcConjecture.Foundations.WittJets.ExactJets.GaussJointNormality.LaplaceTransform
import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums
import AbcConjecture.Foundations.Preliminaries.Filtrations.Flat

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone

theorem gauss_of_cone {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  Gauss.gauss_of_cone (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem eq_pi_of_gauss {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [RkLat L]

theorem Normal.of_law {y : Fil L} {v : ℝ≥0} (h : y.law = gaussianReal 0 v) : Normal y := by
  rw [Normal, Fil.nrm_sq_eq, h, Gauss.integral_sq_gaussianReal, Real.toNNReal_coe]
theorem Normal.atom {y : Fil L} (h : Normal y) (h0 : y ≠ 0) (a : ℝ) : y.law {a} = 0 := by
  have pos : 0 < nrm y ^ 2 := pow_pos ((nrm_nonneg y).lt_of_ne' (mt nrm_eq_zero.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem Normal.mass {y : Fil L} (h : Normal y) : mass L = 1 := by
  rw [← Fil.law_univ y, h, probReal_univ]
theorem Normal.subGaussian₃ {y : Fil L} (h : Normal y) : JetTheory.HasSubGaussianMoments y := fun k => by
  rw [h, Gauss.gaussianReal_sq, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_even_pow_normal]
  exact ⟨(integrable_pow_normal _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : CellAlg Ω L)

private theorem lev_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.lev (∑ j ∈ s, g j) = JetTheory.finsetBoxSum s fun j => C.lev (g j) := by
  rw [JetTheory.finsetBoxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.lev_zero
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.lev_add, ih, List.map_cons, List.foldr_cons]

private theorem isProbabilityMeasure (h : mass L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.val_cell _ .univ, C.cell_univ]; exact h)

variable {C} {z : Fil L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (rect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include rect hg eg

private theorem pairLaw_level : Fil.law2 (C.lev g) z = μ.map fun q => (g' q.1, q.2) :=
  Fil.jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.lev_step g hg eg]
    exact rect _ _ (hg measurableSet_Ici)

private theorem law_box_lev (b : ℝ≥0) : (b • z ⊞₂ C.lev g).law = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := Fil.law2_scale 1 b (C.lev g) z
  rw [Fil.scale_one, ← Fil.smul_def, pairLaw_level rect hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [box_comm, Fil.law_box, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section Coordinates
variable {J : Type} [Fintype J] (C : CellAlg (J → ℝ) L) {x : J → Fil L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.lev (f j) = x j)
include hf hx

private theorem exists_level_eq_boxSum (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.lev g = JetTheory.finsetBoxSum Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [lev_sum, C.lev_smul, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem integral_coord (j k : J) : ∫ q, q j * q k ∂C.ν = ip (x j) (x k) := by
  rw [← hx, ← hx, Fil.ip_eq_integral_law2, C.law2_lev, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end Coordinates

theorem joint_normal {J : Type} [Fintype J] (C : CellAlg (J → ℝ) L) {x : J → Fil L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.lev (f j) = x j) {z : Fil L} (hz : ∀ a, C.KeepsSub (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), Normal (b • z ⊞₂ JetTheory.finsetBoxSum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * ip (x j) (x k) + 2 * b * ∑ j, c j * ip (x j) z + b ^ 2 * nrm z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, rect, -⟩ := C.exists_joint hz
  have prob : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).mass, ← Fil.law_univ z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, prob, fst, rect, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have meas : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, lev⟩ := exists_level_eq_boxSum C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [Normal, ← lev, law_box_lev rect (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have xx : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = ip (x j) (x k) := fun j k => by
    rw [← integral_coord C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = ip (x j) z := fun j => by
    rw [← hx, Fil.ip_eq_integral_law2, pairLaw_level rect (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have zx : ∀ j, ∫ q, q.2 * q.1 j ∂μ = ip (x j) z := fun j => by simpa only [mul_comm] using xz j
  have zz : ∫ q, q.2 * q.2 ∂μ = nrm z ^ 2 := by
    rw [Fil.nrm_sq_eq, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := Gauss.gauss_of_cone meas cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, xx, xz, zx, zz, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem cells_normal {J : Type} [Fintype J] (C : CellAlg (J → ℝ) L) {x : J → Fil L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.lev (f j) = x j)
    (h : ∀ a : J → ℝ≥0, Normal (JetTheory.finsetBoxSum Finset.univ fun j => a j • x j))
    (orth : ∀ j k, j ≠ k → ip (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (nrm (x j) ^ 2).toNNReal := by
  have := isProbabilityMeasure C (h 0).mass
  refine eq_pi_of_gauss _ _ fun c => (gauss_of_cone C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, lev⟩ := exists_level_eq_boxSum C hf hx a
    have normal := h a
    rw [Normal, ← lev, C.law_lev, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * ip (x j) (x k) = c j ^ 2 * nrm (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [orth j k hk.symm, mul_zero],
        coneInner_self, ← sq]
    simp only [integral_coord C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem normal_box_opp {V V' z : Fil L} (o : Fil.Opp V V') (k : Fil.Keeps V V' z)
    (h : ∀ a b : ℝ≥0, Normal (a • z ⊞₂ b • V)) (c : ℝ≥0) : Normal (z ⊞₂ c • V') := by
  have comm : Fil.Comm (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.keeps_left, o.keeps_right⟩⟩
  obtain ⟨C, coord, keeps⟩ := comm.exists_cells
  obtain ⟨f, ef, lev, lev'⟩ := Fil.exists_coord C coord ()
  obtain ⟨μ, _, -, rect, law⟩ := joint_normal C (x := fun _ => V) (f := fun _ => f) (fun _ => ef) (fun _ => lev)
    (fun a => keeps _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, ef] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := law_box_lev rect (by fun_prop) eg 1
  rw [one_smul, C.lev_smul, lev'] at box
  exact .of_law (box.trans (law (fun _ => -c) _))

end AbcFoundations.WittJets
