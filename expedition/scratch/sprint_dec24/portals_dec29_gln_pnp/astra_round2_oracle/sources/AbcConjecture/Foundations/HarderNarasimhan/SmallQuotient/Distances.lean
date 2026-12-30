module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.SmallQuotient
open HCone ValLat Fil
variable {L L' : Type*} [RkLat L] [RkLat L']

private theorem ell_le {x y : Fil L} {x' y' : Fil L'} {R δ : ℝ} (hx : x.Within R) (hy : y.Within R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    ell x y r ≤ ell x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => rel_of_le ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    rel_of_le (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, ell, ell,
      ← integral_add (integrable_rel x' y' r hr.le) int]
    refine integral_mono (integrable_rel x y r hr.le) ((integrable_rel x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using rel_nonneg _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrable_rel x y r hr.le) (integrable_rel x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using rel_nonneg _ _

private theorem integral_ell_le {x y : Fil L} {x' y' : Fil L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.Within R)
    (hy : y.Within R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, ell x y r ≤ (∫ r in Ioi 0, ell x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrableOn_ell x' y') int]
  exact setIntegral_mono_on (integrableOn_ell x y) ((integrableOn_ell x' y').add int) measurableSet_Ioi
    fun r hr => ell_le hx hy h hr

private theorem dist_sq_eq_ell (x y : Fil L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, ell x y r) + ∫ r in Ioi 0, ell y x r) := by
  have nonneg : ∀ x y : Fil L, 0 ≤ ∫ r in Ioi 0, ell x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => rel_nonneg _ _
  rw [dist_def, integral_add (integrableOn_ell x y) (integrableOn_ell y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem dist_sq_le_of_rel {x y : Fil L} {x' y' : Fil L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.Within R)
    (hy : y.Within R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [dist_sq_eq_ell, dist_sq_eq_ell]
  linarith [integral_ell_le hR hx hy h, integral_ell_le hR hy hx h']

theorem rel_le_rel_resMap (O S T : L) : rel S T ≤ rel (resMap O ⊤ S) (resMap O ⊤ T) + val O := by
  have e : rel (resMap O ⊤ S) (resMap O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := rel_triangle S (T ⊔ O) T
  have h₂ := rel_mono_left (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := rel_sup_left_le T O T
  have h₄ := RkLat.val_nonneg (O ⊓ T)
  rw [rel_of_le le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem dist_le_res (x y : Fil L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (res O ⊤ x) (res O ⊤ y) + ε := by
  have near : ∀ z : Fil L, ∀ᶠ R : ℝ≥0 in atTop, dist (clip R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendsto_clip z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((near x).and (near y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [RkLat.val_nonneg O]
  have sq := dist_sq_le_of_rel (x' := res O ⊤ (clip R x)) (y' := res O ⊤ (clip R y)) R.coe_nonneg
    (within_clip_self x R) (within_clip_self y R) (fun _ _ => rel_le_rel_resMap O _ _) fun _ _ => rel_le_rel_resMap O _ _
  have bounded : dist (clip R x) (clip R y) ≤ dist (res O ⊤ (clip R x)) (res O ⊤ (clip R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := res O ⊤ (clip R x)) (y := res O ⊤ (clip R y))) hε.le
    linarith [add_sq (dist (res O ⊤ (clip R x)) (res O ⊤ (clip R y))) (ε / 5)]
  have lip : ∀ z z' : Fil L, dist (res O ⊤ z) (res O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (res_lip O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (clip R x) (clip R y) y
  have h₂ := dist_triangle4 (res O ⊤ (clip R x)) (res O ⊤ x) (res O ⊤ y) (res O ⊤ (clip R y))
  have h₃ := lip y (clip R y)
  rw [dist_comm x (clip R x)] at h₁
  rw [dist_comm y (clip R y)] at h₃
  linarith [lip (clip R x) x]

theorem dist_map_box_sq_le {X Y : Type*} [MetricSpace X] [HCone X] [Hadamard X] [MetricSpace Y] [HCone Y]
    [Hadamard Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (Hadamard.dist_geo_left x y half))
  have h₂ := (hf _ _).trans_eq (Hadamard.dist_geo_right x y half)
  have cn := Hadamard.dist_midpoint_sq_le₂ (f x) (f y) (f (Hadamard.geo x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, HCone.dist_smul, Hadamard.mid, NNReal.coe_ofNat]
  nlinarith

end AbcFoundations.SmallQuotient
