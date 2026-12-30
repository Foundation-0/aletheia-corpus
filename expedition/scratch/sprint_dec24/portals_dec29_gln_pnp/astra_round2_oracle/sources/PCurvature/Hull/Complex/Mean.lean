import PCurvature.Hull.Complex.Above
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes NumberField Arch
open Arakelov.Places (Over powers numbers spot)
open Maass.Reduction.ValuationRanks.Valuations hiding spot numbers
variable [Ground] {ι κ μ E : Type} [Finite ι] [Finite κ] [Finite μ] [Field E] [NumberField E] {v : L.Place} {s t r ε : ℝ}
  {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] {Q : Width τ} (e : E →+* Qbar) (w : InfinitePlace E)

theorem Arch.Whole.mor {x : τ → E} (h : Whole s x) {a : L.Map ι κ} (n : Neutral.HasMap a) : ((scal fun i => e (x i)) • a).Mor 0 fun _ => s • matrices.infty :=
  ((Pascal.mor_scalar (h.size e)).comp (Lin.Map.mor_zero_iff.2 n)).congr (by simp [smul_def, diag_apply, funext_iff, Pascal.diag_apply, val_scal (h.size e).adm])

theorem arch_above_ne_zero : arch {v | Above e w v} ≠ 0 := fun zero => by
  obtain ⟨u, h⟩ := Units.dirichletUnitTheorem.exists_unit E w
  obtain ⟨δ, pos, small⟩ := (eventually_all.2 fun w' => eventually_imp_distrib_left.2 fun n => eventually_le_nhds (neg_pos.2 (h w' n))).exists_gt
  obtain ⟨c, p, big⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun w : InfinitePlace E => eventually_ge_atTop (Real.log (w u)))).exists
  have deep (w : InfinitePlace E) : Deep (-Real.log (w u)) fun i => w ((u : E) ^ τ.N i) :=
    (Deep.exp le_rfl).le fun i => by simp [Real.exp_mul, Real.exp_log (Units.pos_at_place u w)]
  have whole : Whole c fun i => (u : E) ^ τ.N i := ⟨fun _ => (RingOfIntegers.isIntegral_coe _).pow _, fun w => (deep w).mono (neg_le_neg (big w))⟩
  have k := Arch.liouville (whole.mor e (ι := Unit) .one) p (half_pos pos) (half_lt_self pos)
  have z {s} (l : s ≤ δ) : ∫ v, rkBelow v s ((scal fun i => e ((u : E) ^ τ.N i)) • (1 : L.Map Unit Unit)) ∂arch = 0 := integral_eq_zero_of_ae <| by
    filter_upwards [ae_arch_over, measure_eq_zero_iff_ae_notMem.1 zero] with v o no
    obtain ⟨w', a, -⟩ := existsUnique_above e o
    exact ((a.smul (whole.size e).adm (deep w') _ (s := 0) (by linarith [small w' fun k => no (k ▸ a)])).trans_eq ((powers o).r_of_nonpos pol_one.le le_rfl)).antisymm (by simp)
  rw [integral_sub (integrable_const _) (integrable_rkBelow ..), z le_rfl, z pos.le, range_smul (scal_ne_zero (whole.size e).adm (by simp))] at k
  simp [Lin.Map.range] at k; linarith

instance : IsProbabilityMeasure (placesOver e w) := ProbabilityTheory.cond_isProbabilityMeasure (arch_above_ne_zero e w)

variable {e w} in
theorem ae_placesOver {P : L.Place → Prop} : (∀ᵐ v ∂placesOver e w, P v) ↔ ∀ᵐ v, Above e w v → P v := by
  rw [placesOver, ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_iff (by simp), ae_restrict_iff' (isOpen_above e w).measurableSet, ae_arch]
  exact eventually_congr (Arakelov.Places.ae_over.mono fun v h => ⟨fun k a => k ((h none).1 a.1) a, fun k _ => k⟩)

theorem ae_above : ∀ᵐ v ∂placesOver e w, Above e w v := ae_placesOver.2 (by simp)

theorem integral_placesOver : ∃ m > 0, ∀ f : L.Place → ℝ, ∫ v in {v | Above e w v}, f v ∂arch = m * ∫ v, f v ∂placesOver e w :=
  have p := ENNReal.toReal_pos (arch_above_ne_zero e w) (by simp)
  ⟨_, p, by simp [placesOver, ProbabilityTheory.cond, p.ne']⟩

theorem meanRk_le {a : L.Map ι κ} {f : L.Place → ℝ} (i : Integrable f (placesOver e w)) (h : ∀ v, Above e w v → rkBelow v s a ≤ f v) :
    meanRk e w s a ≤ ∫ v, f v ∂placesOver e w := integral_mono_ae (integrable_rkBelow ..) i ((ae_above e w).mono h)

omit [NumberField E] in
@[simp] theorem meanRk_nonneg (s) (a : L.Map ι κ) : 0 ≤ meanRk e w s a := integral_nonneg fun _ => by simp

theorem meanRk_le_const {a : L.Map ι κ} (h : ∀ v, Above e w v → rkBelow v s a ≤ r) : meanRk e w s a ≤ r := by simpa using meanRk_le e w (integrable_const r) h

theorem meanRk_le_rk (s) (a : L.Map ι κ) : meanRk e w s a ≤ rk a.range := meanRk_le_const e w fun _ h => (powers h.1).r_le_rk ..

@[simp] theorem meanRk_zero (s) : meanRk e w s (0 : L.Map ι κ) = 0 := by simp [meanRk, rkBelow]

@[simp] theorem meanRk_neg (s) (a : L.Map ι κ) : meanRk e w s (-a) = meanRk e w s a := integral_congr_ae ((ae_above e w).mono fun _ h => (powers h.1).r_neg s)

@[gcongr] theorem meanRk_mono (a : L.Map ι κ) (l : s ≤ t) : meanRk e w s a ≤ meanRk e w t a := meanRk_le e w (integrable_rkBelow ..) fun _ h => (powers h.1).r_mono a l

theorem meanRk_add (s) (a b : L.Map ι κ) : meanRk e w s (a + b) ≤ meanRk e w s a + meanRk e w s b :=
  (meanRk_le e w ((integrable_rkBelow _ s a).add (integrable_rkBelow _ s b)) fun _ h => (powers h.1).r_add ..).trans_eq (integral_add (integrable_rkBelow ..) (integrable_rkBelow ..))

theorem meanRk_sum {α : Type} (s) (S : Finset α) (a : α → L.Map ι κ) : meanRk e w s (∑ l ∈ S, a l) ≤ ∑ l ∈ S, meanRk e w s (a l) :=
  Finset.le_sum_of_subadditive _ (by simp) (meanRk_add e w s) ..

theorem meanRk_le_add_rk (s) (a b : L.Map ι κ) : meanRk e w s a ≤ meanRk e w s b + rk (a - b).range := by
  grw [← meanRk_le_rk e w s, ← meanRk_add, add_sub_cancel]

theorem meanRk_comp (b : L.Map κ μ) (a : L.Map ι κ) (l : r ≤ s + t) : meanRk e w r (b.comp a) ≤ meanRk e w s b + meanRk e w t a := (meanRk_mono e w _ l).trans <|
  (meanRk_le e w ((integrable_rkBelow _ s b).add (integrable_rkBelow _ t a)) fun _ h => (powers h.1).r_comp ..).trans_eq (integral_add (integrable_rkBelow ..) (integrable_rkBelow ..))

theorem meanRk_neutral {a : L.Map ι κ} (h : Neutral.HasMap a) (l : s ≤ 0) : meanRk e w s a = 0 :=
  (meanRk_le_const e w fun _ k => ((powers k.1).r_of_nonpos (pol_neutral h).le l).le).antisymm (by simp)

theorem meanRk_proj {p : L.Map ι ι} (h : ∀ u, p (p u) = p u) (l : 0 < s) : meanRk e w s p = rk p.range := by
  refine (integral_congr_ae (g := fun _ => rk p.range) ((ae_above e w).mono fun v ⟨o, _⟩ => ((powers o).r_le_rk ..).antisymm ?_)).trans (by simp)
  have k := isProj v p.range
  rw [← k.range, ← (powers o).r_proj k.pol (fun _ => k.fix (k.mem _)) l]
  refine le_of_eq_of_le (congrArg _ ?_) ((powers o).r_comp_right s k.pol)
  ext1 u; obtain ⟨y, -, eq⟩ := Lin.Map.mem_image.1 (k.mem u); simp [← eq, h]

theorem meanRk_op (𝔉 : Frame matrices Q) (A : Space Q I ι) (B : Space Q J κ) {a : ∀ i, Matrix (J i) (I i) E}
    (adm : Entries Adm fun i => (a i).map e) (l : ∀ c < s, ∀ᶠ i in τ.𝒰, ∀ p q, w (a i p q) ≤ Real.exp (-c * τ.N i)) :
    meanRk e w s (𝔉.op A B fun i => (a i).map e) = 0 := (meanRk_le_const e w fun _ h => h.op 𝔉 A B adm l).antisymm (by simp)

theorem meanRk_smul {x : τ → E} (adm : Adm fun i => e (x i)) (l : ∀ c < t, ∀ᶠ i in τ.𝒰, w (x i) ≤ Real.exp (-c * τ.N i))
    (a : L.Map ι κ) (k : r ≤ t + s) : meanRk e w r ((scal fun i => e (x i)) • a) ≤ meanRk e w s a := meanRk_le e w (integrable_rkBelow ..) fun _ h => h.smul adm l a k

theorem exists_meanRk_le (pos : 0 < ε) : ∃ h > 0, ∀ {ι κ : Type} [Finite ι] [Finite κ] (u : L.Map ι κ) {X s},
    Bdl X → 0 < s → ht X ≤ h * s → dist X u.graph ≤ h → meanRk e w (-s) u ≤ ε := by
  obtain ⟨m, p, eq⟩ := integral_placesOver e w
  refine ⟨m * ε / 4, by positivity, fun u X s b pos h d => le_of_mul_le_mul_left ?_ p⟩
  grw [meanRk, ← eq, setIntegral_le_integral (integrable_rkBelow ..) (.of_forall (by simp)), Arch.poles_le b u (half_pos pos) (half_lt_self pos), h, d]
  field_simp; norm_num

theorem exists_meanRk_le_of_ht (pos : 0 < ε) : ∃ h > 0, ∀ {ι κ : Type} [Finite ι] [Finite κ] (u : L.Map ι κ),
    Bdl u.graph → ht u.graph ≤ h → meanRk e w (-ε) u ≤ ε :=
  have ⟨h, p, k⟩ := exists_meanRk_le e w pos
  ⟨h * ε, mul_pos p pos, fun u b l => k u (X := u.graph) b pos l ((dist_self _).trans_le p.le)⟩

theorem eventually_meanRk_le (a : L.Map ι κ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ s in atBot, meanRk e w s a ≤ ε := by
  obtain ⟨h, p, k⟩ := exists_meanRk_le e w pos
  obtain ⟨X, b, d⟩ := Metric.mem_closure_iff.1 (Degrees.dense a.graph) h p
  filter_upwards [eventually_lt_atBot 0, eventually_le_atBot (-(ht X / h))] with s n l
  simpa using k a b (neg_pos.2 n) ((div_le_iff₀' p).1 (le_neg.1 l)) ((dist_comm ..).trans_le d.le)
end PCurvatureTheory.Hull
