import PCurvature.Hull.Unit.Code.Near
import GaussianModel.Foundations.Theta.Boxes

noncomputable section
namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations GaussianFoundations.Theta
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : Responses K L} {V : L.Div} {C h : ℝ}

variable {x : Idele K} {z : Adele K} {p : Place K} {j g k : ℕ}

namespace Test
variable (T : Test 𝓜)

theorem isStep_line (x) : IsStep (T.line x) := T.isTest.isStep_of_box x fun z _ z' _ e h =>
  Line.ext e (funext fun a => by simp +contextual only [line_mark, e, h])

theorem isStep_val (m x) : IsStep (T.val m x) := by
  simpa only [T.eq_top] using! ((T.isStep_line x).prod T.isTest.isStep).comp fun X => if X.2 = ⊤ then stack m (X.1.value m 0) else ⊥

theorem integrable (x) (F : Line 𝓜 → ℝ) : Integrable (fun z => F (T.line x z)) (law K) := ((T.isStep_line x).comp F).integrable

def count (g k : ℕ) (x : Idele K) : ℝ := ∫ z, (T.line x z).count g k ∂law K

structure Fits (h : ℝ) (p : Place K) (x : Idele K) : Prop where
  le_one : inorm x ≤ 1
  unit : ‖(T.N : p.adicCompletion K)‖ = 1
  bubbling (j : ℕ) (z) {m} : 0 < m →
    (T.line (x * primeIdele p ^ j) z).Bubbling (radius (x * primeIdele p ^ j)) p (ord p x) m (density K / inorm x) h

variable (𝓜) in
theorem exists_fits (pos : 0 < h) : ∃ b > 0, ∀ T : Test 𝓜, ∀ᶠ p in cofinite, ∀ x, inorm x ≤ b → T.Fits h p x := by
  obtain ⟨b, b0, B⟩ := eventually_fine.1 (card_box_bounds K)
  have d := density_pos K
  refine ⟨min b (min 1 (h * density K)), by positivity, fun T => ?_⟩
  filter_upwards [eventually_norm_nat K T.isTest.ne_zero, (exists_radii K).choose_spec.2.choose.eventually_cofinite_notMem,
    (tendsto_log_pnorm.const_mul_atTop (by positivity : 0 < h ^ 2 * density K)).eventually_ge_atTop (radiusSize K)] with p u S big x l
  simp only [le_min_iff] at l
  obtain ⟨-, v, e⟩ := (exists_radii K).choose_spec.2.choose_spec.choose_spec x l.2.1
  have x0 := inorm_pos x
  refine ⟨l.2.1, u, fun j z m m0 => ?_⟩
  have pts {a} (h : a ∈ Ideles.box (x * primeIdele p ^ j) z) :=
    (by ext; simp [Line.bubble] : ((T.line (x * primeIdele p ^ j) z).bubble p (ord p x) a).pts =
      {b ∈ Ideles.box (x * primeIdele p ^ j) z | p.valuation K (b - a) ≤ .exp (ord p x)}).trans (bubble_eq h)
  refine ⟨by positivity, pos, ?_, (e p S j).trans_le (v p), fun a m => ?_, fun a m => ⟨radius x, (e p S j).symm, ?_⟩⟩
  · grw [← (Nat.one_le_cast (α := ℝ)).2 m0, mul_one, ← mul_div_assoc, one_le_div x0, l.2.2]
  · rw [pts m, card_map, div_le_iff₀' x0]; exact (B x l.1 _).1
  rw [pts m]
  simp only [IsRadius, forall_mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, add_sub_add_left_eq_sub, add_ne_add_right]
  refine fun b m c n e => (isRadius l.2.1 _ b m c n e).imp_right fun H w => (H w).trans ?_
  grw [big]; ring_nf; rfl

theorem similar_bubble (u : ‖(T.N : p.adicCompletion K)‖ = 1) {a} (m : a ∈ Ideles.box (x * primeIdele p ^ j) z) :
    Similar ((T.line (x * primeIdele p ^ j) z).bubble p (ord p x) a) (T.line x (site (x * primeIdele p ^ j) z a)) a 1 :=
  ⟨one_ne_zero, fun b => by
    have e := mem_bubble (b := b) m
    have := T.isTest.site_bubble (b := b) u m
    simp only [Line.bubble, Line.restrict_pts, Line.restrict_mark, line_pts, line_mark, one_mul, mem_filter, add_sub_cancel_left]
    refine ⟨e, ?_⟩
    rw [← ite_and]; exact ite_congr (propext (e.trans and_comm)) (fun h => (this (e.2 h.symm)).symm) fun _ => rfl⟩

variable (𝓜) in
theorem exists_share (pos : 0 < h) : ∃ b > 0, ∀ (T : Test 𝓜) x x' z z', inorm x ≤ b → inorm x' ≤ b →
    |(T.line x z).share - (T.line x' z').share| ≤ h := by
  obtain ⟨b, b0, B⟩ := eventually_fine.1 ((IsTest.ball (K := K) one_ne_zero 0 (ρ := 2⁻¹) (by norm_num)).proportion_near Not (half_pos pos))
  refine ⟨b, b0, fun T x x' z z' l l' => ?_⟩
  have e x z : (T.line x z).readers = {a ∈ Ideles.box x z | ¬‖arch (site x z a) - 0‖ ≤ 2⁻¹} := by ext; rw [T.mem_readers]; simp
  have (x z) (l : inorm x ≤ b) : |(T.line x z).share - (law K).real {s | ¬‖arch s - 0‖ ≤ 2⁻¹}| < h / 2 := by
    rw [Line.share, e]; convert! B x l z
  grw [abs_sub_le _ _ _, this x z l, abs_sub_comm, this x' z' l', add_halves]

variable [Lines 𝓜]

theorem value_site (x z a m) : (T.line x (site x z a)).value m 0 = (T.line x z).value m a := by
  unfold Line.value
  rw [Lines.step_translate (T.line x z) (T.line x (site x z a)) (a := a) m (by simp [mem_box_site]), line_pts, card_box_site]; rfl

theorem integral_drop (u : ‖(T.N : p.adicCompletion K)‖ = 1) :
    ∫ z, (T.line (x * primeIdele p ^ j) z).drop g k p (ord p x) ∂law K = T.count g k x - T.count g k (x * primeIdele p ^ j) := by
  obtain ⟨i, e⟩ := integral_site (x * primeIdele p ^ j) (T.integrable x (·.count g k))
  rw [count, count, ← e, ← integral_sub i (T.integrable _ (·.count g k))]
  congr with z
  rw [Line.drop, ← expect_eq_sum_div_card, sub_left_inj]
  exact expect_congr rfl fun a m => ((T.similar_bubble u m).count_eq g k).symm

variable {T} (B : Bubbles 𝓜 C)
include B

theorem count_prime (F : T.Fits h p x) (m : 0 < g * k) (j : ℕ) : T.count g k (x * primeIdele p ^ j) ≤ T.count g k x + C * h := by
  have := mean_le_affine (integrable_const 0) (T.integrable _ (·.drop g k p (ord p x))) 1 (C * h) fun z _ =>
    (B.drop_nonneg _ g k (isRadius ((inorm_mul_prime x p j).trans F.le_one) z) (F.bubbling j z m)).trans (by rw [one_mul])
  rw [T.integral_drop F.unit, integral_zero] at this; linarith

theorem sum_count {S : Finset (Place K)} (l : inorm x ≤ 1) (F : ∀ p ∈ S, T.Fits h p (x / primeIdele p)) (m : 0 < g * k) :
    h * density K * ∑ p ∈ S, Real.log (pnorm p) / pnorm p * (T.count g k (x / primeIdele p) - T.count g k x - C * h) ≤ C * radiusSize K := by
  have x0 := inorm_pos x
  have i p := T.integrable x (·.drop g k p (ord p (x / primeIdele p)))
  have i' p := ((i p).sub' (integrable_const (C * h))).const_mul (h * (density K / inorm (x / primeIdele p)) * Real.log (pnorm p))
  have := mean_mono (integrable_finsetSum S fun p _ => i' p) (integrable_const _) fun z _ =>
    B.sum_drop (T.line x z) g k S (isRadius l z) (div_pos (radiusSize_pos K) x0).le fun p s => by
      simpa only [pow_one, div_mul_cancel] using (F p s).bubbling 1 z m
  rw [integral_finsetSum S fun p _ => i' p, integral_const, probReal_univ, one_smul, ← mul_div_assoc, le_div_iff₀ x0, sum_mul] at this
  rw [mul_sum]
  refine (sum_congr rfl fun p s => ?_).trans_le this
  have e := T.integral_drop (F p s).unit (x := x / primeIdele p) (j := 1) (g := g) (k := k)
  rw [pow_one, div_mul_cancel] at e
  rw [integral_const_mul, integral_sub (i p) (integrable_const _), e]
  simp [field]

theorem exists_congruent : ∃ C' > 0, ∀ g : ℕ, 0 < g → ∃ b > 0, ∀ T : Test 𝓜, ∀ᶠ p in cofinite, ∀ k > 0, ∀ x, inorm x ≤ b → ∀ j : ℕ,
    T.count g k x ≤ T.count g k (x * primeIdele p ^ j) + (g : ℝ)⁻¹ ^ 2 → ∀ h ≥ (g : ℝ)⁻¹,
      meanDist ((h / (g * k : ℕ) / inorm x * Real.log (pnorm p)) • 𝓜.div (some p))
        (T.val (g * k) (x * primeIdele p ^ j)) (T.val (g * k) x) ≤ C' * h := by
  have d := density_pos K
  have c := B.one_le
  refine ⟨C * (C + 2 + (density K)⁻¹), by positivity, fun g g0 => ?_⟩
  obtain ⟨h₀, p0, l1, l2⟩ : ∃ h₀ > 0, h₀ ≤ (g : ℝ)⁻¹ ^ 2 ∧ h₀ ≤ (g : ℝ)⁻¹ / density K := ⟨_, lt_min (by positivity) (by positivity), min_le_left .., min_le_right ..⟩
  obtain ⟨b, b0, F⟩ := exists_fits 𝓜 p0
  obtain ⟨b', b1, S⟩ := exists_share 𝓜 (h := (g : ℝ)⁻¹) (by positivity)
  refine ⟨min b b', lt_min b0 b1, fun T => (F T).mono fun p F k k0 x l j near h hg => ?_⟩
  rw [le_min_iff] at l
  specialize F x l.1
  have x0 := inorm_pos x
  have lp := log_pnorm_pos p
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hg
  rw [show h / (g * k : ℕ) / inorm x = h / density K / (g * k) * (density K / inorm x) by simp [field]]
  generalize e : (h / density K / (g * k) * (density K / inorm x) * Real.log (pnorm p)) • 𝓜.div (some p) = V
  have P : PosDiv V := e ▸ .smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity)
  obtain ⟨i, E⟩ := integral_site (x * primeIdele p ^ j) (integrable_dist (V := V) (T.isStep_val (g * k) (x * primeIdele p ^ j)) (T.isStep_val (g * k) x))
  refine (E.ge.trans (mean_le_affine i (T.integrable (x * primeIdele p ^ j) (·.drop g k p (ord p x))) (C * g)
    (C * ((g : ℝ)⁻¹ + h / density K + g * C * h₀)) fun z m => ?_)).trans ?_
  · have := B.congruent _ (isRadius ((inorm_mul_prime x p j).trans F.le_one) z) (F.bubbling j z (mul_pos g0 k0))
      (h' := h / density K) (by grw [l2, hg]) fun a m =>
        (T.similar_bubble F.unit m).share_eq ▸ S T _ _ _ _ l.2 ((inorm_mul_prime x p j).trans l.2)
    rw [div_le_iff₀ (mod_cast card_pos.2 ⟨0, zero_mem_box.2 m⟩)]
    refine le_trans (le_of_eq ?_) (this.trans (by rw [line_pts]; linarith))
    refine (sum_subset_zero_on_sdiff (T.line (x * primeIdele p ^ j) z).readers_subset (fun a m => ?_) fun a m => ?_).symm
    · rw [Finset.mem_sdiff, line_pts, T.mem_readers] at m
      simp [val, not_and.1 m.2 m.1]
    rw [T.mem_readers] at m
    have s := T.similar_bubble F.unit m.1
    simp only [val, m.2, ↓reduceIte, dist_red_stack, e, distAt_eq P, T.value_site]
    rw [s.value_eq]
  · grw [T.integral_drop F.unit, sub_le_iff_le_add'.2 near, l1]
    calc _ = C * ((C + 2) * (g : ℝ)⁻¹ + h / density K) := by field
      _ ≤ _ := by grw [hg.le]; ring_nf; rfl

end Test
end PCurvatureTheory.Hull.Thin
