module

public import AbcConjecture.Foundations.Spectral
public import AbcConjecture.Foundations.Tiling.SupportFunction.Defs
import AbcConjecture.Foundations.Tiling.SupportFunction.Shapes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open Flat (V1)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem V1_eq_halfPerimeter (y : V → E2) : V1 y = HalfPerimeter (Set.range y) := by
  simp only [V1, HalfPerimeter, SupportFunction.supp_range_eq_iSup]

theorem Vup_add_Vlow_eq_V1 (y : V → E2) : Vup y + LowerHalfIntrinsicVolume y = V1 y := by
  have hc := SupportFunction.continuous_supp_range y
  rw [V1_eq_halfPerimeter, Vup, LowerHalfIntrinsicVolume, HalfPerimeter, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set E2}

theorem continuous_supp (hK : Bornology.IsBounded K) : Continuous (supp K) := SupportFunction.continuous_supp hK

theorem firstIntrinsicVolume_singleton (p : E2) : HalfPerimeter {p} = 0 := by
  simp only [HalfPerimeter, SupportFunction.supp_singleton, SupportFunction.integral_dirForm_circle, zero_div]

private theorem firstIntrinsicVolume_empty : HalfPerimeter ∅ = 0 := by simp [HalfPerimeter, SupportFunction.supp_empty]

private theorem firstIntrinsicVolume_mono_of_nonempty (h : K ⊆ K') (hne : K.Nonempty) (hK' : Bornology.IsBounded K') :
    HalfPerimeter K ≤ HalfPerimeter K' := by
  simpa using SupportFunction.firstIntrinsicVolume_le_of_supportFunction_le (hK'.subset h) hK' 0 0 fun θ => by
    simpa [SupportFunction.dirForm_zero] using SupportFunction.supp_mono h hne hK' θ

theorem firstIntrinsicVolume_nonneg (hK : Bornology.IsBounded K) : 0 ≤ HalfPerimeter K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact firstIntrinsicVolume_empty.ge
  · exact firstIntrinsicVolume_singleton p ▸ firstIntrinsicVolume_mono_of_nonempty (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem firstIntrinsicVolume_mono (h : K ⊆ K') (hK' : Bornology.IsBounded K') : HalfPerimeter K ≤ HalfPerimeter K' := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact firstIntrinsicVolume_empty ▸ firstIntrinsicVolume_nonneg hK'
  · exact firstIntrinsicVolume_mono_of_nonempty h hne hK'

theorem firstIntrinsicVolume_convexHull (hK : Bornology.IsBounded K) : HalfPerimeter (convexHull ℝ K) = HalfPerimeter K := by
  rw [HalfPerimeter, HalfPerimeter, SupportFunction.supp_convexHull hK]

private theorem firstIntrinsicVolume_pair_eq_dist (p q : E2) : HalfPerimeter (Set.range ![p, q]) = dist p q := by
  simp only [HalfPerimeter, SupportFunction.supp_pair, SupportFunction.integral_max_dirForm_circle]
  ring

theorem dist_le_halfPerimeter (hK : Bornology.IsBounded K) {p q : E2} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ HalfPerimeter K := by
  rw [← firstIntrinsicVolume_pair_eq_dist]
  refine firstIntrinsicVolume_mono ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem firstIntrinsicVolume_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    HalfPerimeter (K + K') = HalfPerimeter K + HalfPerimeter K' := by
  simp only [HalfPerimeter, SupportFunction.supp_add hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_supp hK).intervalIntegrable _ _)
    ((continuous_supp hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem firstIntrinsicVolume_smul (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : HalfPerimeter (t • K) = t * HalfPerimeter K := by
  have _ := hK
  simp only [HalfPerimeter, SupportFunction.supp_smul K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem firstIntrinsicVolume_le_add_pi_mul_of_dist_le (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    HalfPerimeter K ≤ HalfPerimeter K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact firstIntrinsicVolume_empty ▸ add_nonneg (firstIntrinsicVolume_nonneg hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine SupportFunction.firstIntrinsicVolume_le_of_supportFunction_le hK hK' 0 δ fun θ => SupportFunction.supp_le hne fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [SupportFunction.dirForm_zero]
  linarith [SupportFunction.dirForm_le_add_dist θ p q, SupportFunction.le_supp hK' hq θ]

theorem exists_finset_halfPerimeter_sub_le (hK : Bornology.IsBounded K) (hne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset E2, S.Nonempty ∧ (S : Set E2) ⊆ K ∧ HalfPerimeter K - ε ≤ HalfPerimeter S := by
  have htb : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded htb _ hδ
  have hnear : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset E2 using hfin
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq, -⟩ := hnear p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := firstIntrinsicVolume_le_add_pi_mul_of_dist_le S.finite_toSet.isBounded hδ.le hnear
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem V1_nonneg (y : V → E2) : 0 ≤ V1 y := V1_eq_halfPerimeter y ▸ firstIntrinsicVolume_nonneg (SupportFunction.isBounded_range y)

theorem V1_le_of_mem_hull (y : V → E2) (y' : V' → E2) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    V1 y ≤ V1 y' := by
  rw [V1_eq_halfPerimeter, V1_eq_halfPerimeter, ← firstIntrinsicVolume_convexHull (SupportFunction.isBounded_range y')]
  exact firstIntrinsicVolume_mono (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (SupportFunction.isBounded_range y'))

theorem V1_congr_range (y : V → E2) (y' : V' → E2) (h : Set.range y = Set.range y') : V1 y = V1 y' := by
  rw [V1_eq_halfPerimeter, V1_eq_halfPerimeter, h]

theorem V1_smul (y : V → E2) {t : ℝ} (ht : 0 ≤ t) : V1 (fun v => t • y v) = t * V1 y := by
  rw [V1_eq_halfPerimeter, V1_eq_halfPerimeter, ← firstIntrinsicVolume_smul (SupportFunction.isBounded_range y) ht, Set.smul_set_range]

theorem V1_translate (y : V → E2) (c : E2) : V1 (fun v => y v + c) = V1 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact V1_congr_range _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [V1_eq_halfPerimeter, HalfPerimeter, SupportFunction.supp_range_translate]
  rw [intervalIntegral.integral_add ((SupportFunction.continuous_supp_range y).intervalIntegrable _ _)
    ((SupportFunction.continuous_dirForm c).intervalIntegrable _ _), SupportFunction.integral_dirForm_circle, add_zero]

theorem V1_const (p : E2) : V1 (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (V1_nonneg _)
  rw [V1_eq_halfPerimeter, ← firstIntrinsicVolume_singleton p]
  exact firstIntrinsicVolume_mono Set.range_const_subset Bornology.isBounded_singleton

theorem V1_le_of_dist (y y' : V → E2) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    V1 y ≤ V1 y' + Real.pi * δ := by
  rw [V1_eq_halfPerimeter, V1_eq_halfPerimeter]
  refine firstIntrinsicVolume_le_add_pi_mul_of_dist_le (SupportFunction.isBounded_range y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem V1_pair (p q : E2) : V1 ![p, q] = dist p q := by rw [V1_eq_halfPerimeter, firstIntrinsicVolume_pair_eq_dist]

theorem V1_triangle (p q r : E2) : V1 ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : E2, IntervalIntegrable (fun θ => |dirForm θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (SupportFunction.continuous_dirForm d).abs.intervalIntegrable _ _
  have h := SupportFunction.two_mul_halfPerimeter_eq_integral_width (SupportFunction.isBounded_range ![p, q, r])
  simp only [SupportFunction.width_triple] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), SupportFunction.integral_abs_dirForm, SupportFunction.integral_abs_dirForm,
    SupportFunction.integral_abs_dirForm] at h
  rw [V1_eq_halfPerimeter, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem dist_mk (a b c d : ℝ) : dist (!₂[a, b] : E2) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, SupportFunction.norm_eq_sqrt]
  congr 1
  simp; ring

theorem V1_trapezoid {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    V1 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := SupportFunction.two_mul_halfPerimeter_eq_half_circles (SupportFunction.isBounded_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [SupportFunction.integral_congr_Icc (by linarith) fun θ hθ => SupportFunction.supp_trapezoid_right (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    SupportFunction.integral_congr_Icc (by linarith) fun θ hθ => SupportFunction.supp_trapezoid_left (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    SupportFunction.integral_max_dirForm, SupportFunction.integral_max_dirForm, dist_mk, dist_mk, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [V1_eq_halfPerimeter]
  linarith

theorem sqrt_expand {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have hdiv : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have hrest : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have hfour : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, hfour]
  constructor <;> linarith

theorem le_Vup (k : V → E2) (i : V) : k i 1 ≤ Vup k := by
  have h := SupportFunction.integral_mono_cont Real.pi_pos.le (SupportFunction.continuous_dirForm (k i)) (SupportFunction.continuous_supp_range k)
    fun θ _ => SupportFunction.le_supp_range k i θ
  rw [SupportFunction.integral_dirForm_up] at h
  unfold Vup
  linarith

theorem neg_coord_le_Vlow (k : V → E2) (i : V) : -k i 1 ≤ LowerHalfIntrinsicVolume k := by
  have h := SupportFunction.integral_mono_cont (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (SupportFunction.continuous_dirForm (k i)) (SupportFunction.continuous_supp_range k) fun θ _ => SupportFunction.le_supp_range k i θ
  rw [SupportFunction.integral_dirForm_low] at h
  unfold LowerHalfIntrinsicVolume
  linarith

theorem Vup_translate [Nonempty V] (k : V → E2) (c : E2) : Vup (fun v => k v + c) = Vup k + c 1 := by
  simp only [Vup, SupportFunction.supp_range_translate]
  rw [intervalIntegral.integral_add ((SupportFunction.continuous_supp_range k).intervalIntegrable _ _)
    ((SupportFunction.continuous_dirForm c).intervalIntegrable _ _), SupportFunction.integral_dirForm_up]
  ring

theorem V1_corners (k : V → E2) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    V1 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = Vup k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have haa : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have hup : Vup (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = Vup k := by
    rw [Vup, Vup, SupportFunction.integral_congr_Icc hπ.le fun θ hθ => SupportFunction.supp_corners_up k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have hlow : LowerHalfIntrinsicVolume (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have hsin : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [LowerHalfIntrinsicVolume, two_mul Real.pi, SupportFunction.integral_congr_Icc (by linarith) fun θ hθ => SupportFunction.supp_corners_low k h (hsin θ hθ),
      SupportFunction.integral_max_dirForm, dist_mk, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 haa)]
    simp; ring
  rw [← Vup_add_Vlow_eq_V1, hup, hlow, add_assoc]

theorem top_rule (base : V → E2) (k : V' → E2) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    V1 (fun o : Option V => o.elim !₂[0, H] base) + Vup k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      V1 (Sum.elim base fun i => !₂[0, H] + k i) := by
  have hne : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := SupportFunction.supp_top_mono base k !₂[0, H] h0
  set A : Option V → E2 := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → E2 := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => supp (Set.range B) θ - supp (Set.range A) θ - supp (Set.range k) θ with hf
  have hcA := SupportFunction.continuous_supp_range A
  have hcB := SupportFunction.continuous_supp_range B
  have hck := SupportFunction.continuous_supp_range k
  have hcf : Continuous f := (hcB.fun_sub hcA).fun_sub hck
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have hφ0 : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have hψ0 : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have hψ1 : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have hψ2 : ψ ≤ Real.pi / 2 := min_le_right _ _
  have arc1 := SupportFunction.mul_le_integral (c := -(δ * (Y / H))) hφ0 hcf fun θ hθ => by
    linarith [hmono θ, SupportFunction.supp_le_radius_mul hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have arc2 := SupportFunction.mul_le_integral (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [SupportFunction.supp_top_add base k !₂[0, H] fun v => SupportFunction.dirForm_le_apex hH hϖ hY (hb v) hθ.1 hθ.2]
  have arc3 := SupportFunction.mul_le_integral (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, SupportFunction.supp_le_radius (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (Vup B - Vup A - Vup k) := by
    rw [intervalIntegral.integral_sub ((hcB.fun_sub hcA).intervalIntegrable _ _) (hck.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hcB.intervalIntegrable _ _) (hcA.intervalIntegrable _ _), Vup, Vup, Vup]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have hlow : LowerHalfIntrinsicVolume A ≤ LowerHalfIntrinsicVolume B :=
    div_le_div_of_nonneg_right (SupportFunction.integral_mono_cont (by linarith) hcA hcB fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (hφ0.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right hψ1 hδ
  have e3 : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg hφ0 (mul_nonneg hδ (hφ0.trans hφ1))
  have e4 : 0 ≤ ψ * δ := mul_nonneg hψ0 hδ
  rw [← Vup_add_Vlow_eq_V1, ← Vup_add_Vlow_eq_V1]
  linarith

theorem edge_rule (y : V → E2) {u v : V} {H : ℝ} (hu : y u = 0) (hv : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : E2) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    V1 (fun o : Option V => o.elim b y) - V1 y = V1 ![0, !₂[0, H], b] - H := by
  have hedge : V1 ![0, !₂[0, H]] = H := by
    rw [V1_pair, dist_zero_left, SupportFunction.norm_eq_sqrt]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := SupportFunction.supp_edge y hu hv hy b hb
  conv_rhs => enter [2]; rw [← hedge]
  simp only [V1_eq_halfPerimeter]
  exact le_antisymm
    (SupportFunction.firstIntrinsicVolume_sub_le_sub_of_supportFunction (SupportFunction.isBounded_range _) (SupportFunction.isBounded_range _) (SupportFunction.isBounded_range _)
      (SupportFunction.isBounded_range _) fun θ => (h θ).le)
    (SupportFunction.firstIntrinsicVolume_sub_le_sub_of_supportFunction (SupportFunction.isBounded_range _) (SupportFunction.isBounded_range _) (SupportFunction.isBounded_range _)
      (SupportFunction.isBounded_range _) fun θ => (h θ).ge)

theorem exists_mirror (F : Flat) (h : F.Homog) : ∃ G : Flat, G.Homog ∧
    ∀ x : Placed E2, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : E2 → E2 := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist_mk, dist_eq_norm, SupportFunction.norm_eq_sqrt, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have hsmul : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toPFun.comap σ, fun p q => by rw [PFun.comap_d, F.eucl, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← hsmul] at hx
  exact hx

end AbcFoundations.Tiling
