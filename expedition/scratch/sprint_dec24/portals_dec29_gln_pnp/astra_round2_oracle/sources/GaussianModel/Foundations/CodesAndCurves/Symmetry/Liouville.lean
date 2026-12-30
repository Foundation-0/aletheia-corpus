import GaussianModel.Foundations.Integers.LocalDistance
import GaussianModel.Foundations.Integers.PrimeIntervals
import GaussianModel.Foundations.CodesAndCurves.Translation

noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Places Sheaf Probe
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Z : Flow}

section
variable (v : L.Place) (a : ℝ) (X Y K : L.Sub ι)

def locLoss : ℝ := dist X Y - locDist v a X Y

theorem locLoss_nonneg : 0 ≤ locLoss v a X Y := sub_nonneg.2 (locDist_le ..)

theorem locLoss_eq : locLoss v a X Y = 2 * (rk (X ⊔ Y) - locRk v a X Y) := by rw [locLoss, locDist_eq, dist_eq_two_mul_excess, exc]; ring

theorem locLoss_le_add : locLoss v a X K ≤ locLoss v a Y K + 2 * dist Y X := by
  have := locDist_le_add v a Y K X K
  rw [dist_self] at this; unfold locLoss; linarith [dist_triangle_left X K Y]

variable {a} (p : 0 < a)
include p

theorem abs_dist_sub_le : |dist X K - dist Y K| ≤ locDist v a X Y + (locLoss v a X K + locLoss v a Y K) := by
  rw [abs_le, locLoss, locLoss]
  constructor <;> linarith [locDist_triangle v X Y K p, locDist_triangle v Y X K p, locDist_comm v a X Y, locDist_le v a X K, locDist_le v a Y K]

theorem locRk_map_le (f : Mat ι κ) :
    locRk v a (X.map f) (Y.map f) - rk (Y.map f) ≤ locRk v a X Y - rk Y + (rk (X ⊔ ker f) - locRk v a X (ker f)) := by
  induction X using isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  induction Y using isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Y y
  have le {X : L.Sub ι} (x : Bdl X) : (sheaf X).map f ≤ sheaf (X.map f) := le_sheaf (Bdl.map x) (by simp [x])
  have h₁ := lenTo_sup_sub_le (le x) (sheaf (Y.map f)) v a
  have h₂ := lenTo_sup_sub_le (le y) ((sheaf X).map f) v a
  have h₃ := lenTo_map_le f (le_sup_right : sheaf Y ≤ sheaf X ⊔ sheaf Y) v a
  have h₄ := lenTo_map_le f (le_top : sheaf X ⊔ ker f ≤ ⊤) v a
  rw [sup_comm, sup_comm ((sheaf Y).map f)] at h₂
  rw [Lin.Sub.map_sup] at h₃ h₄
  rw [show (ker f : L.Sheaf ι).map f = ⊥ from le_bot_iff.1 (map_le_iff.2 le_rfl), sup_bot_eq, lenTo_top v p.le, ← sheaf_top,
    ← sheaf_map f (Class.top _), lenTo_sheaf (Bdl.map Bdl.top) v p.le, ← sheaf_ker] at h₄
  have r := rk_comap f (X.map f)
  rw [Lin.Sub.comap_map, excess_of_ge₂ (Lin.Sub.map_mono f le_top)] at r
  refine le_of_mul_le_mul_left ?_ p
  rw [r]
  linarith [mul_locRk v p.le x y, mul_locRk v p.le (Bdl.map (f := f) x) (Bdl.map (f := f) y), mul_locRk v p.le x (Bdl.comap (f := f) Bdl.bot),
    lenTo_sheaf (Bdl.map (f := f) x) v p.le, lenTo_sheaf (Bdl.map (f := f) y) v p.le, lenTo_sheaf y v p.le]

theorem locRk_comap_le (f : Mat κ ι) :
    locRk v a (X.comap f) (Y.comap f) - rk (Y.comap f) ≤ locRk v a X Y - rk Y + (rk (Y ⊔ .map f ⊤) - locRk v a Y (.map f ⊤)) := by
  induction X using isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  induction Y using isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Y y
  set H := sheaf (X.comap f) ⊔ sheaf (Y.comap f) with e
  have l : H.map f ≤ sheaf X ⊔ sheaf Y := by
    rw [e, sheaf_comap f x, sheaf_comap f y, Lin.Sub.map_sup]; exact sup_le_sup (map_le_iff.2 le_rfl) (map_le_iff.2 le_rfl)
  have h₁ := (lenTo_sup_sub_le (Lin.Sub.map_mono f le_top) (sheaf Y) v a).trans (lenTo_map_le f (le_top : H ≤ ⊤) v a)
  rw [lenTo_top v p.le, ← sheaf_top, ← sheaf_map f (Class.top _), sup_comm] at h₁
  refine le_of_mul_le_mul_left ?_ p
  rw [rk_comap, exc, sup_comm _ Y]
  linarith [mul_locRk v p.le x y, mul_locRk v p.le (Bdl.comap (f := f) x) (Bdl.comap (f := f) y), mul_locRk v p.le y (Bdl.map (f := f) Bdl.top),
    lenTo_mono (sup_le l le_sup_right) v (le_refl a)]

theorem locDist_map_le (f : Mat ι κ) :
    locDist v a (X.map f) (Y.map f) ≤ locDist v a X Y + (locLoss v a X (ker f) + locLoss v a Y (ker f)) := by
  simp only [locDist_eq, locLoss_eq]
  linarith [locRk_map_le v X Y p f, locRk_map_le v Y X p f, locRk_comm v a X Y, locRk_comm v a (X.map f) (Y.map f), locRk_le v a X (ker f),
    locRk_le v a Y (ker f)]

theorem locDist_comap_le (f : Mat κ ι) :
    locDist v a (X.comap f) (Y.comap f) ≤ locDist v a X Y + (locLoss v a X (.map f ⊤) + locLoss v a Y (.map f ⊤)) := by
  simp only [locDist_eq, locLoss_eq]
  linarith [locRk_comap_le v X Y p f, locRk_comap_le v Y X p f, locRk_comm v a X Y, locRk_comm v a (X.comap f) (Y.comap f),
    locRk_le v a X (.map f ⊤), locRk_le v a Y (.map f ⊤)]

end

variable (D : PrimeDivisors L Nat.Primes) {h ε : ℝ} {X K : L.Sub ι}

abbrev depth (x : PrimePlace L) : ℝ := Real.log x.1 / x.1 * order (D.div x.1) x.2

theorem most_depth_pos : ∀ᶠ x in most D, 0 < depth D x := (likely_order_pos.filter_mono most_le_likely).mono fun _ => mul_pos (weight_pos _)

theorem ae_window (ℓ P) : ∀ᵐ x ∂window D ℓ P, Real.log x.1 ∈ Set.Ico P (P + ℓ) ∧ 0 < depth D x := by
  rw [ae_iff, window_apply]
  exact Finset.sum_eq_zero fun p m => mul_eq_zero_of_right _ <| ae_iff.1 <| (ae_order_pos D p).mono fun v h => ⟨mem_primesIn.1 m, mul_pos (weight_pos _) h⟩

theorem window_loss_le (p : 0 < h) (e : 0 < ε) (X K : L.Sub ι) (ℓ P) : window D ℓ P {x | ε ≤ locLoss x.2 (h * depth D x) X K} ≤
    .ofReal ((∑ q ∈ primesIn ℓ P, loss ((h * (Real.log q / q)) • D.div q) X K) / (h * ε)) := by
  rw [window_apply, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun q _ =>
    div_nonneg (loss_nonneg (smul_nonneg (mul_pos p (weight_pos q)).le (D.div_nonneg q)) ..) (by positivity)]
  refine Finset.sum_le_sum fun q _ => ?_
  have w := weight_pos q
  simp only [depth, Set.mem_ofPred_eq, ← mul_assoc]
  generalize Real.log q / q = t at w
  have m := (measurable_order (D.div q)).const_mul (h * t)
  have i : Integrable (fun v => locDist v (h * t * order (D.div q) v) X K) (placesOver D q) :=
    .of_bound (measurable_locDist X K measurable_id m).aestronglyMeasurable _
      (.of_forall fun _ => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))
  grw [placesOver_lt_le (f := fun v => locLoss v (h * t * order (D.div q) v) X K) ((integrable_const _).sub i) (fun _ => locLoss_nonneg ..) e,
    ← ENNReal.ofReal_mul w.le]
  simp only [locLoss]
  rw [integral_sub (integrable_const _) i, integral_const, integral_placesOver, integral_locDist_mul _ _ (D.div_nonneg q) (mul_pos p w)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp [loss, lenDist, D.divisorDegree_div]; field_simp

theorem tendsto_most {f : PrimePlace L → ℝ} (n : ∀ x, 0 ≤ f x) (H : ∀ ε > 0, ∀ ℓ, Tendsto (fun P => window D ℓ P {x | 5 * ε ≤ f x}) atTop (𝓝 0)) :
    Tendsto f (most D) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun x => l.trans_le (n x), fun ε e => most_iff.1 fun ℓ => by
    simpa [mul_div_cancel₀] using H (ε / 5) (by positivity) ℓ⟩

theorem tendsto_loss (p : 0 < h) (X) (k : Bdl K) : Tendsto (fun x : PrimePlace L => locLoss x.2 (h * depth D x) X K) (most D) (𝓝 0) := by
  refine tendsto_most D (fun _ => locLoss_nonneg ..) fun ε e ℓ => ?_
  obtain ⟨Y, y, d⟩ := Degrees.dense.exists_dist_lt X e
  have s := ((separate_primes D).smul fun q => (mul_pos p (weight_pos q)).le).summable y k
  have t : Tendsto (fun P => ∑ q ∈ primesIn ℓ P, loss ((h * (Real.log q / q)) • D.div q) Y K) atTop (𝓝 0) := fun U u =>
    have ⟨t, H⟩ := s.vanishing u
    (eventually_primesIn t.eventually_cofinite_notMem ℓ).mono fun P m => H _ (Finset.disjoint_left.2 m)
  refine tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (t.div_const (h * ε))) fun P =>
    (measure_mono fun x (l : 5 * ε ≤ _) => ?_).trans (window_loss_le D p e Y K ℓ P)
  change ε ≤ _; linarith [locLoss_le_add x.2 (h * depth D x) X Y K, dist_comm X Y]

theorem tendsto_loss_low {A : Z → L.Sub ι} (c : UniformContinuous A) (cheap : SubspaceFamilyCondition A) (p : 0 < h) (k : Neutral K) (θ : Classes D Z) (z) :
    Tendsto (fun x : PrimePlace L => locLoss x.2 (h * depth D x) (A (z * (θ.cls x)⁻¹)) K) (most D) (𝓝 0) := by
  refine tendsto_most D (fun _ => locLoss_nonneg ..) fun ε e ℓ => ?_
  obtain ⟨δ, d, hδ⟩ := Metric.uniformContinuous_iff.1 c ε e
  obtain ⟨q, s, hq⟩ := exists_cells (Z.isCompact_setOf_pos_mem_Icc (-ℓ) 0) d
  obtain ⟨C, H⟩ := cheap ε e
  choose Y y near low using fun σ P => H (z * σ * Z.real (-P))
  have t σ : Tendsto (fun P => window D ℓ P {x | ε ≤ locLoss x.2 (h * depth D x) (Y σ P) K}) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * Z.exp (z * σ))).const_mul 2).div_const (h * ε))
    refine tendsto_nhds_bot_mono' (by simpa only [mul_zero, zero_div, ENNReal.ofReal_zero, bot_eq_zero] using this) fun P => ?_
    grw [window_loss_le D p e, ((separate_primes D).smul fun q => (mul_pos p (weight_pos q)).le).sum_loss_le (y σ P) k.1, low, k.2]
    simp [mul_assoc]
  refine tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum s fun σ _ => t σ) fun P =>
    (measure_mono_ae ?_).trans (measure_biUnion_finset_le s _)
  filter_upwards [ae_window D ℓ P] with x ⟨m, _⟩ (l : 5 * ε ≤ _)
  obtain ⟨hs, -, d⟩ := hq ((θ.cls x)⁻¹ * Z.real P) (by simp [θ.pos_cls]; constructor <;> linarith [m.1, m.2])
  generalize q _ = σ at hs d
  have := @hδ (z * (θ.cls x)⁻¹) (z * σ * Z.real (-P)) (by rw [← dist_mul_right _ _ (Z.real P)]; simpa [Z.real_neg, mul_assoc] using d)
  refine Set.mem_biUnion hs (?_ : ε ≤ _)
  linarith [locLoss_le_add x.2 (h * depth D x) (A (z * (θ.cls x)⁻¹)) (Y σ P) K, near σ P,
    dist_triangle_right (Y σ P) (A (z * (θ.cls x)⁻¹)) (A (z * σ * Z.real (-P)))]

end GaussianFoundations.Integers.Symmetry
