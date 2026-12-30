import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Curved
open MeasureTheory Set Filter Topology ENNReal

class Nonpos (X : Type*) [PseudoMetricSpace X] where
  mid : X → X → X
  dist_mid (x y z : X) : dist x (mid y z) ^ 2 ≤ dist x y ^ 2 / 2 + dist x z ^ 2 / 2 - dist y z ^ 2 / 4

open Nonpos
variable {X Y Ω : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ω] {μ : Measure Ω}

theorem dist_prod_sq (p q : WithLp 2 (X × Y)) : dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp only [toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

structure IsBary (μ : Measure Ω) (y : Ω → X) (b : X) : Prop where
  integrable (z) : Integrable (fun ω => dist (y ω) z ^ 2) μ
  le (z) : ∫ ω, dist (y ω) b ^ 2 ∂μ + dist b z ^ 2 ≤ ∫ ω, dist (y ω) z ^ 2 ∂μ

theorem IsBary.prod {y : Ω → X} {z : Ω → Y} {a b} (h : IsBary μ y a) (k : IsBary μ z b) :
    IsBary μ (fun ω => WithLp.toLp 2 (y ω, z ω)) (.toLp 2 (a, b)) := by
  constructor <;> intro p <;> simp only [dist_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd]
  · exact (h.1 _).add (k.1 _)
  · rw [integral_add (h.1 _) (k.1 _), integral_add (h.1 _) (k.1 _)]; linarith [h.le p.fst, k.le p.snd]

variable [Nonpos X] [Nonpos Y]

instance : Nonpos ℝ := ⟨fun y z => (y + z) / 2, fun x y z => by simp only [Real.dist_eq, sq_abs]; linarith⟩

instance : Nonpos (WithLp 2 (X × Y)) := ⟨fun y z => .toLp 2 (mid y.fst z.fst, mid y.snd z.snd), fun x y z => by
  simp only [dist_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd]; linarith [dist_mid x.fst y.fst z.fst, dist_mid x.snd y.snd z.snd]⟩

def IsConvex (C : Set X) : Prop := ∀ x ∈ C, ∀ y ∈ C, mid x y ∈ C

def Strong (F : X → ℝ) : Prop := ∀ x y, F (mid x y) ≤ F x / 2 + F y / 2 - dist x y ^ 2 / 4

theorem dist_mid_left (x y : X) : dist x (mid x y) = dist x y / 2 := by
  have a : dist x (mid x y) ≤ dist x y / 2 := le_of_sq_le_sq (by have := dist_mid x x y; rw [dist_self] at this; linarith) (by positivity)
  have b : dist y (mid x y) ≤ dist x y / 2 :=
    le_of_sq_le_sq (by have := dist_mid y x y; rw [dist_self, dist_comm y x] at this; linarith) (by positivity)
  linarith [dist_triangle_right x y (mid x y)]

variable {F : X → ℝ} {C : Set X} {b z : X}

theorem Strong.growth (h : Strong F) (c : IsConvex C) (m : b ∈ C) (min : ∀ z ∈ C, F b ≤ F z) (hz : z ∈ C) : F b + dist b z ^ 2 ≤ F z := by
  have k (n : ℕ) : F b + (1 - 2⁻¹ ^ n) * dist b z ^ 2 ≤ F z := by
    induction n generalizing z with
    | zero => simpa using min z hz
    | succ n ih => have := ih (c b m z hz); rw [dist_mid_left] at this; rw [pow_succ _ n]; linarith [h b z]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)
  simpa using le_of_tendsto' (((t.const_sub 1).mul_const _).const_add _) k

variable [CompleteSpace X] [CompleteSpace Y]

theorem Strong.exists_min (h : Strong F) (cont : Continuous F) (pos : ∀ x, 0 ≤ F x) (c : IsConvex C) (cl : IsClosed C) (ne : C.Nonempty) :
    ∃ b ∈ C, ∀ z ∈ C, F b + dist b z ^ 2 ≤ F z := by
  have bdd : BddBelow (F '' C) := ⟨0, forall_mem_image.2 fun x _ => pos x⟩
  obtain ⟨u, anti, t, m⟩ := exists_seq_tendsto_sInf (ne.image F) bdd
  choose x m e using m
  have low z (m : z ∈ C) : sInf (F '' C) ≤ F z := csInf_le bdd ⟨z, m, rfl⟩
  obtain ⟨b, l⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := x) (fun n => √(4 * (u n - sInf (F '' C))))
    (fun n k l => Real.le_sqrt_of_sq_le (by linarith [h (x n) (x k), low _ (c _ (m n) _ (m k)), e n, e k, anti l]))
    (by simpa using ((t.sub_const (sInf (F '' C))).const_mul 4).sqrt)
  have hb := cl.mem_of_tendsto l (.of_forall m)
  exact ⟨b, hb, fun z => h.growth c hb (tendsto_nhds_unique (((cont.tendsto b).comp l).congr e) t ▸ low)⟩

variable [IsProbabilityMeasure μ] {y : Ω → X}

omit [CompleteSpace X] in
theorem strong_integral (i : ∀ z, Integrable (fun ω => dist (y ω) z ^ 2) μ) : Strong fun z => ∫ ω, dist (y ω) z ^ 2 ∂μ := fun a b => by
  have j := ((i a).div_const 2).fun_add ((i b).div_const 2)
  refine (integral_mono (i _) (j.sub' (integrable_const _)) fun ω => dist_mid (y ω) a b).trans ?_
  rw [integral_sub j (integrable_const _), integral_add ((i a).div_const 2) ((i b).div_const 2)]; simp [integral_div]

theorem exists_isBary (h : ∀ z, MemLp (fun ω => dist (y ω) z) 2 μ) : ∃ b, IsBary μ y b := by
  have i z := (h z).integrable_sq
  have c : Continuous fun z => ∫ ω, dist (y ω) z ^ 2 ∂μ := continuous_iff_continuousAt.2 fun a => by
    refine continuousAt_of_dominated (.of_forall fun z => (i z).1) ?_ ((h a).add (memLp_const 1)).integrable_sq (.of_forall fun ω => by fun_prop)
    filter_upwards [Metric.ball_mem_nhds a one_pos] with z (m : dist z a < 1); filter_upwards with ω
    rw [norm_pow, Real.norm_of_nonneg dist_nonneg, Pi.add_apply]; gcongr; linarith [dist_triangle_right (y ω) z a]
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨b, -, k⟩ := (strong_integral i).exists_min (C := univ) c (fun _ => by positivity) (fun _ _ _ h => h) isClosed_univ ⟨y ω, trivial⟩
  exact ⟨b, i, fun z => k z trivial⟩

theorem IsBary.mem_integral (h : IsBary μ y b) {C : Set (X × ℝ)} (c : ∀ p ∈ C, ∀ q ∈ C, (mid p.1 q.1, (p.2 + q.2) / 2) ∈ C) (cl : IsClosed C)
    {f : Ω → ℝ} (i : Integrable f μ) (m : ∀ᵐ ω ∂μ, (y ω, f ω) ∈ C) : (b, ∫ ω, f ω ∂μ) ∈ C := by
  generalize e : ∫ ω, f ω ∂μ = I
  obtain ⟨⟨p, r⟩, hp, k⟩ := Strong.exists_min (F := (dist (WithLp.toLp 2 (b, I)) · ^ 2)) (C := WithLp.ofLp ⁻¹' C) (dist_mid _) (by fun_prop)
    (fun _ => by positivity) (fun _ p _ q => c _ p _ q) (cl.preimage (WithLp.prod_continuous_ofLp ..)) ⟨.toLp 2 _, m.exists.choose_spec⟩
  have := integral_mono_ae ((h.1 p).fun_add (integrable_const (dist b p ^ 2 + 2 * r * (r - I)))) ((h.1 b).fun_add (i.const_mul (2 * (r - I)))) <|
    m.mono fun ω m => by
      have := k (.toLp 2 _) m; simp only [dist_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sq_abs, dist_comm (y ω)] at this ⊢; linarith
  rw [integral_add (h.1 p) (integrable_const _), integral_add (h.1 b) (i.const_mul _), integral_const_mul, e, integral_const, probReal_univ, one_smul] at this
  have d : dist b p = 0 := by nlinarith [h.le p, sq_nonneg (r - I)]
  obtain rfl : r = I := by nlinarith [h.le p]
  exact (((Metric.inseparable_iff.2 d).prod .rfl).mem_closed_iff cl).2 hp

theorem IsBary.mem (h : IsBary μ y b) (c : IsConvex C) (cl : IsClosed C) (m : ∀ᵐ ω ∂μ, y ω ∈ C) : b ∈ C :=
  h.mem_integral (C := Prod.fst ⁻¹' C) (fun _ p _ q => c _ p _ q) (cl.preimage continuous_fst) (integrable_const 0) m

theorem IsBary.jensen (h : IsBary μ y b) (m : AEStronglyMeasurable y μ) {φ : X → ℝ≥0∞} (lsc : LowerSemicontinuous φ)
    (c : ∀ x z, 2 * φ (mid x z) ≤ φ x + φ z) : φ b ≤ ∫⁻ ω, φ (y ω) ∂μ := by
  obtain e | fin := eq_or_ne (∫⁻ ω, φ (y ω) ∂μ) ∞
  · simp [e]
  borelize X
  have m : AEMeasurable (fun ω => φ (y ω)) μ := lsc.measurable.comp_aemeasurable m.aemeasurable
  rw [← ofReal_toReal fin, ← integral_toReal m (ae_lt_top' m fin)]
  refine (h.mem_integral (C := {p | 0 ≤ p.2 ∧ φ p.1 ≤ .ofReal p.2}) (fun p ⟨a, l⟩ q ⟨b, k⟩ => ⟨by positivity, ?_⟩)
    ((isClosed_le continuous_const continuous_snd).inter (lsc.isClosed_epigraph.preimage (continuous_id.prodMap continuous_ofReal)))
    (integrable_toReal_of_lintegral_ne_top m fin) ((ae_lt_top' m fin).mono fun _ l => by simp [l.ne])).2
  rw [ofReal_div_of_pos two_pos, ofReal_ofNat, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, ofReal_add a b]
  exact (c ..).trans (add_le_add l k)

end GaussianFoundations.Motives.Curved
