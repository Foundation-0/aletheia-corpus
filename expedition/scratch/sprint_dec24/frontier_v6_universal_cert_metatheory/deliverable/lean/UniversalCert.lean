import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter Topology
namespace UniversalCert
theorem corner_lower_bound {m : ℕ} (g : (Fin m → ℝ) → ℝ) (a b c d : Fin m → ℝ)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x) (hd : ∀ j, 0 ≤ d j)
    (hcorner : ∀ j, (c j = a j ∧ ∀ x ∈ Icc a b, -(d j) ≤ fderiv ℝ g x (Pi.single j 1)) ∨
                    (c j = b j ∧ ∀ x ∈ Icc a b, fderiv ℝ g x (Pi.single j 1) ≤ d j)) :
    ∀ x ∈ Icc a b, g c - ∑ j, d j * (b j - a j) ≤ g x := by
  intro x hx
  have hc : c ∈ Icc a b := by
    have h (j) : a j ≤ c j ∧ c j ≤ b j := by
      have hj := (hx.1 j).trans (hx.2 j)
      rcases hcorner j with h|h <;> simp [h.1, hj]
    exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  have cv : Convex ℝ (Icc a b) := convex_Icc a b
  obtain ⟨z, hz, e⟩ := domain_mvt (fun y hy => (hg y hy).hasFDerivAt.hasFDerivWithinAt) cv hc hx
  have hz' := cv.segment_subset hc hx hz
  have expand : x - c = ∑ j, (x j - c j) • (Pi.single j 1 : Fin m → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [expand, map_sum] at e
  have hsum : -(∑ j, d j * (b j - a j)) ≤ g x - g c := by
    rw [e, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [map_smul, smul_eq_mul]
    rcases hcorner j with ⟨h,hl⟩|⟨h,hu⟩
    · rw [h]
      nlinarith [mul_le_mul_of_nonneg_left (hl z hz') (sub_nonneg.mpr (hx.1 j)),
        mul_le_mul_of_nonneg_left (hx.2 j) (hd j)]
    · rw [h]
      nlinarith [mul_le_mul_of_nonneg_left (hu z hz') (sub_nonneg.mpr (hx.2 j)),
        mul_le_mul_of_nonneg_left (hx.1 j) (hd j)]
  linarith

theorem corner_upper_bound {m : ℕ} (g : (Fin m → ℝ) → ℝ) (a b c d : Fin m → ℝ)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x) (hd : ∀ j, 0 ≤ d j)
    (hcorner : ∀ j, (c j = a j ∧ ∀ x ∈ Icc a b, fderiv ℝ g x (Pi.single j 1) ≤ d j) ∨
                    (c j = b j ∧ ∀ x ∈ Icc a b, -(d j) ≤ fderiv ℝ g x (Pi.single j 1))) :
    ∀ x ∈ Icc a b, g x ≤ g c + ∑ j, d j * (b j - a j) := by
  intro x hx
  have h := corner_lower_bound (-g) a b c d (fun y hy => (hg y hy).neg) hd (by
    intro j
    rcases hcorner j with ⟨h,hl⟩|⟨h,hu⟩
    · refine Or.inl ⟨h, fun y hy => ?_⟩
      rw [(hg y hy).hasFDerivAt.neg.fderiv, neg_apply]
      exact neg_le_neg (hl y hy)
    · refine Or.inr ⟨h, fun y hy => ?_⟩
      rw [(hg y hy).hasFDerivAt.neg.fderiv, neg_apply]
      linarith [hu y hy]) x hx
  simp only [Pi.neg_apply] at h
  linarith

theorem cells_cover {k : ℕ} {ι : Type*} [Fintype ι] (a b : Fin k → ℝ) (hab : ∀ j, a j < b j)
    (p q : ι → Fin k → ℝ) (hpq : ∀ i j, p i j < q i j)
    (hsub : ∀ i, Icc (p i) (q i) ⊆ Icc a b)
    (hdis : Pairwise fun i i' => ∃ j, q i j ≤ p i' j ∨ q i' j ≤ p i j)
    (hvol : ∑ i, ∏ j, (q i j - p i j) = ∏ j, (b j - a j)) :
    Icc a b = ⋃ i, Icc (p i) (q i) := by
  let C := ⋃ i, Icc (p i) (q i)
  let O := fun i => univ.pi (fun j => Ioo (p i j) (q i j))
  have cc : IsClosed C := isClosed_iUnion_of_finite fun _ => isClosed_Icc
  have sub : C ⊆ Icc a b := iUnion_subset hsub
  have os (i) : O i ⊆ Icc (p i) (q i) :=
    fun _ h => ⟨fun j => (h j trivial).1.le, fun j => (h j trivial).2.le⟩
  have od : Pairwise (Function.onFun Disjoint O) := by
    intro i l h
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj⟩ := hdis h
    rcases hj with h'|h'
    · exact (not_lt_of_ge h') ((hy j trivial).1.trans (hx j trivial).2)
    · exact (not_lt_of_ge h') ((hx j trivial).1.trans (hy j trivial).2)
  have oo (i) : IsOpen (O i) := isOpen_set_pi (finite_univ) (fun _ _ => isOpen_Ioo)
  have fin : volume C ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sub)
  have eq : volume C = volume (Icc a b) := by
    refine le_antisymm (measure_mono sub) ?_
    apply (ENNReal.toReal_le_toReal measure_Icc_lt_top.ne fin).mp
    change volume.real (Icc a b) ≤ volume.real C
    refine le_trans ?_ (measureReal_mono (iUnion_mono os) fin)
    rw [measureReal_iUnion_fintype od (fun i => (oo i).measurableSet)
      (fun i => ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (os i)))]
    unfold Measure.real O
    rw [Real.volume_Icc_pi_toReal (fun j => (hab j).le), ← hvol]
    exact le_of_eq (Finset.sum_congr rfl fun i _ =>
      (Real.volume_pi_Ioo_toReal (a := p i) (b := q i) (fun j => (hpq i j).le)).symm)
  have null : volume (Icc a b \ C) = 0 := by
    rw [measure_sdiff sub cc.measurableSet.nullMeasurableSet fin, eq, tsub_self]
  let U := univ.pi (fun j => Ioo (a j) (b j))
  have cl : closure U = Icc a b := by
    unfold U
    rw [closure_pi_set, ← pi_univ_Icc]
    exact congrArg (Set.pi univ) (funext fun j => closure_Ioo (hab j).ne)
  have op : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  refine Set.Subset.antisymm ?_ sub
  rw [← cl]
  apply closure_minimal _ cc
  intro x hx
  by_contra hn
  have hpos := (op.sdiff cc).measure_pos volume ⟨x, hx, hn⟩
  have us : U ⊆ Icc a b := cl ▸ subset_closure
  exact hpos.ne' (measure_mono_null (sdiff_subset_sdiff_left us) null)

theorem cells_global {α ι : Type*} {B : Set α} {C : ι → Set α}
    (cover : B = ⋃ i, C i) {P : α → Prop} (cert : ∀ i, ∀ x ∈ C i, P x) :
    ∀ x ∈ B, P x := by
  rw [cover]
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact cert i x hi

theorem threshold_in_bracket {θs θu : ℝ} (safe : ℝ → Prop) (hs : safe θs) (hu : ¬ safe θu) :
    ∃ θ ∈ uIcc θs θu, ∀ ε > 0, (∃ θ₁, |θ₁ - θ| < ε ∧ safe θ₁) ∧ ∃ θ₂, |θ₂ - θ| < ε ∧ ¬ safe θ₂ := by
  let A := {x | safe x}
  have cover : uIcc θs θu ⊆ closure A ∪ closure Aᶜ := by
    intro x _
    by_cases h : x ∈ A
    · exact Or.inl (subset_closure h)
    · exact Or.inr (subset_closure h)
  obtain ⟨t, ht, ha, hb⟩ := isPreconnected_closed_iff.mp isPreconnected_uIcc _ _
    isClosed_closure isClosed_closure cover
    ⟨θs, left_mem_uIcc, subset_closure hs⟩ ⟨θu, right_mem_uIcc, subset_closure hu⟩
  refine ⟨t, ht, fun ε he => ?_⟩
  obtain ⟨a, h, h'⟩ := Metric.mem_closure_iff.mp ha ε he
  obtain ⟨b, k, k'⟩ := Metric.mem_closure_iff.mp hb ε he
  rw [dist_comm, Real.dist_eq] at h' k'
  exact ⟨⟨a,h',h⟩, b,k',k⟩

theorem dual_ceiling {n m : ℕ} {T : ℝ} (hT : 0 ≤ T) (X : Set (Fin n → ℝ)) (U : Set (Fin m → ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ) (r : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (V : ℝ → (Fin n → ℝ) → ℝ) (Vt : ℝ → (Fin n → ℝ) → ℝ)
    (Vx : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hAC : ∀ t ∈ Icc 0 T, V t (x t) = V 0 (x 0) +
      ∫ s in (0 : ℝ)..t, (Vt s (x s) + Vx s (x s) (F (x s) (u s))))
    (hVint : IntervalIntegrable (fun s => Vt s (x s) + Vx s (x s) (F (x s) (u s))) volume 0 T)
    (hrint : IntervalIntegrable (fun s => r (x s) (u s)) volume 0 T)
    (hxX : ∀ t ∈ Icc 0 T, x t ∈ X) (huU : ∀ t ∈ Icc 0 T, u t ∈ U)
    (hHJ : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ∀ z ∈ X, ∀ w ∈ U,
      r z w + Vt s z + Vx s z (F z w) ≤ 0)
    (hend : ∀ z ∈ X, φ z ≤ V T z) :
    (∫ s in (0 : ℝ)..T, r (x s) (u s)) + φ (x T) ≤ V 0 (x 0) := by
  have h := intervalIntegral.integral_mono_ae_restrict hT hrint hVint.neg (by
    filter_upwards [hHJ, ae_restrict_mem measurableSet_Icc] with s h hs
    change r (x s) (u s) ≤ -(Vt s (x s) + Vx s (x s) (F (x s) (u s)))
    linarith [h _ (hxX s hs) _ (huU s hs)])
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h
  linarith [hend _ (hxX T (right_mem_Icc.mpr hT)), hAC T (right_mem_Icc.mpr hT)]

theorem affine_residual {t a b r p : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a ≤ 0) (hb : b ≤ 0) (hp : 0 ≤ p)
    (he : r + p = (1-t) * a + t * b) : r ≤ 0 := by
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) ha,
    mul_nonpos_of_nonneg_of_nonpos ht.1 hb]

theorem rotation_width {T : ℝ} (lx hx ly hy lx' hx' ly' hy' : ℝ → ℝ)
    (dlx : ∀ t ∈ Icc 0 T, HasDerivAt lx (lx' t) t) (dhx : ∀ t ∈ Icc 0 T, HasDerivAt hx (hx' t) t)
    (dly : ∀ t ∈ Icc 0 T, HasDerivAt ly (ly' t) t) (dhy : ∀ t ∈ Icc 0 T, HasDerivAt hy (hy' t) t)
    (f1 : ∀ t ∈ Icc 0 T, lx' t ≤ ly t) (f2 : ∀ t ∈ Icc 0 T, hy t ≤ hx' t)
    (f3 : ∀ t ∈ Icc 0 T, ly' t ≤ -hx t) (f4 : ∀ t ∈ Icc 0 T, -lx t ≤ hy' t) :
    ∀ t ∈ Icc 0 T, ((hx 0 - lx 0) + (hy 0 - ly 0)) * Real.exp t ≤ (hx t - lx t) + (hy t - ly t) := by
  let w := fun t => (hx t - lx t) + (hy t - ly t)
  let d := fun t => (hx' t - lx' t) + (hy' t - ly' t)
  have hd (t) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => w s * Real.exp (-s)) ((d t - w t) * Real.exp (-t)) t := by
    have h : HasDerivAt w (d t) t :=
      ((dhx t ht).sub (dlx t ht)).add ((dhy t ht).sub (dly t ht))
    convert h.mul (hasDerivAt_id' t).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have hm : MonotoneOn (fun s => w s * Real.exp (-s)) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have h := interior_subset ht
    apply mul_nonneg _ (Real.exp_pos _).le
    unfold d w
    linarith [f1 t h, f2 t h, f3 t h, f4 t h]
  intro t ht
  have h := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp only at h
  rw [neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv] at h
  exact (le_div_iff₀ (Real.exp_pos t)).mp h

theorem rotation_step {w v h : ℝ} (hw : 0 ≤ w) (growth : w * Real.exp h ≤ v) :
    w * (1 + h) ≤ v := by
  rw [add_comm]
  exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) hw).trans growth

theorem rotation_impossible {w v : ℝ} (hw : 1/4 ≤ w) (growth : w * Real.exp 4 ≤ v)
    (cap : v ≤ 4) : False := by
  have h : (16 : ℝ) < Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_eq_of_lt (by norm_num : (16 : ℝ) = 2 ^ 4)
      (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide))
  nlinarith

inductive Status where
  | off | on | unknown

def Tripped (g : ℝ → ℝ) (d t : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ s + d ≤ t ∧ 0 ≤ g s

def Consistent (s : Status) (p : Prop) : Prop :=
  match s with
  | .off => ¬ p
  | .on => p
  | .unknown => True

/-- Off uses a strict time cut, on includes equality. -/
def GuardProof (s : Status) (L H : ℝ → ℝ) (d a b : ℝ) : Prop :=
  match s with
  | .off => ∀ u, 0 ≤ u → u + d < b → H u < 0
  | .on => ∃ u, 0 ≤ u ∧ u + d ≤ a ∧ 0 ≤ L u
  | .unknown => True

theorem latch_sound {s : Status} {g L H : ℝ → ℝ} {a b d t : ℝ} (hd : 0 ≤ d)
    (ht : t ∈ Ico a b) (bound : ∀ u ∈ Icc 0 t, g u ∈ Icc (L u) (H u))
    (cert : GuardProof s L H d a b) : Consistent s (Tripped g d t) := by
  cases s with
  | unknown => trivial
  | off =>
    rintro ⟨u, hu, hud, hg⟩
    exact (cert u hu (hud.trans_lt ht.2)).not_ge
      (hg.trans (bound u ⟨hu, by linarith⟩).2)
  | on =>
    obtain ⟨u, hu, hud, hl⟩ := cert
    exact ⟨u, hu, hud.trans ht.1, hl.trans (bound u ⟨hu, by linarith [ht.1]⟩).1⟩

theorem latch_timing {g : ℝ → ℝ} {s d : ℝ} (hs : 0 ≤ s) (hit : 0 ≤ g s)
    (first : ∀ u, 0 ≤ u → 0 ≤ g u → s ≤ u) (t : ℝ) :
    Tripped g d t ↔ s + d ≤ t := by
  constructor
  · rintro ⟨u, hu, hud, hg⟩
    exact (add_le_add_left (first u hu hg) d).trans hud
  · exact fun h => ⟨s, hs, h, hit⟩

/-- Right persistence only needs guard data through t, even for a zero delay. -/
theorem latch_right {g : ℝ → ℝ} {t d : ℝ} (hd : 0 ≤ d)
    (hc : ∀ u ∈ Icc 0 t, ContinuousWithinAt g (Ici u) u) :
    ∀ᶠ v in 𝓝[>] t, Tripped g d v ↔ Tripped g d t := by
  have up : ∀ v > t, Tripped g d t → Tripped g d v := by
    rintro v hv ⟨s, hs, h, hg⟩
    exact ⟨s, hs, h.trans hv.le, hg⟩
  by_cases h : Tripped g d t
  · filter_upwards [self_mem_nhdsWithin] with v hv using ⟨fun _ => h, up v hv⟩
  have gap : ∃ r > t, ∀ v ∈ Ioo t r, ¬ Tripped g d v := by
    by_cases htd : t < d
    · refine ⟨d, htd, ?_⟩
      rintro v hv ⟨s, hs, hsd, _⟩
      linarith [hv.2]
    have ht' : 0 ≤ t-d := by linarith
    have hneg : g (t-d) < 0 := lt_of_not_ge fun hn => h ⟨t-d, ht', by linarith, hn⟩
    obtain ⟨r, hr, hgr⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      ((hc (t-d) ⟨ht', by linarith⟩).preimage_mem_nhdsWithin (Iio_mem_nhds hneg))
    change t-d < r at hr
    refine ⟨r+d, by linarith, ?_⟩
    rintro v hv ⟨s, hs, hsd, hg⟩
    by_cases hst : s+d ≤ t
    · exact h ⟨s, hs, hst, hg⟩
    · exact (show g s < 0 from hgr ⟨by linarith, by linarith [hv.2]⟩).not_ge hg
  obtain ⟨r, hr, hg⟩ := gap
  filter_upwards [Ioo_mem_nhdsGT hr] with v hv using iff_of_false (hg v hv) h

/-- Chain local closed intervals, including knots where the derivative can jump. -/
theorem tube_steps {P : ℝ → Prop} {t : ℕ → ℝ} (N : ℕ)
    (start : P (t 0))
    (step : ∀ k < N, (∀ v ∈ Icc (t 0) (t k), P v) → ∀ v ∈ Icc (t k) (t (k+1)), P v) :
    ∀ v ∈ Icc (t 0) (t N), P v := by
  induction N with
  | zero => simpa using start
  | succ n ih =>
    have past := ih fun k hk => step k (Nat.lt_succ_of_lt hk)
    intro v hv
    rcases le_total v (t n) with h|h
    · exact past v ⟨hv.1, h⟩
    · exact step n (Nat.lt_succ_self n) past v ⟨h,hv.2⟩

structure StrictTube {n : ℕ} (T : ℝ) (F : ℝ → (Fin n → ℝ) → Set (Fin n → ℝ))
    (lo hi lo' hi' : ℝ → Fin n → ℝ) (μ : ℝ) : Prop where
  margin_pos : 0 < μ
  lo_deriv : ∀ t ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => lo s i) (lo' t i) (Ici t) t
  hi_deriv : ∀ t ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => hi s i) (hi' t i) (Ici t) t
  lower_face : ∀ t ∈ Ico 0 T, ∀ i, ∀ x ∈ Icc (lo t) (hi t), x i = lo t i →
    ∀ v ∈ F t x, lo' t i + μ ≤ v i
  upper_face : ∀ t ∈ Ico 0 T, ∀ i, ∀ x ∈ Icc (lo t) (hi t), x i = hi t i →
    ∀ v ∈ F t x, v i + μ ≤ hi' t i


/-- Strict inequalities persist along a continuous state uniformly in the mode.
The actual mode may be discontinuous. -/
theorem uniform_face {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M]
    {x : ℝ → X} {b : ℝ → ℝ} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hx : ContinuousOn x (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    {f : X → M → ℝ} (hf : Continuous fun z : X × M => f z.1 z.2)
    (strict : ∀ m, b t < f (x t) m) :
    ∀ᶠ s in 𝓝[>] t, ∀ m, b s < f (x s) m := by
  let A := {z : (X × ℝ) × M | z.1.2 < f z.1.1 z.2}
  have ho : IsOpen A := isOpen_lt (continuous_snd.comp continuous_fst)
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have sub : {(x t, b t)} ×ˢ (univ : Set M) ⊆ A := by
    rintro ⟨z, m⟩ ⟨hz, _⟩
    change z = (x t, b t) at hz
    subst z
    exact strict m
  obtain ⟨U,V,hU,_,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho sub
  have hm : Icc 0 T ∈ 𝓝[>] t := mem_of_superset (Ioo_mem_nhdsGT ht.2)
    fun _ h => ⟨ht.1.trans h.1.le,h.2.le⟩
  have tc := Ico_subset_Icc_self ht
  have he := ((hx t tc).prodMk (hb t tc)).preimage_mem_nhdsWithin
    (hU.mem_nhds (h₁ (mem_singleton _)))
  filter_upwards [nhdsWithin_le_of_mem hm he] with s hs
  exact fun m => h₃ (show ((x s,b s),m) ∈ U ×ˢ V from ⟨hs,h₂ trivial⟩)

/-- Continuous induction. The local velocity test may use the entire *past*
enclosure, which is needed for delayed switches. -/
theorem no_exit {n : ℕ} {T : ℝ} {x lo hi lo' hi' v : ℝ → Fin n → ℝ}
    (hlo : ContinuousOn lo (Icc 0 T)) (hhi : ContinuousOn hi (Icc 0 T))
    (dl : ∀ t ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => lo s i) (lo' t i) (Ici t) t)
    (du : ∀ t ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => hi s i) (hi' t i) (Ici t) t)
    (hint : ∀ i, IntervalIntegrable (fun s => v s i) volume 0 T)
    (hx : ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + ∫ s in (0 : ℝ)..t, v s i)
    (h0 : x 0 ∈ Icc (lo 0) (hi 0))
    (localTest : ContinuousOn x (Icc 0 T) → ∀ t ∈ Ico 0 T,
      (∀ r ∈ Icc 0 t, x r ∈ Icc (lo r) (hi r)) → ∀ i,
      (x t i = lo t i → ∀ᶠ s in 𝓝[>] t, lo' s i ≤ v s i) ∧
      (x t i = hi t i → ∀ᶠ s in 𝓝[>] t, v s i ≤ hi' s i)) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc (lo t) (hi t) := by
  by_cases hT : 0 ≤ T
  case neg => exact fun t ht => (hT (ht.1.trans ht.2)).elim
  have cx : ContinuousOn x (Icc 0 T) := by
    apply continuousOn_pi.mpr
    intro i
    have h := intervalIntegral.continuousOn_primitive_interval' (hint i) left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact (continuousOn_const.add h).congr (fun t ht => hx t ht i)
  let S := {t | x t ∈ Icc (lo t) (hi t)}
  have hs : IsClosed (S ∩ Icc 0 T) := by
    have h := (isClosed_Icc.isClosed_le hlo cx).inter (isClosed_Icc.isClosed_le cx hhi)
    convert h using 1
    ext
    simp only [S, mem_inter_iff, mem_ofPred, mem_Icc]
    tauto
  apply hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0
  intro t ht past
  have htc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have hnear : Icc 0 T ∈ 𝓝[>] t := mem_of_superset (Ioo_mem_nhdsGT ht.2)
    fun _ h => ⟨ht.1.trans h.1.le,h.2.le⟩
  have atT : x t ∈ Icc (lo t) (hi t) := past (right_mem_Icc.mpr ht.1)
  have each (i) : ∀ᶠ s in 𝓝[>] t, lo s i ≤ x s i ∧ x s i ≤ hi s i := by
    have hc := continuousOn_pi.mp cx i
    have hl := continuousOn_pi.mp hlo i
    have hu := continuousOn_pi.mp hhi i
    have aux (s) (hst : t < s) (hsT : s ≤ T) :
        IntegrableOn (fun r => v r i) (Icc t s) volume ∧
        x s i = x t i + ∫ r in t..s, v r i := by
      have integr := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hint i)
      have small := integr.mono_set (Icc_subset_Icc ht.1 hsT)
      refine ⟨small, ?_⟩
      rw [hx s ⟨ht.1.trans hst.le, hsT⟩ i, hx t htc i, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (integr.mono_set (Icc_subset_Icc le_rfl ht.2.le)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hst.le).mpr small)]
    obtain ⟨testL,testU⟩ := localTest cx t ht (fun _ hr => past hr) i
    apply Filter.Eventually.and
    · rcases (atT.1 i).eq_or_lt with eq|lt
      · obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (testL eq.symm)
        filter_upwards [Ioo_mem_nhdsGT hb, hnear] with s hs' hst
        obtain ⟨integr,e⟩ := aux s hs'.1 hst.2
        have comp := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs'.1.le
          (hl.mono (Icc_subset_Icc ht.1 hst.2))
          (fun r hr => (dl r ⟨ht.1.trans hr.1.le,hr.2.trans_le hst.2⟩ i).mono Ioi_subset_Ici_self)
          integr (fun r hr => h ⟨hr.1, hr.2.trans hs'.2⟩)
        linarith
      · exact ((hl t htc).eventually_lt (hc t htc) lt).filter_mono
          (nhdsWithin_le_of_mem hnear) |>.mono fun _ h => h.le
    · rcases (atT.2 i).eq_or_lt with eq|lt
      · obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (testU eq)
        filter_upwards [Ioo_mem_nhdsGT hb, hnear] with s hs' hst
        obtain ⟨integr,e⟩ := aux s hs'.1 hst.2
        have comp := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hs'.1.le
          (hu.mono (Icc_subset_Icc ht.1 hst.2))
          (fun r hr => (du r ⟨ht.1.trans hr.1.le,hr.2.trans_le hst.2⟩ i).mono Ioi_subset_Ici_self)
          integr (fun r hr => h ⟨hr.1, hr.2.trans hs'.2⟩)
        linarith
      · exact ((hc t htc).eventually_lt (hu t htc) lt).filter_mono
          (nhdsWithin_le_of_mem hnear) |>.mono fun _ h => h.le
  filter_upwards [eventually_all.mpr each] with s h
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem tube_encloses {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] {T μ : ℝ}
    (f : (Fin n → ℝ) → M → Fin n → ℝ) (hf : Continuous fun p : (Fin n → ℝ) × M => f p.1 p.2)
    (lo hi lo' hi' : ℝ → Fin n → ℝ)
    (hlo : ContinuousOn lo (Icc 0 T)) (hhi : ContinuousOn hi (Icc 0 T))
    (tube : StrictTube T (fun _ x => range (f x)) lo hi lo' hi' μ)
    (hlo' : ContinuousOn lo' (Icc 0 T)) (hhi' : ContinuousOn hi' (Icc 0 T))
    (x : ℝ → Fin n → ℝ) (mode : ℝ → M)
    (hint : ∀ i, IntervalIntegrable (fun s => f (x s) (mode s) i) volume 0 T)
    (hx : ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + ∫ s in (0 : ℝ)..t, f (x s) (mode s) i)
    (h0 : x 0 ∈ Icc (lo 0) (hi 0)) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc (lo t) (hi t) := by
  apply no_exit (v := fun s => f (x s) (mode s)) hlo hhi tube.lo_deriv tube.hi_deriv hint hx h0
  intro cx t ht past i
  have hm := past t (right_mem_Icc.mpr ht.1)
  have hfi := (continuous_apply i).comp hf
  constructor
  · intro he
    have h := uniform_face (f := fun z m => f z m i) ht cx (continuousOn_pi.mp hlo' i) hfi
      (fun m => lt_of_lt_of_le (lt_add_of_pos_right _ tube.margin_pos)
        (tube.lower_face t ht i _ hm he _ ⟨m,rfl⟩))
    exact h.mono fun s hs => (hs (mode s)).le
  · intro he
    have h := uniform_face (f := fun z m => -f z m i) ht cx
      (continuousOn_pi.mp hhi' i).fun_neg hfi.neg (fun m => neg_lt_neg
        (lt_of_lt_of_le (lt_add_of_pos_right _ tube.margin_pos)
          (tube.upper_face t ht i _ hm he _ ⟨m,rfl⟩)))
    exact h.mono fun s hs => (neg_lt_neg_iff.mp (hs (mode s))).le

/-- Carry local tests through the delay without assuming future enclosure. -/
theorem latch_applicable {s : Status} {g L H : ℝ → ℝ} {a b d t : ℝ} (hd : 0 ≤ d)
    (ht : t ∈ Ico a b) (bound : ∀ u ∈ Icc 0 t, g u ∈ Icc (L u) (H u))
    (cert : GuardProof s L H d a b)
    (hc : ∀ u ∈ Icc 0 t, ContinuousWithinAt g (Ici u) u) :
    ∀ᶠ v in 𝓝[>] t, Consistent s (Tripped g d v) := by
  filter_upwards [latch_right hd hc] with v h
  rw [propext h]
  exact latch_sound hd ht bound cert

theorem cell_gain {a A b B g : ℝ} (lo : a ≤ A) (hi : B ≤ b) (hb : 0 < B)
    (hg : 0 ≤ g) (cert : (1 + g) * b ≤ a) : 1 + g ≤ A / B :=
  (le_div_iff₀ hb).mpr ((mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ 1 + g)).trans
    (cert.trans lo))

theorem rotation_chain {t w : ℕ → ℝ} (N : ℕ)
    (steps : ∀ k < N, w k * Real.exp (t (k+1) - t k) ≤ w (k+1)) :
    w 0 * Real.exp (t N - t 0) ≤ w N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show t (n+1) - t 0 = t n - t 0 + (t (n+1) - t n) by ring, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih fun k hk => steps k (Nat.lt_succ_of_lt hk))
      (Real.exp_pos _).le).trans (steps n (Nat.lt_succ_self n))

theorem rotation_no_partition {t w : ℕ → ℝ} (N : ℕ) (horizon : t N - t 0 = 4)
    (steps : ∀ k < N, w k * Real.exp (t (k+1) - t k) ≤ w (k+1))
    (hw : 1/4 ≤ w 0) (cap : w N ≤ 4) : False := by
  have h := rotation_chain N steps
  rw [horizon] at h
  exact rotation_impossible hw h cap

/-- A step starting at physical time a. Local trajectory time runs from 0 to T.
Guard data through the current instant may use the enclosure proved so far,
including history supplied by previous steps. No future slice is assumed. -/
theorem hybrid_encloses {n k : ℕ} {T μ a : ℝ}
    (g L H : Fin k → ℝ → ℝ) (d : Fin k → ℝ) (status : Fin k → Status)
    (delay : ∀ j, 0 ≤ d j)
    (cert : ∀ j, GuardProof (status j) (L j) (H j) (d j) a (a + T))
    (gc : ∀ j, ∀ r ∈ Ico 0 (a + T), ContinuousWithinAt (g j) (Ici r) r)
    (f : (Fin n → ℝ) → (Fin k → Prop) → Fin n → ℝ)
    (hf : ∀ m, Continuous fun z => f z m)
    (lo hi lo' hi' : ℝ → Fin n → ℝ)
    (hlo : ContinuousOn lo (Icc 0 T)) (hhi : ContinuousOn hi (Icc 0 T))
    (tube : StrictTube T (fun _ z => {v | ∃ m, (∀ j, Consistent (status j) (m j)) ∧ f z m = v})
      lo hi lo' hi' μ)
    (hlo' : ContinuousOn lo' (Icc 0 T)) (hhi' : ContinuousOn hi' (Icc 0 T))
    (x : ℝ → Fin n → ℝ) (mode : ℝ → Fin k → Prop)
    (actual : ∀ t j, mode t j ↔ Tripped (g j) (d j) (a + t))
    (bound : ∀ t ∈ Ico 0 T, (∀ r ∈ Icc 0 t, x r ∈ Icc (lo r) (hi r)) →
      ∀ j, ∀ u ∈ Icc 0 (a + t), g j u ∈ Icc (L j u) (H j u))
    (hint : ∀ i, IntervalIntegrable (fun s => f (x s) (mode s) i) volume 0 T)
    (hx : ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + ∫ s in (0 : ℝ)..t, f (x s) (mode s) i)
    (h0 : x 0 ∈ Icc (lo 0) (hi 0)) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc (lo t) (hi t) := by
  apply no_exit (v := fun s => f (x s) (mode s)) hlo hhi tube.lo_deriv tube.hi_deriv hint hx h0
  intro cx t ht past i
  have ht' : a + t ∈ Ico a (a+T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have valid : ∀ j, Consistent (status j) (mode t j) := by
    intro j
    rw [propext (actual t j)]
    exact latch_sound (delay j) ht' (bound t ht past j) (cert j)
  have constant : ∀ᶠ s in 𝓝[>] t, mode s = mode t := by
    have each (j) : ∀ᶠ s in 𝓝[>] t, mode s j = mode t j := by
      obtain ⟨r, hr, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (latch_right (t := a+t) (g := g j) (delay j)
          (fun u hu => gc j u ⟨hu.1, hu.2.trans_lt ht'.2⟩))
      change a+t < r at hr
      filter_upwards [Ioo_mem_nhdsGT (show t < r-a by linarith)] with s hs
      apply propext
      rw [actual s j, actual t j]
      exact sub (show a+s ∈ Ioo (a+t) r from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    filter_upwards [eventually_all.mpr each] with s hs using funext hs
  have hnear : Icc 0 T ∈ 𝓝[>] t := mem_of_superset (Ioo_mem_nhdsGT ht.2)
    fun _ h => ⟨ht.1.trans h.1.le,h.2.le⟩
  have hm := past t (right_mem_Icc.mpr ht.1)
  have tc := Ico_subset_Icc_self ht
  have cv : ContinuousWithinAt (fun s => f (x s) (mode t) i) (Icc 0 T) t :=
    ((continuous_apply i).comp (hf (mode t))).continuousAt.comp_continuousWithinAt (cx t tc)
  constructor
  · intro he
    have strict := lt_of_lt_of_le (lt_add_of_pos_right _ tube.margin_pos)
      (tube.lower_face t ht i _ hm he _ ⟨mode t, valid, rfl⟩)
    have near := ((continuousOn_pi.mp hlo' i t tc).eventually_lt cv strict).filter_mono
      (nhdsWithin_le_of_mem hnear)
    filter_upwards [near, constant] with s hs eq
    rw [eq]
    exact hs.le
  · intro he
    have strict := lt_of_lt_of_le (lt_add_of_pos_right _ tube.margin_pos)
      (tube.upper_face t ht i _ hm he _ ⟨mode t, valid, rfl⟩)
    have near := (cv.eventually_lt (continuousOn_pi.mp hhi' i t tc) strict).filter_mono
      (nhdsWithin_le_of_mem hnear)
    filter_upwards [near, constant] with s hs eq
    rw [eq]
    exact hs.le

theorem guard_multiplier (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (m : ℝ)
    (active : Tripped g 0 t → m = 1) (inactive : ¬ Tripped g 0 t → m = 0) :
    0 ≤ (m-1) * g t := by
  by_cases h : Tripped g 0 t
  · simp [active h]
  · have hn : g t < 0 := lt_of_not_ge fun hgt => h ⟨t, ht, by simp, hgt⟩
    rw [inactive h]
    linarith

theorem price_sum {n : ℕ} (p l : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (hl : ∀ j, 0 ≤ l j) :
    0 ≤ ∑ j, p j * l j :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (hl j)

theorem rotation_energy {x y : ℝ → ℝ} {T : ℝ}
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (y t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (-x t) t) :
    ∀ t ∈ Icc 0 T, x t ^ 2 + y t ^ 2 = x 0 ^ 2 + y 0 ^ 2 := by
  intro t ht
  let e := fun s => x s ^ 2 + y s ^ 2
  have zero (s) (hs : s ∈ Icc 0 t) : HasDerivAt e 0 s := by
    have h := Icc_subset_Icc le_rfl ht.2 hs
    convert ((dx s h).pow 2).add ((dy s h).pow 2) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun s hs => (zero s hs).continuousAt.continuousWithinAt)
    (fun s hs => (zero s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    (intervalIntegrable_const (c := (0 : ℝ)))
  simpa [sub_eq_zero] using h.symm

end UniversalCert
#print axioms UniversalCert.corner_lower_bound
#print axioms UniversalCert.corner_upper_bound
#print axioms UniversalCert.cells_cover
#print axioms UniversalCert.cells_global
#print axioms UniversalCert.threshold_in_bracket
#print axioms UniversalCert.dual_ceiling
#print axioms UniversalCert.affine_residual
#print axioms UniversalCert.rotation_width
#print axioms UniversalCert.rotation_step
#print axioms UniversalCert.rotation_impossible
#print axioms UniversalCert.latch_sound
#print axioms UniversalCert.latch_timing
#print axioms UniversalCert.latch_right
#print axioms UniversalCert.tube_steps
#print axioms UniversalCert.uniform_face
#print axioms UniversalCert.no_exit
#print axioms UniversalCert.tube_encloses
#print axioms UniversalCert.latch_applicable
#print axioms UniversalCert.cell_gain
#print axioms UniversalCert.rotation_chain
#print axioms UniversalCert.rotation_no_partition
#print axioms UniversalCert.hybrid_encloses
#print axioms UniversalCert.guard_multiplier
#print axioms UniversalCert.price_sum
#print axioms UniversalCert.rotation_energy
