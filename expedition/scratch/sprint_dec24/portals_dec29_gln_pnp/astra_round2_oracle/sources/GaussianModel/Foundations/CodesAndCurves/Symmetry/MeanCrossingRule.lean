import GaussianModel.Foundations.CodesAndCurves.Symmetry.CodeOperations
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Defs

noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Places Sheaf
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {D : PrimeDivisors L Nat.Primes} {ℓ m m' C C' h : ℝ} {S : Set (PrimePlace L)}
  {f f' : PrimePlace L → ℝ}

def MeanLe (D : PrimeDivisors L Nat.Primes) (ℓ : ℝ) (S : Set (PrimePlace L)) (f : PrimePlace L → ℝ) (m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ P in atTop, ∃ g, IntegrableOn g S (window D ℓ P) ∧ f ≤ g ∧ ∫ x in S, g x ∂window D ℓ P ≤ m + ε

namespace MeanLe

theorem zero (p : 0 ≤ m) : MeanLe D ℓ S 0 m := fun ε e => .of_forall fun _ => ⟨0, integrableOn_zero, le_rfl, by simp; positivity⟩

theorem mono (H : MeanLe D ℓ S f m) (l : f' ≤ f) (k : m ≤ m') : MeanLe D ℓ S f' m' := fun ε e =>
  (H ε e).mono fun _ ⟨g, i, a, b⟩ => ⟨g, i, l.trans a, by linarith⟩

theorem add (H : MeanLe D ℓ S f m) (H' : MeanLe D ℓ S f' m') : MeanLe D ℓ S (f + f') (m + m') := fun ε e => by
  filter_upwards [H _ (half_pos e), H' _ (half_pos e)] with P ⟨g, i, a, b⟩ ⟨g', i', a', b'⟩
  exact ⟨_, i.add i', add_le_add a a', by rw [integral_add' i i']; linarith⟩

theorem mul (H : MeanLe D ℓ S f m) (p : 0 ≤ C) : MeanLe D ℓ S (C * f ·) (C * m) := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e C
  filter_upwards [H δ d] with P ⟨g, i, a, b⟩
  exact ⟨_, i.const_mul C, fun x => mul_le_mul_of_nonneg_left (a x) p, by rw [integral_const_mul]; nlinarith⟩

theorem of_near (H : MeanLe D ℓ S f' m) (s : MeasurableSet S) (one : f ≤ 1) (p : 0 ≤ f') {δ : ℝ} (d : 0 < δ)
    (small : ∀ᶠ P in atTop, window D ℓ P {x ∈ S | f' x + δ < f x} ≤ .ofReal δ) : MeanLe D ℓ S f (m + (Real.log 4 * Real.exp ℓ + 1) * δ) := by
  intro ε e
  filter_upwards [H ε e, small] with P ⟨g, i, a, b⟩ small
  obtain ⟨T, sub, t, eq⟩ := exists_measurable_superset ((window D ℓ P).restrict S) {x | f' x + δ < f x}
  rw [Measure.restrict_apply' s (t := {x | _}), Set.inter_comm] at eq
  have h₁ : ((window D ℓ P).restrict S).real T ≤ δ := ENNReal.toReal_le_of_le_ofReal d.le (eq.trans_le small)
  have h₂ : (window D ℓ P).real S ≤ Real.log 4 * Real.exp ℓ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((window_le fun _ _ => prob_le_one).trans (mul_one _).le)
  have j (c : ℝ) : IntegrableOn (fun _ => c) S (window D ℓ P) := integrable_const c
  refine ⟨_, (i.add (j δ)).add ((j 1).indicator t), fun x => ?_, ?_⟩
  · by_cases k : x ∈ T <;> simp [k]
    exacts [by linarith [a x, show f x ≤ 1 from one x, show 0 ≤ f' x from p x],
      by linarith [a x, show f x ≤ f' x + δ from not_lt.1 fun l => k (sub l)]]
  · rw [integral_add' (i.add (j δ)) ((j 1).indicator t), integral_add' i (j δ), setIntegral_const, integral_indicator_const _ t]
    simp only [smul_eq_mul]; nlinarith

theorem of_most (s : MeasurableSet S) (one : f ≤ 1) (H : ∀ δ > 0, ∃ f' ≥ 0, MeanLe D ℓ S f' m ∧ ∀ᶠ x in most D, x ∈ S → f x ≤ f' x + δ) :
    MeanLe D ℓ S f m := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp ℓ + 1)
  obtain ⟨f', p, H, k⟩ := H δ d
  simpa using H.of_near s one p d (by simpa using ENNReal.tendsto_nhds_zero.1 (most_iff.2 k ℓ) (.ofReal δ) (by simpa)) _ (sub_pos.2 l)

theorem integral_le (H : MeanLe D ℓ S f m) (p : 0 ≤ f) (l : m < m') : ∀ᶠ P in atTop, ∫ x in S, f x ∂window D ℓ P ≤ m' :=
  (H _ (sub_pos.2 l)).mono fun _ ⟨_, i, a, b⟩ => (integral_mono_of_nonneg (.of_forall p) i (.of_forall a)).trans (by simpa using b)

end MeanLe

variable (θ : Classes D Z) {θ' : Classes D Z'} {A A' : Z → L.Sub Unit} {z : Z}

def crossing (A : Z → L.Sub Unit) (h : ℝ) (z : Z) (x : PrimePlace L) : ℝ := thickDist D x (h * Z.exp z) (A z) (A (z * (θ.cls x)⁻¹))

def Lip (C : ℝ) (A : Z → L.Sub Unit) : Prop := ∀ h > 0, ∀ z, MeanLe D θ.length θ.given (crossing θ A h z) (C * h)

variable {θ}

theorem crossing_nonneg : 0 ≤ crossing θ A h z := fun _ => locDist_nonneg ..

theorem crossing_le_one : crossing θ A h z ≤ 1 := fun _ =>
  (locDist_le ..).trans ((dist_eq_rk ..).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)))

theorem integrable_crossing (c : Continuous A) (μ : Measure (PrimePlace L)) [IsFiniteMeasure μ] : Integrable (crossing θ A h z) μ :=
  .of_mem_Icc 0 1 (measurable_locDist' (X := fun _ => A z) continuous_const c measurable_snd (measurable_depth.const_mul _)
    (θ.measurable.inv.const_mul z)).aemeasurable (.of_forall fun x => ⟨crossing_nonneg x, crossing_le_one x⟩)

theorem meanLe_of_crosses (c : θ.Crosses A) (e : 0 < m) : ∃ h > 0, ∀ z, MeanLe D θ.length θ.given (crossing θ A h z) m := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp θ.length + 1)
  obtain ⟨h, p, H⟩ := c δ d
  exact ⟨h, p, fun z => ((MeanLe.zero le_rfl).of_near θ.measurableSet crossing_le_one le_rfl d (by simpa [crossing] using H z)).mono le_rfl (by linarith)⟩

theorem crosses_iff (c : Continuous A) :
    θ.Crosses A ↔ ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ P in atTop, ∫ x in θ.given, crossing θ A h z x ∂window D θ.length P ≤ ε := by
  refine ⟨fun H ε e => (meanLe_of_crosses H (half_pos e)).imp fun h ⟨p, H⟩ => ⟨p, fun z => (H z).integral_le crossing_nonneg (half_lt_self e)⟩,
    fun H ε e => (H _ (mul_pos e e)).imp fun h ⟨p, H⟩ => ⟨p, fun z => (H z).mono fun P l => ?_⟩⟩
  have := le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall crossing_nonneg) (integrable_crossing c _) ε).trans l) e
  rw [measureReal_restrict_apply' θ.measurableSet] at this
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (this.trans' (measureReal_mono fun x m => ⟨m.2.le, m.1⟩))

theorem lipschitz_iff (c : Continuous A) : θ.Lipschitz A ↔ ∃ C > 0, Lip θ C A :=
  ⟨fun ⟨C, H⟩ => ⟨max C 1, by positivity, fun h p z ε e => (H h p z).mono fun _ l =>
    ⟨_, integrable_crossing c _, le_rfl, l.trans (by nlinarith [le_max_left C 1])⟩⟩,
    fun ⟨C, _, H⟩ => ⟨C + 1, fun h p z => (H h p z).integral_le crossing_nonneg (by linarith)⟩⟩

theorem locDist_inf {X Y Q : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (q : Bdl Q) (i : Indep Q X) (j : Indep Q Y) (v a) :
    locDist v a (X ⊓ Q) (Y ⊓ Q) = rk Q * locDist v a X Y := by
  have e a : sumRk v a (X ⊓ Q) (Y ⊓ Q) = rk Q * sumRk v a X Y := by
    have i := apart_sheaf i
    have j := apart_sheaf j
    rw [sumRk_eq v a x y, sumRk_eq v a (Bdl.inf x q) (Bdl.inf y q), ← tail_sheaf_smul q (i.sup_right j), i.smul_sup j, sheaf_smul i, sheaf_smul j,
      pow_unit, sheaf_inf x q, sheaf_inf y q]
  simp only [locDist_eq, locRk, e, intervalIntegral.integral_const_mul, i.symm.rk_inf, j.symm.rk_inf]; ring

namespace Lip

theorem mono (H : Lip θ C A) (l : C ≤ C') : Lip θ C' A := fun h p z => (H h p z).mono le_rfl (by gcongr)

theorem const (X) : Lip θ 0 fun _ => X := fun h _ _ => (MeanLe.zero le_rfl).mono (fun _ => (locDist_le ..).trans (dist_self X).le) (zero_mul h).ge

theorem moved (H : Lip θ C A) (c : UniformContinuous A) {i} (m : Moved θ i θ') {g} (e : Z.pos g = 0) : Lip θ' C fun u => A (g * i u) := by
  intro h p u
  rw [m.given, m.length]
  refine .of_most θ.measurableSet crossing_le_one fun δ d => ⟨_, crossing_nonneg, H h p (g * i u), (m.thickDist_le c d).mono fun x l k => ?_⟩
  exact (l k ..).trans_eq (by simp [crossing, Flow.exp, e, m.pos])

theorem inf (H : Lip θ C A) (b : ∀ z, Bdl (A z)) {Q : L.Sub Unit} (q : Bdl Q) (i : ∀ z, Indep Q (A z)) : Lip θ (rk Q * C) fun z => A z ⊓ Q :=
  fun h p z => ((H h p z).mul (rk_nonneg Q)).mono (fun _ => (locDist_inf (b _) (b _) q (i _) (i _) ..).le) (mul_assoc ..).ge

theorem sup (H : Lip θ C A) (H' : Lip θ C' A') (c : θ.IsCode A) (c' : θ.IsCode A') : Lip θ (C + C') fun z => A z ⊔ A' z := by
  refine fun h p z => .of_most θ.measurableSet crossing_le_one fun δ d =>
    ⟨_, add_nonneg crossing_nonneg crossing_nonneg, add_mul C C' h ▸ (H h p z).add (H' h p z), ?_⟩
  have p := mul_pos p (Z.exp_pos z)
  filter_upwards [most_depth_pos D, ((c.prod c').tendsto_loss (K := ker (.fst + .snd)) p (by in_class) z).eventually_le_const d] with x q s _
  simp only [crossing, Lin.Sub.sup_eq_map]
  exact (locDist_map_le _ _ _ (mul_pos p q) _).trans (add_le_add (locDist_prod ..).le s)

theorem of_near (H : ∀ ε > 0, ∃ A', Lip θ C A' ∧ ∀ z, dist (A z) (A' z) ≤ ε) : Lip θ C A := fun h p z =>
  .of_most θ.measurableSet crossing_le_one fun δ d =>
    have ⟨_, H, l⟩ := H _ (half_pos d)
    ⟨_, crossing_nonneg, H h p z, .of_forall fun _ _ => (locDist_le_add ..).trans (add_le_add le_rfl ((add_le_add (l _) (l _)).trans (add_halves δ).le))⟩

end Lip
end GaussianFoundations.Integers.Symmetry
