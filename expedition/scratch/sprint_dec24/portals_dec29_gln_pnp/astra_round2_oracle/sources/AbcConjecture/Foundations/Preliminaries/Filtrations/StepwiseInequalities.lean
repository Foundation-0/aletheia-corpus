module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.SublatticeCone
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Domination
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone ValLat
variable {L L' : Type*} [RkLat L] [RkLat L']

theorem rel_map_le_of_lip {f : L → L'} (hf : Monotone f)
    (lip : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := lip a (a ⊓ b) inf_le_left
  have h₂ := val_mono (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem map_step_le_of_tendsto {f : L → L'} (hf : Monotone f)
    (lip : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Fil L} {y : α → Fil L'} {x₀ : Fil L} {y₀ : Fil L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := rel_triangle (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := rel_map_le_of_lip hf lip (x₀.step a) ((x n).step (a - r))
    have h₃ := rel_mono_left (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [rel_step_le x₀ (x n) a hr, rel_step_le (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem dist_sq_le_of_step_le {x y : Fil L} {R : ℝ} (hx : Within x R) (hy : Within y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.mean - x.mean) := by
  have e : ∫ p, |p.1 - p.2| ∂law2 x y = y.mean - x.mean := by
    rw [mean_eq_fst x y, mean_eq_snd x y, ← integral_sub (integrable_snd x y) (integrable_fst x y)]
    refine integral_congr_ae ((ae_fst_le_snd h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (dist_sq_le_of_within hx hy).1

theorem dist_clip_le_two_mul_of_within {x y : Fil L} {R : ℝ≥0} (hy : Within y R) : dist x (x.clip R) ≤ 2 * dist x y := by
  have h₁ := (lipschitzWith_one_clip (L := L) R).dist_le_mul y x
  rw [hy.clip_eq_self, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.clip R)]

theorem dist_clip_le_two_mul_dist_clip (x : Fil L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.clip B) ≤ 2 * dist x (x.clip A) :=
  dist_clip_le_two_mul_of_within ((within_clip_self x A).mono h)

theorem within_iff {x : Fil L} {R : ℝ} : Within x R ↔
    (∀ a, (const (-R) : Fil L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : Fil L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [const_step] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((const_step_of_le ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (const_step_of_lt ha).le)⟩

theorem Within.nrm_le_sqrt {x : Fil L} {R : ℝ} (h : Within x R) (hR : 0 ≤ R) : nrm x ≤ R * √(mass L) := by
  refine (pow_le_pow_iff_left₀ (nrm_nonneg x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt RkLat.mass_nonneg]
  exact nrm_sq_le_of_range (h.low _ le_rfl) h.high

theorem inner_indicator_step_le_sum {J : Type*} (s : Finset J) {V y : Fil L} {z : J → Fil L}
    (pos : ∀ a, ∑ j ∈ s, ip (ind (V.step a)) (z j) ≤ ip (ind (V.step a)) y) (hm : y.mean = ∑ j ∈ s, (z j).mean)
    (h : ip V y ≤ ∑ j ∈ s, ip V (z j)) (a : ℝ) : ip (ind (V.step a)) y ≤ ∑ j ∈ s, ip (ind (V.step a)) (z j) := by
  obtain ⟨lay, hlay⟩ : ∃ lay : Fil L → ℝ → ℝ,
      ∀ w b, lay w b = ip (ind (V.step b)) w - if b ≤ 0 then w.mean else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = ip (ind (V.step b)) y - ∑ j ∈ s, ip (ind (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (lay w) := fun w => funext (hlay w) ▸ integrable_layer V w
  have eq : ∀ w, ∫ b, lay w b = ip V w := fun w => by simp only [hlay, ← inner_eq_integral_steps₂]
  have split : ε = fun b => lay y b - ∑ j ∈ s, lay (z j) b := funext fun b => by
    simp only [hε, hlay, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have int₁ : Integrable fun b => ∑ j ∈ s, lay (z j) b := integrable_finsetSum s fun j _ => int _
  have int₂ : Integrable ε := split ▸ (int y).sub int₁
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) int₁, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg int₂).1 zero
  have cont : ∀ w : Fil L, Tendsto (fun b => ip (ind (V.step b)) w) (𝓝[<] a) (𝓝 (ip (ind (V.step a)) w)) :=
    fun w => ((continuous_coneInner.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_ind_step_left V a)
  have contε : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq contε tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! hne
    have := measure_mono_null (s := Ioo l a) (fun b hb => hne b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end Fil
end AbcFoundations
