import PCurvature.VectorBundles.LiftingSections.SmoothSplitting
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section

namespace PCurvatureTheory
open Filter Real

variable {P : Finset ℂ} {e : ℕ}

namespace Lift

variable {G : Type}

theorem exists_length [Monoid G] (M : Cochain P G) (m : ℕ) :
    ∃ (W : Finset G) (l : G → ℕ), l 1 = 0 ∧ (∀ g, l g ≤ m) ∧ (∀ g ∉ W, l g = m) ∧ ∀ i j g, l (M i j * g) ≤ l g + 1 := by
  classical
  induction m with
  | zero => exact ⟨∅, 0, by simp⟩
  | succ m ih =>
    obtain ⟨W, l, one, le, out, step⟩ := ih
    obtain ⟨W', h₁, h⟩ : ∃ W' : Finset G, 1 ∈ W' ∧ ∀ i j, ∀ g ∈ W, M i j * g ∈ W' :=
      ⟨insert 1 (Finset.univ.image fun p : _ × _ × W => M p.1 p.2.1 * p.2.2), by simp,
        fun i j g h => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, j, ⟨g, h⟩), by simp, rfl⟩)⟩
    refine ⟨W', fun g => if g ∈ W' then l g else m + 1, by simp [*], by grind, by grind, fun i j g => ?_⟩
    have := step i j g; have := le g; have := out g; have := h i j g
    grind

abbrev Sums (G : Type) := lp (fun _ : G => ℂ) 1

theorem hasSum_norm (v : Sums G) : HasSum (‖v ·‖) ‖v‖ := by simpa using lp.hasSum_norm (by simp) v

theorem norm_div_le {w : G → ℂ} (hw : ∀ g, 1 ≤ ‖w g‖) (v : Sums G) (g : G) : ‖v g / w g‖ ≤ ‖v g‖ := by
  rw [norm_div]; exact div_le_self (norm_nonneg _) (hw g)

theorem exists_sum {w : G → ℂ} (hw : ∀ g, 1 ≤ ‖w g‖) : ∃ p : Sums G →L[ℂ] ℂ, ∀ v, HasSum (fun g => v g / w g) (p v) := by
  have sum (v : Sums G) : Summable fun g => v g / w g := (hasSum_norm v).summable.of_norm_bounded (norm_div_le hw v)
  let p : Sums G →ₗ[ℂ] ℂ :=
    { toFun v := ∑' g, v g / w g
      map_add' u v := (tsum_congr fun g => add_div ..).trans ((sum u).tsum_add (sum v))
      map_smul' c v := (tsum_congr fun g => mul_div_assoc c ..).trans tsum_mul_left }
  exact ⟨p.mkContinuous 1 fun v => (tsum_of_norm_bounded (hasSum_norm v) (norm_div_le hw v)).trans (one_mul _).ge, fun v => (sum v).hasSum⟩

theorem exists_action [Group G] {w : G → ℂ} (hw : ∀ g, 1 ≤ ‖w g‖) {B : ℝ} (le : ∀ g, ‖w g‖ ≤ B) :
    ∃ ρ : G →* Module.End ℂ (Sums G), ∀ h v g, ρ h v (h * g) = w (h * g) * (v g / w g) := by
  have ne (g) : w g ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (hw g))
  have mem (h : G) (v : Sums G) : Memℓp (fun g => w g * (v (h⁻¹ * g) / w (h⁻¹ * g))) 1 := by
    refine memℓp_gen ((((Equiv.mulLeft h⁻¹).summable_iff.2 (hasSum_norm v).summable).mul_left B).of_nonneg_of_le (fun _ => by positivity) fun g => ?_)
    rw [ENNReal.toReal_one, rpow_one]; exact norm_mul_le_of_le (le g) (norm_div_le hw v _)
  let ρ (h : G) : Module.End ℂ (Sums G) :=
    { toFun v := ⟨_, mem h v⟩
      map_add' u v := lp.ext (funext fun g => show _ * ((u _ + v _) / _) = _ * _ + _ * _ by ring)
      map_smul' c v := lp.ext (funext fun g => show _ * (c * v _ / _) = c * (_ * _) by ring) }
  have hρ (h v g) : ρ h v g = w g * (v (h⁻¹ * g) / w (h⁻¹ * g)) := rfl
  clear_value ρ
  refine ⟨⟨⟨ρ, LinearMap.ext fun v => lp.ext (funext fun g => ?_)⟩, fun h h' => LinearMap.ext fun v => lp.ext (funext fun g => ?_)⟩, ?_⟩ <;>
    simp [hρ, ne, mul_div_cancel₀, mul_assoc]

theorem exists_weighted [Group G] {M : Cochain P G} (hM : IsRep e M) (he : 0 < e) : ∃ C > 0, ∀ n > 0, ∀ (w : G → ℂ) (B : ℝ), w 1 = 1 → (∀ g, 1 ≤ ‖w g‖) →
    (∀ g, ‖w g‖ ≤ B) → (∀ i j g, ‖w (M i j * g)‖ ≤ 2 ^ n * ‖w g‖) → ∃ f : Chart P → ℂ → Sums G, (∀ i, DifferentiableOn ℂ (f i) i.set) ∧
      AtMost f (far · ^ (C * n)) ∧ (∀ i : Chart P, ∀ z ∈ i.set, HasSum (fun g => f i z g / w g) 1) ∧
      ∀ g (i j : Chart P), ∀ z ∈ i.set ∩ j.set, f i z (M i j * g) / w (M i j * g) = f j z g / w g := by
  classical
  obtain ⟨C, lift⟩ := exists_lift P he
  refine ⟨C * C + C + 1, by omega, fun n hn w B one hw le step => ?_⟩
  have ne (g) : w g ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (hw g))
  obtain ⟨ρ, hρ⟩ := exists_action hw le
  obtain ⟨p, hp⟩ := exists_sum hw
  have norm : NormLE (Sums G) (fun i j => ρ (M i j)) (2 ^ n) := fun i j v => by
    refine hasSum_le (fun g => ?_) ((Equiv.mulLeft (M i j)).hasSum_iff.2 (hasSum_norm (ρ (M i j) v))) ((hasSum_norm v).mul_left _)
    simp only [Function.comp, Equiv.coe_mulLeft, hρ]
    exact (norm_mul_le_of_le (step i j g) le_rfl).trans (by simp [mul_assoc, mul_div_cancel₀, ne])
  obtain ⟨f, hf, le, eq⟩ := lift _ (Sums G) ℂ ℂ _ _ p (lp.singleContinuousLinearMap ℂ (fun _ : G => ℂ) 1 1) n _ (hM.map ρ) (hM.map (1 : G →* ℂ)) norm
    (fun i j v => by simpa using le_mul_of_one_le_left (norm_nonneg v) (one_le_pow₀ one_le_two)) (fun v => by simp)
    (fun v => ((hp _).unique (hasSum_single 1 fun g h => by simp [h])).trans (by simp [one]))
    (fun i j v => ((Equiv.mulLeft (M i j)).hasSum_iff.2 (hp _)).unique (by simpa [Function.comp_def, hρ, ne] using hp v)) hn le_rfl
    (fun _ _ => 1) ⟨by simp [Glued], fun _ => differentiableOn_const _⟩ fun i z _ => by simpa using one_le_pow₀ (one_le_far z)
  refine ⟨f, hf.holo, le.mono fun z _ => ?_, fun i z h => eq i z h ▸ hp _, fun g i j z h => by simp [hf.glued h.1 h.2, hρ, ne]⟩
  have := one_le_far z
  calc _ ≤ (far z ^ C) ^ (C * n) * far z ^ (C * n) := by gcongr; exact natCast_le_far_pow C z
    _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ this (by nlinarith)

end Lift

open Lift in
theorem exists_partition {G : Type} [Group G] {M : Cochain P G} (hM : IsRep e M) (he : 0 < e) (L r : ℝ) :
    ∃ W : Finset G, ∀ᶠ N : ℕ in atTop, ∃ χ : G → Chart P → ℂ → ℂ, (∀ g i, DifferentiableOn ℂ (χ g i) i.set) ∧
      (∀ g (i j : Chart P), ∀ z ∈ i.set ∩ j.set, χ (M i j * g) i z = χ g j z) ∧ (∀ g, AtMost (χ g) (far · ^ N)) ∧
      ∀ i : Chart P, ∀ z ∈ i.set, ‖z‖ ≤ r → ‖∑ g ∈ W, χ g i z - 1‖ ≤ exp (-L * N) ∧ ∀ g ∉ W, ‖χ g i z‖ ≤ exp (-L * N) := by
  obtain ⟨C, hC, H⟩ := exists_weighted hM he
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ((2 + r) / exp (-L)) one_lt_two
  obtain ⟨W, l, one, le, out, step⟩ := exists_length M (2 * C * a)
  refine ⟨W, (eventually_ge_atTop C).mono fun N hN => ?_⟩
  obtain ⟨n, hn, low, high⟩ : ∃ n > 0, C * n ≤ N ∧ N ≤ 2 * C * n :=
    ⟨N / C, Nat.div_pos hN hC, Nat.mul_div_le .., by nlinarith [Nat.lt_mul_div_succ N hC, Nat.div_pos hN hC]⟩
  let w (g : G) : ℂ := 2 ^ (n * l g)
  have norm (g) : ‖w g‖ = 2 ^ (n * l g) := by simp [w]
  have hw (g) : 1 ≤ ‖w g‖ := norm g ▸ one_le_pow₀ one_le_two
  obtain ⟨f, holo, hf, sum, eq⟩ := H n hn w _ (by simp [w, one]) hw (fun g => (norm g).trans_le (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left n (le g))))
    fun i j g => by rw [norm, norm, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by nlinarith [step i j g])
  replace hf := hf.mono fun z _ => pow_le_pow_right₀ (one_le_far z) low
  have coord (v : Sums G) (g) : ‖v g‖ ≤ ‖v‖ := lp.norm_apply_le_norm one_ne_zero v g
  refine ⟨fun g i z => f i z g / w g, fun g i => ((lp.evalCLM ℂ (fun _ : G => ℂ) 1 g).differentiable.comp_differentiableOn (holo i)).mul_const _, eq,
    fun g i z h => (norm_div_le hw _ g).trans ((coord _ g).trans (hf i z h)), fun i z h hr => ?_⟩
  have small : ‖f i z‖ / (2 ^ a) ^ N ≤ exp (-L * N) := by
    have := far_pos z
    grw [hf i z h, ← div_pow, mul_comm, exp_nat_mul]; gcongr
    rw [div_le_comm₀ (by positivity) (exp_pos _)]; grw [← ha, far, hr]
  have tail (g) (hg : g ∉ W) : ‖f i z g / w g‖ ≤ ‖f i z g‖ / (2 ^ a) ^ N := by
    rw [norm_div, norm, out g hg, ← pow_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (pow_le_pow_right₀ one_le_two (by nlinarith))
  refine ⟨le_trans ?_ small, fun g hg => (tail g hg).trans (le_trans (by grw [coord]) small)⟩
  have rest := (W.hasSum_iff_compl).1 (sum i z h)
  have all := (hasSum_norm (f i z)).div_const ((2 ^ a) ^ N)
  rw [norm_sub_rev]
  exact (rest.norm_le_of_bounded (W.hasSum_iff_compl.1 all) fun g => tail g g.2).trans (sub_le_self _ (by positivity))

end PCurvatureTheory
