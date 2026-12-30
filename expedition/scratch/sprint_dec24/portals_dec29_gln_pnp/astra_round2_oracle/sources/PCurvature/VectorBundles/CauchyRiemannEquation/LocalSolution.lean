import PCurvature.VectorBundles.CauchyRiemannEquation.WeightedCauchyTransform
import PCurvature.VectorBundles.CauchyRiemannEquation.FramedCover

noncomputable section
namespace PCurvatureTheory
open Set Metric Filter Topology Cusp
open scoped ContDiff

variable {P : Finset ℂ} {e : ℕ} {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {K U : Set ℂ}

structure IsSmooth [SMul G V] (M : Cochain P G) (f : Chart P → ℂ → V) : Prop where
  glued : Glued M f
  smooth (i) : ContDiffOn ℝ ∞ (f i) i.set

namespace Solve

theorem eventually_small {A c ε : ℝ} (hA : 0 ≤ A) (C₀ : ℕ) (c₀ : 0 ≤ c) (c₁ : c < 1) (hε : 0 < ε) :
    ∀ᶠ C : ℕ in atTop, ∀ n k, 0 < n → C * n ≤ k → A * 2 ^ (C₀ * n) * c ^ k ≤ ε := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one c₀ c₁).const_mul (2 ^ C₀)
  filter_upwards [t.eventually_le_const (u := 1) (by simp), (t.const_mul A).eventually_le_const (u := ε) (by simpa)] with C a b n k hn le
  grw [pow_le_pow_of_le_one c₀ c₁.le le, pow_mul, pow_mul, mul_assoc, ← mul_pow, pow_le_of_le_one (by positivity) a hn.ne', b]

variable [CompleteSpace V] {M : Cochain P (V →L[ℂ] V)} {E F : Chart P → ℂ → V →L[ℂ] V}

theorem pull (T : Trivial M U E F) (hU : IsOpen U) {w : Chart P → ℂ → V} (hw : IsSmooth M w) (hK : IsClosed K) (sub : ∀ z ∈ K, z ∈ U ∧ z ∉ P)
    (h : ∀ i : Chart P, ∀ z ∈ i.set, z ∉ K → w i z = 0) :
    ∃ g, ContDiff ℝ ∞ g ∧ (∀ z ∉ K, g z = 0) ∧ ∀ i : Chart P, ∀ z ∈ i.set, g z = F i z (w i z) := by
  let g := K.indicator fun z => F (.at P z) z (w (.at P z) z)
  have e (i : Chart P) (z) (m : z ∈ i.set) : g z = F i z (w i z) := by
    have a := Chart.mem_at (Chart.notMem m)
    by_cases k : z ∈ K
    · rw [← T.glued_inv (sub z k).1 a m]; simp [g, k, hw.glued a m]
    · simp [g, k, h i z m k]
  refine ⟨g, contDiff_of_tsupport fun z k => ?_, fun z k => indicator_of_notMem k _, e⟩
  obtain ⟨k, n⟩ := sub z (closure_minimal support_indicator_subset hK k)
  have a := Chart.mem_nhds (Chart.mem_at n)
  exact (contDiffAt_holo_apply (fun t m => (T.right m.1 m.2).differentiableWithinAt) (inter_mem (hU.mem_nhds k) a)
    ((hw.smooth _).contDiffAt a)).congr_of_eventuallyEq (mem_of_superset a (e _))

theorem push (T : Trivial M U E F) (hU : IsOpen U) {χ : ℂ → ℂ} {u : ℂ → V} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (h : ∀ z ∉ U, ∀ᶠ t in 𝓝 z, χ t = 0) : IsSmooth M (fun i z => χ z • E i z (u z)) ∧
    ∀ i : Chart P, ∀ z ∈ i.set, dbar (fun z => χ z • E i z (u z)) z = χ z • E i z (dbar u z) + dbar χ z • E i z (u z) := by
  have (i : Chart P) (z) (m : z ∈ i.set) : ContDiffAt ℝ ∞ (fun z => χ z • E i z (u z)) z ∧
      dbar (fun z => χ z • E i z (u z)) z = χ z • E i z (dbar u z) + dbar χ z • E i z (u z) := by
    by_cases k : z ∈ U
    · have s := contDiffAt_holo_apply (fun t m => (T.left m.1 m.2).differentiableWithinAt) (inter_mem (hU.mem_nhds k) (Chart.mem_nhds m)) hu.contDiffAt
      refine ⟨hχ.contDiffAt.smul s, ?_⟩
      rw [dbar_smul (hχ.differentiable (by simp) z) (s.differentiableAt (by simp)), dbar_apply (T.left k m) (hu.differentiable (by simp) z)]
    · have e : ∀ᶠ t in 𝓝 z, χ t • E i t (u t) = 0 := (h z k).mono (by simp +contextual)
      exact ⟨contDiffAt_const.congr_of_eventuallyEq e, by simp [dbar_of_eventually e, dbar_of_eventually (h z k), (h z k).self_of_nhds]⟩
  refine ⟨⟨fun i j z a b => ?_, fun i z m => (this i z m).1.contDiffWithinAt⟩, fun i z m => (this i z m).2⟩
  by_cases k : z ∈ U
  · simp [T.glued k a b]
  · simp [(h z k).self_of_nhds]

theorem Patch.solve (p : Patch P e) (hK : IsCompact K) (hP : Disjoint K P) (sub : tsupport (dbar p.χ) ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C : ℕ in atTop, ∀ (B : Local P e) (k : ℕ) (w : Chart P → ℂ → B.V) (δ : ℝ), C * B.n ≤ k → 0 ≤ δ → IsSmooth B.M w →
      AtMost w ((K ∩ p.core).indicator (δ * fubini · ^ k)) → ∃ h, IsSmooth B.M h ∧ AtMost h (fun z => ε * (2 ^ (C * B.n) * δ * fubini z ^ k)) ∧
        AtMost (fun i z => w i z - dbar (h i) z) (ε * K.indicator (δ * fubini · ^ k) ·) := by
  obtain ⟨C₀, fr⟩ := p.framed
  obtain ⟨A, A₀, hA⟩ := (hK.bddAbove_image fun z m => (continuousAt_pole (P := P) (disjoint_left.1 hP m)).continuousWithinAt).exists_ge 0
  obtain ⟨D, hD⟩ := p.bump.1.continuous.bounded_above_of_compact_support p.bump.2
  have D₀ := (norm_nonneg _).trans (hD 0)
  obtain ⟨c, c₀, c₁, dec⟩ := exists_decay hK p.pos
  have N₀ := cauchyNorm_nonneg K
  filter_upwards [eventually_small (A := cauchyNorm K * A) (c := 2⁻¹) (by positivity) (C₀ + C₀) (by norm_num) (by norm_num) hε,
    eventually_small (A := D * cauchyNorm K * A) (by positivity) (C₀ + C₀) c₀ c₁ hε] with C h₁ h₂ B k w δ le hδ hw bw
  obtain ⟨E, F, T, b⟩ := fr B
  replace h₁ := h₁ _ _ B.pos le_rfl; replace h₂ := h₂ _ _ B.pos le
  rw [add_mul, pow_add] at h₁ h₂
  have one {z} (m : z ∈ p.core) : p.χ z = 1 := p.one z m z (mem_ball_self p.pos)
  have mem (z) (m : z ∈ K ∩ p.core) : z ∈ p.U ∧ z ∉ P :=
    ⟨not_not.1 fun n => one_ne_zero ((one m.2).symm.trans (p.zero z n).self_of_nhds), disjoint_left.1 hP m.1⟩
  have w₀ (i : Chart P) (z) (m : z ∈ i.set) (n : z ∉ K ∩ p.core) : w i z = 0 := norm_le_zero_iff.1 ((bw i z m).trans_eq (indicator_of_notMem n _))
  obtain ⟨g, sg, g₀, eg⟩ := pull T p.isOpen hw (hK.isClosed.inter p.isClosed) mem w₀
  have gK (z) (m : z ∉ K) := g₀ z fun k => m k.1
  have bg z : ‖g z‖ ≤ 2 ^ (C₀ * B.n) * A * δ * fubini z ^ k := by
    have := fubini_pos z
    by_cases m : z ∈ K ∩ p.core
    · have a := Chart.mem_at (mem z m).2
      grw [eg _ z a, ContinuousLinearMap.le_opNorm, (b _ z (mem z m).1 (mem z m).2).2, hA _ (mem_image_of_mem _ m.1), bw _ z a, indicator_of_mem m,
        mul_assoc _ δ]
    · rw [g₀ z m, norm_zero]; positivity
  obtain ⟨su, du⟩ := weighted_spec sg (.intro hK gK) k
  obtain ⟨sh, dh⟩ := push T p.isOpen p.smooth su p.zero
  have bE {i : Chart P} {z} (m : z ∈ i.set) {a : ℂ} (h : z ∉ p.U → a = 0) v : ‖a • E i z v‖ ≤ ‖a‖ * (2 ^ (C₀ * B.n) * ‖v‖) := by
    by_cases k : z ∈ p.U
    · grw [norm_smul, ContinuousLinearMap.le_opNorm, (b i z k (Chart.notMem m)).1]
    · simp [h k]
  refine ⟨_, sh, fun i z m => ?_, fun i z m => ?_⟩ <;> have hz := fubini_pos z <;> dsimp only
  · grw [bE m fun n => (p.zero z n).self_of_nhds, p.le_one, ← h₁,
      norm_weighted_le hK (by positivity) zero_le_one gK bg fun t _ => by simpa using norm_bergman_le (z := z) (t := t) le_rfl (by simp)]
    rw [inv_pow, one_mul (fubini z)]; field_simp; rfl
  have e : p.χ z • E i z (g z) = w i z := by
    by_cases k : z ∈ K ∩ p.core
    · rw [one k.2, one_smul, eg i z m]; exact congr($(T.mul_inv (mem z k).1 m) _)
    · simp [g₀ z k, w₀ i z m k]
  rw [dh i z m, du, e, sub_add_cancel_left, norm_neg]
  by_cases d : dbar p.χ z = 0
  · simpa [d] using mul_nonneg hε.le (indicator_apply_nonneg fun _ => by positivity)
  have away (t) (n : g t ≠ 0) : ‖bergman z t‖ * fubini t ≤ c * fubini z :=
    have k := not_not.1 (mt (g₀ t) n)
    dec z t k.1 (not_lt.1 fun l => d (dbar_of_eventually ((isOpen_ball.eventually_mem (mem_ball_iff_norm.2 l)).mono (p.one t k.2))))
  grw [indicator_of_mem (sub (subset_tsupport _ d)), bE m fun n => dbar_of_eventually (p.zero z n), hD, ← h₂,
    norm_weighted_le hK (by positivity) c₀ gK bg away]
  exact le_of_eq (by ring)

end Solve
end PCurvatureTheory
