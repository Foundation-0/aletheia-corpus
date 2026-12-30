import PCurvature.UniversalBoxes.RegularRepresentation
import PCurvature.UniversalBoxes.OrbifoldFundamentalGroup
import PCurvature.UniversalBoxes.TaylorPolynomialApproximation
import PCurvature.VectorBundles.Main

namespace PCurvatureTheory.Universal
open Filter Real Metric Polynomial

variable {P : Finset ℂ} {ν e : ℕ} {Γ : Type} [Group Γ] {s : Cochain P Γ} {word : Γ → List (Chart P × Chart P)}

theorem exists_member (hs : IsCocycle s) (Z : Finset (Disc P ν)) (W : Finset Γ) {B θ : ℝ} (B₀ : 0 < B) (hB : ∀ a : Z, ∀ z ∈ a.1.set 6, pole P z ≤ B)
    (θ₀ : 0 < θ) (θ₁ : θ ≤ 1) : ∃ m, ∀ A ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ F : Γ → Chart P → ℂ → ℂ, (∀ g i, DifferentiableOn ℂ (F g i) i.set) →
      (∀ g (i j : Chart P), ∀ z ∈ i.set ∩ j.set, F (s i j * g) i z = F g j z) →
      (∀ a : Z, ∀ g ∈ W, ∀ z ∈ a.1.set 6, ‖F g a.1.chart z‖ ≤ A * (pole P z ^ (ν + 1)) ^ N ∧
        ∀ i : Chart P, z ∈ i.set → s i a.1.chart * g ∉ W → ‖F g a.1.chart z‖ ≤ A * θ ^ N) →
      ∃ f, IsMember s Z W 3 (2 * θ) N f ∧ (∀ a g, Short m N (f a g)) ∧ ∀ a : Z, ∀ g ∈ W, ∀ z ∈ a.1.set 3, ‖(f a g).eval z - F g a.1.chart z‖ ≤ θ ^ N := by
  obtain ⟨m, hm⟩ := (eventually_all.2 fun a : Z => exists_polynomial a.1.c (r := 6 * a.1.r) (by linarith [a.1.pos]) (pow_pos B₀ (ν + 2)) θ₀).exists
  refine ⟨m, fun A A₀ => ?_⟩
  filter_upwards [eventually_ne_atTop 0, eventually_le_two_pow (A + 2)] with N N₀ hA F holo glued bound
  have le (a : Z) (g) (hg : g ∈ W) (z) (hz : z ∈ a.1.set 6) : ‖F g a.1.chart z‖ + 1 ≤ (pole P z ^ (ν + 2)) ^ N := by
    have : 1 ≤ (pole P z ^ (ν + 1)) ^ N := one_le_pow₀ (one_le_pow₀ (one_le_pole P z))
    have : A + 2 ≤ pole P z ^ N := by grw [hA, ← two_le_pole]
    rw [pow_succ' _ (ν + 1), mul_pow]
    nlinarith [(bound a g hg z hz).1]
  have (a : Z) (g) : ∃ p, Short m N p ∧ (g ∉ W → p = 0) ∧ (g ∈ W → ∀ z ∈ a.1.set 3, ‖p.eval z - F g a.1.chart z‖ ≤ θ ^ N) := by
    by_cases hg : g ∈ W
    · obtain ⟨p, h₁, h₂, h₃⟩ := hm a N N₀ _ ((holo g _).mono a.1.subset) fun z hz => by
        have := pole_pos P z
        grw [← hB a z hz, ← le a g hg z hz]
        simp
      exact ⟨p, ⟨h₁, h₂⟩, absurd hg, fun _ z hz => h₃ z (closedBall_subset_closedBall (by linarith) hz)⟩
    · exact ⟨0, short_zero m N, by simp [hg]⟩
  choose f short zero near using this
  refine ⟨f, ⟨zero, fun a g hg z hz => ?_, fun a b g z hz => ?_⟩, short, near⟩
  · have := pole_pos P z
    grw [norm_le_norm_add_norm_sub' _ (F g a.1.chart z), near a g hg z (a.1.mono hz), pow_le_one₀ θ₀.le θ₁, le a g hg z (a.1.mono hz), (a.1.weight z (a.1.set_one ▸ hz)).1]
  have a₆ : z ∈ a.1.set 6 := a.1.mono hz.1
  have b₆ : z ∈ b.1.set 6 := b.1.mono hz.2
  have eq := glued g a.1.chart b.1.chart z ⟨a.1.subset a₆, b.1.subset b₆⟩
  have pos : 0 < θ ^ N := by positivity
  grw [mul_pow, ← hA]
  by_cases ha : s a.1.chart b.1.chart * g ∈ W <;> by_cases hb : g ∈ W
  · grw [norm_sub_le_norm_sub_add_norm_sub _ (F g b.1.chart z), norm_sub_rev (F ..), near b g hb z hz.2, ← eq, near a _ ha z hz.1]
    nlinarith
  · have small := (bound a _ ha z a₆).2 b.1.chart (b.1.subset b₆) (by rwa [← mul_assoc, hs.inv (b.1.subset b₆) (a.1.subset a₆), one_mul])
    grw [zero b g hb, eval_zero, sub_zero, norm_le_norm_add_norm_sub' _ (F g b.1.chart z), ← eq, small, near a _ ha z hz.1]
    linarith
  · grw [zero a _ ha, eval_zero, zero_sub, norm_neg, norm_le_norm_add_norm_sub' _ (F g b.1.chart z), near b g hb z hz.2, (bound b g hb z b₆).2 _ (a.1.subset a₆) ha]
    linarith
  · rw [zero a _ ha, zero b g hb, sub_self, norm_zero]
    positivity

theorem IsInitial.lower (hs : IsInitial e s word) (he : 0 < e) (Z : Finset (Disc P ν)) {ε : ℝ} (ε₀ : 0 < ε) (ε₁ : ε ≤ 1) :
    ∃ W m, ∀ (G V κ : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [Fintype κ]
      (v : Module.Basis κ ℂ V) (M : Cochain P G), IsRep e M → ∀ᶠ N : ℕ in atTop, ∀ u : Chart P → ℂ → V, IsSection M u →
      (∀ a : Z, ∀ z ∈ a.1.set 6, ‖u a.1.chart z‖ ≤ pole P z ^ (ν * N)) → ∃ f : κ → _, (∀ μ, IsMember s Z W 3 ε N (f μ)) ∧ (∀ μ a g, Short m N (f μ a g)) ∧
        ∀ a : Z, ∀ z ∈ a.1.set 1, ‖u a.1.chart z - ∑ μ, ∑ g ∈ W, (f μ a g).eval z • holonomy M (word g) • v μ‖ ≤ ε ^ N := by
  obtain ⟨θ, rfl⟩ : ∃ θ, ε = 2 * θ := ⟨ε / 2, by ring⟩
  have θ₀ : 0 < θ := by linarith
  obtain ⟨B, B₀, hB⟩ : ∃ B > 0, ∀ a : Z, ∀ z ∈ a.1.set 6, pole P z ≤ B := by
    refine ((eventually_gt_atTop 0).and (eventually_all.2 fun a : Z => ?_)).exists
    obtain ⟨B, h⟩ := (isCompact_closedBall ..).bddAbove_image fun z hz => (continuousAt_pole (Chart.notMem (a.1.subset hz))).continuousWithinAt
    exact (eventually_ge_atTop B).mono fun B' le z hz => (h ⟨z, hz, rfl⟩).trans le
  obtain ⟨W, hW⟩ := exists_partition hs.rep he (-log (θ / B ^ ν)) B
  have depth (N : ℕ) : exp (- -log (θ / B ^ ν) * N) = (θ / B ^ ν) ^ N := by rw [neg_neg, mul_comm, exp_nat_mul, exp_log (by positivity)]
  simp only [depth] at hW
  obtain ⟨m, hm⟩ := exists_member hs.rep.toIsCocycle Z W B₀ hB θ₀ (by linarith)
  refine ⟨W, m, fun G V κ _ _ _ _ _ _ v M hM => ?_⟩
  have := Module.Finite.of_basis v
  obtain ⟨φ, hφ, hM'⟩ := hs.lift hM
  let l (μ : κ) (g : Γ) : V →L[ℂ] ℂ := (v.coord μ ∘ₗ DistribSMul.toLinearMap ℂ V (φ g⁻¹)).toContinuousLinearMap
  have hl (μ g x) : l μ g x = v.repr (φ g⁻¹ • x) μ := rfl
  obtain ⟨A, A₀, hA⟩ : ∃ A ≥ 0, ∀ μ, ∀ g ∈ W, ‖l μ g‖ ≤ A :=
    ((eventually_ge_atTop 0).and (eventually_all.2 fun μ => (eventually_all_finset W).2 fun g _ => eventually_ge_atTop _)).exists
  filter_upwards [hW, hm A A₀, eventually_le_two_pow (1 + ∑ μ, ∑ g ∈ W, ‖φ g • v μ‖)] with N ⟨χ, holo, glued, le, small⟩ member large u hu bound
  replace small (a : Z) (z) (hz : z ∈ a.1.set 6) (i hi) := small i z hi ((norm_le_far z).trans ((far_le_pole P z).trans (hB a z hz)))
  have (μ : κ) := member (fun g i z => χ g i z * l μ g (u i z)) (fun g i => (holo g i).mul ((l μ g).differentiable.comp_differentiableOn (hu.holo i)))
    (fun g i j z hz => by rw [glued g i j z hz, hu.glued hz.1 hz.2, hM' hz.1 hz.2, hl, hl, ← mul_smul, ← map_mul]; simp)
    fun a g hg z hz => by
      have := pole_pos P z
      have := far_pos z
      have h : ‖l μ g (u a.1.chart z)‖ ≤ A * pole P z ^ (ν * N) := by grw [(l μ g).le_opNorm, hA μ g hg, bound a z hz]
      refine ⟨?_, fun i hi out => ?_⟩
      · grw [norm_mul, h, le g _ z (a.1.subset hz)]
        beta_reduce
        grw [far_le_pole P z]
        exact le_of_eq (by ring)
      · grw [norm_mul, h, ← glued g i _ z ⟨hi, a.1.subset hz⟩, (small a z hz i hi).2 _ out, hB a z hz]
        exact le_of_eq (by rw [pow_mul, div_pow]; field_simp)
  choose f hf short near using this
  refine ⟨f, hf, short, fun a z hz => ?_⟩
  have a₆ : z ∈ a.1.set 6 := a.1.mono hz
  have expand (g x) : ∑ μ, l μ g x • φ g • v μ = x := by
    simp only [← smul_comm (φ g), ← Finset.smul_sum, hl, v.sum_repr, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have one : ‖u a.1.chart z - ∑ μ, ∑ g ∈ W, (χ g a.1.chart z * l μ g (u a.1.chart z)) • φ g • v μ‖ ≤ θ ^ N := by
    have := pole_pos P z
    calc _ = ‖(∑ g ∈ W, χ g a.1.chart z - 1) • u a.1.chart z‖ := by
          rw [Finset.sum_comm, norm_sub_rev]; simp only [mul_smul, ← Finset.smul_sum, expand, sub_smul, Finset.sum_smul, one_smul]
      _ ≤ _ := by grw [norm_smul, (small a z a₆ _ (a.1.subset a₆)).1, bound a z a₆, hB a z a₆, pow_mul, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add one (?_ : _ ≤ ∑ μ, ∑ g ∈ W, θ ^ N * ‖φ g • v μ‖)).trans ?_)
  · simp only [hφ, ← Finset.sum_sub_distrib, ← sub_smul]
    exact norm_sum_le_of_le _ fun μ _ => norm_sum_le_of_le _ fun g hg => by grw [norm_smul, norm_sub_rev, near μ a g hg z (a.1.mono hz)]
  · grw [mul_pow, ← large]
    simp only [← Finset.mul_sum]
    linarith

end PCurvatureTheory.Universal
