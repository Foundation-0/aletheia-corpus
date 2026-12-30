import PCurvature.Hull.Boxes.Body.System

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField Real Body

variable {F : Type} [Field F] [NumberField F] {m σ α : Type} [Fintype m] [Fintype σ] [DecidableEq σ] [Nonempty σ] {ι : F →+* ℂ}

theorem exists_body (hι : ¬ComplexEmbedding.IsReal ι) (B : Box m σ) (num : B.I → B.J → α) (den : α) (w : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ η > 0, ∀ C : ℝ, ∃ R : Recipe F m σ Cut α, ∀ᶠ s : Stage F α in late F α b, ∀ A, s.Names num den A →
      (∀ x ∈ B.body (fun i j => ι (A i j)) (w * s.N) s.N, resize s.M x ∈ R.body ι s.env s.M) ∧
      ∀ y ∈ R.body ι s.env s.M, ∃ x ∈ B.body (fun i j => ι (A i j)) (w * s.N) s.N, ‖y - exp (η * s.N) • resize s.M x‖ ≤ exp (-C * s.N) := by
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (w : ℝ),
    eventually_all.2 fun j => eventually_all.2 fun l => eventually_gt_atTop (B.degree j l : ℝ)] with b hb hw hd η hη C
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ > 0, η = 4 * θ := ⟨η / 4, by positivity, by ring⟩
  have := Classical.decEq B.J
  let ν : B.I ⊕ B.J → ∀ M, Seminorm ℂ ((σ → Fin M) → ℂ) := Sum.elim (fun i => discNorm (B.centre i) (B.radius i)) fun _ _ => normSeminorm _ _
  let u : B.I ⊕ B.J → NNReal := Sum.elim B.bound fun _ => B.size
  let a : B.I ⊕ B.J → B.J → FreeRing α := Sum.elim (fun i j => .of (num i j)) fun i j => if j = i then .of den else 0
  have hν : ∀ i, Gauge ι α b (ν i) := Sum.rec (fun i => gauge_disc hι hb _ (B.radius_pos i)) fun _ => gauge_norm hι hb
  obtain ⟨D, hC, hD⟩ := ((eventually_le_atBot (-C)).and (eventually_all.2 fun i => eventually_le_atBot (log (u i) + θ + θ))).exists
  obtain ⟨C', hm⟩ := exists_mend hν a (u · = 0) D
  obtain ⟨R, hR⟩ := exists_soft hι hb hν a B.degree B.out w B.size (fun i => if u i = 0 then C' - θ else log (u i) + θ) hθ
  use R
  filter_upwards [hm, hR, late_width hw, eventually_all.2 fun j => eventually_all.2 fun l => boxes_lemma7 (F := F) (α := α) (hd j l) 1,
    body_lemma3 ι (.of den) hθ, body_lemma6 ι (.of den) hθ, boxes_lemma9 2 0 hθ, boxes_lemma2.eventually_ne_atTop 0] with s hm hR hw hd hi lo h2 hN A hA
  rw [pow_zero, mul_one] at h2
  have h0 : 0 < ‖coef ι s (.of den)‖ := by simpa [coef] using hA.1
  have hu i (h : u i ≠ 0) : (u i : ℝ) ^ s.N = exp (log (u i) * s.N) := by rw [mul_comm, exp_nat_mul, exp_log (by positivity)]
  have rows (f : B.J → (σ → Fin s.M) → ℂ) : (∀ i, ν i s.M (∑ j, coef ι s (a i j) • f j) ≤ ‖coef ι s (.of den)‖ * u i ^ s.N) ↔
      (∀ i, discNorm (B.centre i) (B.radius i) s.M (∑ j, ι (A i j) • f j) ≤ (B.bound i : ℝ) ^ s.N) ∧ ∀ j, ‖f j‖ ≤ (B.size : ℝ) ^ s.N := by
    have e i j : coef ι s (.of (num i j)) = coef ι s (.of den) * ι (A i j) := by simpa [coef] using congr(ι $(hA.2 i j))
    simp [a, ν, u, e, mul_smul, ← Finset.smul_sum, map_smul_eq_mul, apply_ite (coef ι s), norm_smul, mul_le_mul_iff_right₀ h0]
  simp only [mem_body (fun j l => (lt_add_one _).trans_le (hd j l)) hw]
  constructor
  · rintro _ ⟨f, hf, hs, hb, rfl⟩
    refine hR.1 f hf (fun j => ?_) fun i => ((rows f).2 ⟨hb, hs⟩ i).trans ?_
    · grw [hs, mul_comm, exp_nat_mul]
      gcongr
      linarith [add_one_le_exp B.size]
    · split_ifs with h
      · simp [h, hN, exp_nonneg]
      · grw [hi, hu i h, add_mul, exp_add, mul_comm]
  · intro y hy
    obtain ⟨f, hf, hb, rfl⟩ := hR.2 y hy
    obtain ⟨g, hz, hg, he, hle⟩ := hm f fun i h => by simpa [h] using hb i
    dsimp only at he hle
    have key := (rows fun j => (exp (-(4 * θ * s.N)) : ℂ) • g j).1 fun i => by
      simp only [smul_comm (coef ι s _), ← Finset.smul_sum, map_smul_eq_mul, Complex.norm_real, norm_of_nonneg (exp_nonneg _)]
      obtain h | h := eq_or_ne (u i) 0
      · rw [he i h, mul_zero]; positivity
      · grw [← inv_mul_le_iff₀ h0, lo, hle, hb, ite_eq_right h, hD i, ← two_mul, h2, hu i h]
        simp only [← exp_add]
        ring_nf; rfl
    refine ⟨_, ⟨_, fun j k h => hf j k fun e => h (by simp [hz j k e]), key.2, key.1, rfl⟩, ?_⟩
    grw [← LinearMap.map_smul_of_tower, ← LinearMap.map_smul_of_tower, ← map_sub, ← map_sub, norm_resize_le, norm_resize_le, ← hC]
    refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => ?_
    simpa [exp_neg] using hg (B.out k.1) k.2

end PCurvatureTheory.Hull.Boxes
