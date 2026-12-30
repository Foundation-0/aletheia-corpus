import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.Gram
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

variable {A : Arith} {d : Degree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma gram_symm (κ : ℝ) (x y : σ × Fin n) : gram σ n κ x y = gram σ n κ y x := by
  unfold gram
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma gam_symm (S : Lev d n) (a b : σ × Fin n → ℝ) : Gam S a b = Gam S b a := by
  unfold Gam
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [gram_symm]; ring

lemma gam_sub (S : Lev d n) (a b : σ × Fin n → ℝ) :
    Gam S (fun x => a x - b x) (fun x => a x - b x) = Gam S a a + Gam S b b - 2 * Gam S a b := by
  have h : Gam S (fun x => a x - b x) (fun x => a x - b x) = Gam S a a - Gam S a b - Gam S b a + Gam S b b := by
    simp only [Gam, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, gam_symm S b a]; ring

lemma inner_self_eq_norm_sq₂ {X : Type*} [MetricSpace X] [HCone X] (x : X) : HCone.ip x x = HCone.nrm x ^ 2 := by
  unfold HCone.ip; rw [dist_self]; ring

theorem distZeta : DistZeta := by
  intro A d n S σ _ _ P E a b hP hU
  have hZ := S.isZeta P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      HCone.ip (S.ζ P E u) (S.ζ P E v) = Gam S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => hZ.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      HCone.nrm (S.ζ P E u) ^ 2 = Gam S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, inner_self_eq_norm_sq₂]
  have hs := gam_sub S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = Gam S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold HCone.ip; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold gd; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold gd
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold HCone.nrm; exact dist_nonneg)]

lemma row (S : Lev d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) = n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma gam_le (S : Lev d n) (c : σ × Fin n → ℝ) :
    Gam S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.κ_nonneg
  have step : Gam S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold Gam
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold gram
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgle : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ := mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgle hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem gramDist_le : GramDistanceLe := by
  intro A d n S σ _ _ a b
  have key := gam_le S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.κ_nonneg; positivity
  unfold gd
  by_cases h0 : 0 ≤ Gam S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem distZeta_of : DistZeta_of := fun _ _ => distZeta
theorem gramDistanceLeOf_holds : GramDistanceLeOf := fun _ _ => gramDist_le

end AbcNumberFields.E.Rep.RepresentativeProofs.Gram
