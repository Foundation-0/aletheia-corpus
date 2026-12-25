import Conjectures.Green12Variance.Triple

/-!
# The skew cubic term
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ}

omit [AddCommGroup G] in
/-- Orthogonality of the two marginal projections of a mean-zero kernel. -/
lemma proj_bound [Nonempty G] (K : G → G → ℝ) (h0 : 𝔼 b, 𝔼 c, K b c = 0) :
    (𝔼 b, (𝔼 c, K b c) ^ 2) + (𝔼 c, (𝔼 b, K b c) ^ 2) ≤ 𝔼 b, 𝔼 c, K b c ^ 2 := by
  have hnn : 0 ≤ 𝔼 b, 𝔼 c, (K b c - (𝔼 c', K b c') - (𝔼 b', K b' c)) ^ 2 :=
    expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => sq_nonneg _))
  have pt : ∀ b c : G, (K b c - (𝔼 c', K b c') - (𝔼 b', K b' c)) ^ 2 =
      K b c ^ 2 + (𝔼 c', K b c') ^ 2 + (𝔼 b', K b' c) ^ 2
        - 2 * (K b c * (𝔼 c', K b c')) - 2 * (K b c * (𝔼 b', K b' c)) +
        2 * ((𝔼 c', K b c') * (𝔼 b', K b' c)) := by
    intro b c; ring
  simp only [pt] at hnn
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
    at hnn
  have hS : (𝔼 i : G, 𝔼 b' : G, K b' i) = 0 := by rw [expect_comm]; exact h0
  have T1 : (𝔼 i : G, 𝔼 i_1 : G, K i i_1 * 𝔼 c' : G, K i c') = 𝔼 i : G, (𝔼 c' : G, K i c') ^ 2 := by
    refine expect_congr rfl (fun i _ => ?_)
    rw [← expect_mul, sq]
  have T2 : (𝔼 i : G, 𝔼 i_1 : G, K i i_1 * 𝔼 b' : G, K b' i_1) =
      𝔼 i_1 : G, (𝔼 b' : G, K b' i_1) ^ 2 := by
    rw [expect_comm]
    refine expect_congr rfl (fun i _ => ?_)
    rw [← expect_mul, sq]
  rw [hS] at hnn
  simp only [mul_zero, add_zero, Fintype.expect_const] at hnn
  rw [T1, T2] at hnn
  linarith

/-- `K(b,c,u) = 𝔼_a H(a,b,c) (f(a+u) - 1)`. -/
noncomputable def Kk (f : G → ℝ) (b c u : G) : ℝ := 𝔼 a, Hk f a b c * (f (a + u) - 1)

lemma expect_Kk_thd (hf : 𝔼 t, f t = 1) (b u : G) : 𝔼 c, Kk f b c u = Jk f b u := by
  unfold Kk Jk
  rw [expect_comm]
  refine expect_congr rfl (fun a _ => ?_)
  rw [← expect_mul, expect_Hk_thd hf]

lemma expect_Kk_snd (hf : 𝔼 t, f t = 1) (c u : G) : 𝔼 b, Kk f b c u = Jk f c u := by
  unfold Kk Jk
  rw [expect_comm]
  refine expect_congr rfl (fun a _ => ?_)
  rw [← expect_mul, expect_Hk_snd hf]

lemma expect_Jk (hf : 𝔼 t, f t = 1) (u : G) : 𝔼 b, Jk f b u = 0 := by
  unfold Jk
  rw [expect_comm]
  have : ∀ a : G, 𝔼 b, gk f a b * (f (a + u) - 1) = 0 := by
    intro a
    rw [← expect_mul, expect_gk_snd hf, zero_mul]
  simp [this]

/-- For fixed `u`, the two marginal projections of `K(·,·,u)` are both `J(·,u)`. -/
lemma Kk_proj (hf : 𝔼 t, f t = 1) (u : G) :
    (𝔼 b, Jk f b u ^ 2) + (𝔼 c, Jk f c u ^ 2) ≤ 𝔼 b, 𝔼 c, Kk f b c u ^ 2 := by
  have h0 : 𝔼 b, 𝔼 c, Kk f b c u = 0 := by
    simp only [expect_Kk_thd hf]; exact expect_Jk hf u
  have := proj_bound (fun b c => Kk f b c u) h0
  simp only [expect_Kk_thd hf, expect_Kk_snd hf] at this
  exact this

lemma skew_eq (hf : 𝔼 t, f t = 1) :
    𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, Hk f a b c * Hk f b c d * gk f d a =
      𝔼 u, 𝔼 b, 𝔼 c, Kk f b c u ^ 2 := by
  have s1 : ∀ a b c d : G, Hk f a b c * Hk f b c d * gk f d a =
      𝔼 u, (Hk f a b c * (f (a + u) - 1)) * (Hk f b c d * (f (d + u) - 1)) := by
    intro a b c d
    rw [gk_eq_expect hf, mul_expect]
    exact expect_congr rfl (fun u _ => by ring)
  simp only [s1]
  have s2 : ∀ b c : G, (𝔼 a, 𝔼 d, 𝔼 u, (Hk f a b c * (f (a + u) - 1)) *
      (Hk f b c d * (f (d + u) - 1))) =
      𝔼 u, 𝔼 a, 𝔼 d, (Hk f a b c * (f (a + u) - 1)) * (Hk f b c d * (f (d + u) - 1)) := by
    intro b c
    exact ex3b (fun a d u => (Hk f a b c * (f (a + u) - 1)) * (Hk f b c d * (f (d + u) - 1)))
  rw [ex3 (fun a b c => 𝔼 d, 𝔼 u, (Hk f a b c * (f (a + u) - 1)) *
      (Hk f b c d * (f (d + u) - 1)))]
  simp only [s2]
  rw [ex3b (fun b c u => 𝔼 a, 𝔼 d, (Hk f a b c * (f (a + u) - 1)) *
      (Hk f b c d * (f (d + u) - 1)))]
  refine expect_congr rfl (fun u _ => expect_congr rfl (fun b _ => expect_congr rfl
    (fun c _ => ?_)))
  have s3 : ∀ a : G, 𝔼 d, (Hk f a b c * (f (a + u) - 1)) * (Hk f b c d * (f (d + u) - 1)) =
      (Hk f a b c * (f (a + u) - 1)) * Kk f b c u := by
    intro a
    rw [← mul_expect]
    congr 1
    unfold Kk
    exact expect_congr rfl (fun d _ => by rw [Hk_cyc (f := f) b c d])
  simp only [s3]
  rw [← expect_mul]
  unfold Kk
  ring

/-- The skew cubic term is at least `2 z`. -/
lemma triple_skew (hf : 𝔼 t, f t = 1) :
    2 * zz f ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, Hk f a b c * Hk f b c d * gk f d a := by
  rw [skew_eq hf]
  have h1 : ∀ u : G, (𝔼 b, Jk f b u ^ 2) + (𝔼 c, Jk f c u ^ 2) ≤ 𝔼 b, 𝔼 c, Kk f b c u ^ 2 :=
    Kk_proj hf
  have h2 : 𝔼 u, ((𝔼 b, Jk f b u ^ 2) + (𝔼 c, Jk f c u ^ 2)) ≤ 𝔼 u, 𝔼 b, 𝔼 c, Kk f b c u ^ 2 :=
    expect_le_expect (fun u _ => h1 u)
  rw [expect_add_distrib] at h2
  have h3 : 𝔼 u, 𝔼 b, Jk f b u ^ 2 = zz f := by
    unfold zz; exact expect_comm _ _ _
  rw [h3] at h2
  linarith

end Green12Variance
