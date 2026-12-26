import Conjectures.Green12Spectral.Setting
import Conjectures.Green12Spectral.SVD

/-!
# Decomposition of the rung operator along the singular system
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (H : Host X Y)

theorem gh_col_zero (y : Y) : ∑ x, H.e x * H.gh x y = 0 := by
  have : ∀ x, H.e x * H.gh x y = H.f y * (H.e x ^ 2 * H.W x y - H.e x ^ 2) := by
    intro x; unfold gh; ring
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, H.he1]
  have := H.hcol y
  rw [this]; ring

theorem gh_row_zero (x : X) : ∑ y, H.gh x y * H.f y = 0 := by
  have : ∀ y, H.gh x y * H.f y = H.e x * (H.f y ^ 2 * H.W x y - H.f y ^ 2) := by
    intro y; unfold gh; ring
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, H.hf1]
  have := H.hrow x
  rw [this]; ring

variable (S : SVDData H.gh)

theorem ef_orth (k : Y) (hk : 0 < S.sig k) : ∑ x, H.e x * S.fv k x = 0 := by
  have h := S.bilin H.e (S.gv k)
  have h1 : ∑ x, ∑ y, H.e x * H.gh x y * S.gv k y = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have : ∀ x, H.e x * H.gh x y * S.gv k y = (H.e x * H.gh x y) * S.gv k y := fun x => rfl
    rw [← Finset.sum_mul, H.gh_col_zero y, zero_mul]
  rw [h1] at h
  rw [Finset.sum_eq_single k] at h
  · have h2 : ∑ y, S.gv k y * S.gv k y = 1 := by simpa using S.gv_orth k k
    rw [h2] at h
    have h3 : S.sig k * ∑ x, S.fv k x * H.e x = 0 := by linarith
    have h4 : ∑ x, S.fv k x * H.e x = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hk.ne'
      · exact h
    simpa [mul_comm] using h4
  · intro l _ hl
    have : ∑ y, S.gv l y * S.gv k y = 0 := by simpa [hl] using S.gv_orth l k
    rw [this]; ring
  · simp

theorem ff_orth (k : Y) (hk : 0 < S.sig k) : ∑ y, H.f y * S.gv k y = 0 := by
  have h := S.bilin (S.fv k) H.f
  have h1 : ∑ x, ∑ y, S.fv k x * H.gh x y * H.f y = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have : ∀ y, S.fv k x * H.gh x y * H.f y = S.fv k x * (H.gh x y * H.f y) := fun y => by ring
    simp_rw [this]
    rw [← Finset.mul_sum, H.gh_row_zero x, mul_zero]
  rw [h1] at h
  rw [Finset.sum_eq_single k] at h
  · have h2 : ∑ x, S.fv k x * S.fv k x = 1 := by simpa [hk] using S.fv_orth k k
    rw [h2] at h
    have h3 : S.sig k * ∑ y, S.gv k y * H.f y = 0 := by linarith
    have h4 : ∑ y, S.gv k y * H.f y = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hk.ne'
      · exact h
    simpa [mul_comm] using h4
  · intro l _ hl
    have : ∑ x, S.fv l x * S.fv k x = 0 := by simpa [hl] using S.fv_orth l k
    rw [this]; ring
  · simp

/-- The vector `(a,b) ↦ r(a,b) f_k(a) f(b)`. -/
noncomputable def Fk (k : Y) (p : X × Y) : ℝ := H.r p * S.fv k p.1 * H.f p.2

/-- The vector `(a,b) ↦ r(a,b) e(a) g_k(b)`. -/
noncomputable def Jk (k : Y) (p : X × Y) : ℝ := H.r p * H.e p.1 * S.gv k p.2

theorem sum_FF (k l : Y) :
    ∑ p : X × Y, H.Fk S k p * H.Fk S l p = if k = l ∧ 0 < S.sig k then 1 else 0 := by
  rw [← S.fv_orth k l, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h1 : ∀ b, H.Fk S k (a, b) * H.Fk S l (a, b) =
      (S.fv k a * S.fv l a) * (H.f b ^ 2 * H.W a b) := by
    intro b
    have := H.r_sq (a, b)
    simp only [Fk]
    calc H.r (a, b) * S.fv k a * H.f b * (H.r (a, b) * S.fv l a * H.f b)
        = (H.r (a, b) * H.r (a, b)) * (S.fv k a * S.fv l a) * H.f b ^ 2 := by ring
      _ = _ := by rw [this]; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, H.hrow a, mul_one]

theorem sum_JJ (k l : Y) :
    ∑ p : X × Y, H.Jk S k p * H.Jk S l p = if k = l then 1 else 0 := by
  rw [← S.gv_orth k l, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have h1 : ∀ a, H.Jk S k (a, b) * H.Jk S l (a, b) =
      (S.gv k b * S.gv l b) * (H.e a ^ 2 * H.W a b) := by
    intro a
    have := H.r_sq (a, b)
    simp only [Jk]
    calc H.r (a, b) * H.e a * S.gv k b * (H.r (a, b) * H.e a * S.gv l b)
        = (H.r (a, b) * H.r (a, b)) * (S.gv k b * S.gv l b) * H.e a ^ 2 := by ring
      _ = _ := by rw [this]; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, H.hcol b, mul_one]

theorem fv_zero (k : Y) (hk : ¬ 0 < S.sig k) (x : X) : S.fv k x = 0 := by
  have h : ∑ x, S.fv k x * S.fv k x = 0 := by simpa [hk] using S.fv_orth k k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (S.fv k x))).mp h x
    (Finset.mem_univ x)
  exact mul_self_eq_zero.mp this

theorem sum_FJ (k l : Y) :
    ∑ p : X × Y, H.Fk S k p * H.Jk S l p =
      if k = l ∧ 0 < S.sig k then S.sig k else 0 := by
  by_cases hk : 0 < S.sig k
  · have h1 : ∀ p : X × Y, H.Fk S k p * H.Jk S l p =
        S.fv k p.1 * H.gh p.1 p.2 * S.gv l p.2 + (H.e p.1 * S.fv k p.1) * (H.f p.2 * S.gv l p.2) := by
      intro p
      have := H.r_sq p
      simp only [Fk, Jk, gh]
      calc H.r p * S.fv k p.1 * H.f p.2 * (H.r p * H.e p.1 * S.gv l p.2)
          = (H.r p * H.r p) * (H.e p.1 * H.f p.2 * S.fv k p.1 * S.gv l p.2) := by ring
        _ = _ := by rw [this]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h2 : ∑ a, ∑ b, (H.e (a, b).1 * S.fv k (a, b).1) * (H.f (a, b).2 * S.gv l (a, b).2) = 0 := by
      simp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, H.ef_orth S k hk, zero_mul]
    rw [h2, add_zero]
    have h3 := S.bilin (S.fv k) (S.gv l)
    simp only
    rw [h3]
    rw [Finset.sum_eq_single k]
    · by_cases hkl : k = l
      · subst hkl
        have e1 : ∑ x, S.fv k x * S.fv k x = 1 := by simpa [hk] using S.fv_orth k k
        have e2 : ∑ y, S.gv k y * S.gv k y = 1 := by simpa using S.gv_orth k k
        simp [e1, e2, hk]
      · have e2 : ∑ y, S.gv k y * S.gv l y = 0 := by simpa [hkl] using S.gv_orth k l
        simp [e2, hkl]
    · intro m _ hm
      have e1 : ∑ x, S.fv m x * S.fv k x = 0 := by simpa [hm] using S.fv_orth m k
      rw [e1]; simp
    · simp
  · have h0 : ∀ p : X × Y, H.Fk S k p = 0 := by
      intro p; simp [Fk, H.fv_zero S k hk]
    have hh : ¬ (k = l ∧ 0 < S.sig k) := fun h => hk h.2
    simp [h0, hh]

theorem Tt_decomp (p q : X × Y) :
    H.Tt p q = H.Ss p q + ∑ k, S.sig k * (H.Jk S k p * H.Fk S k q + H.Fk S k p * H.Jk S k q)
      + H.rho p * H.rho q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have e1 : ∑ k, S.sig k * (H.Jk S k (a, b) * H.Fk S k (c, d)) =
      H.r (a, b) * H.r (c, d) * (H.e a * H.f d) * H.gh c b := by
    rw [S.rep c b, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Jk, Fk]; ring
  have e2 : ∑ k, S.sig k * (H.Fk S k (a, b) * H.Jk S k (c, d)) =
      H.r (a, b) * H.r (c, d) * (H.e c * H.f b) * H.gh a d := by
    rw [S.rep a d, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Jk, Fk]; ring
  have e3 : ∀ k, S.sig k * (H.Jk S k (a, b) * H.Fk S k (c, d) + H.Fk S k (a, b) * H.Jk S k (c, d))
      = S.sig k * (H.Jk S k (a, b) * H.Fk S k (c, d)) +
        S.sig k * (H.Fk S k (a, b) * H.Jk S k (c, d)) := fun k => by ring
  simp_rw [e3]
  rw [Finset.sum_add_distrib, e1, e2]
  simp only [Tt, Ss, rho, wh_eq]
  ring

/-- A quadratic form `∑ φ_p M(p,q) φ_q`. -/
noncomputable def quad (M : X × Y → X × Y → ℝ) (φ : X × Y → ℝ) : ℝ :=
  ∑ p, ∑ q, φ p * M p q * φ q

theorem quad_rank_sum (c : Y → ℝ) (A B : Y → X × Y → ℝ) (φ : X × Y → ℝ) :
    quad (fun p q => ∑ k, c k * (A k p * B k q)) φ =
      ∑ k, c k * ((∑ p, A k p * φ p) * (∑ q, B k q * φ q)) := by
  unfold quad
  have h1 : ∀ p q, φ p * (∑ k, c k * (A k p * B k q)) * φ q =
      ∑ k, c k * ((A k p * φ p) * (B k q * φ q)) := by
    intro p q
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp_rw [h1]
  calc ∑ p, ∑ q, ∑ k, c k * ((A k p * φ p) * (B k q * φ q))
      = ∑ p, ∑ k, ∑ q, c k * ((A k p * φ p) * (B k q * φ q)) :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ k, ∑ p, ∑ q, c k * ((A k p * φ p) * (B k q * φ q)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun k _ => sum_sum_mul _ _ _)

theorem quad_add (M N : X × Y → X × Y → ℝ) (φ : X × Y → ℝ) :
    quad (fun p q => M p q + N p q) φ = quad M φ + quad N φ := by
  unfold quad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)

theorem quad_rho (φ : X × Y → ℝ) :
    quad (fun p q => H.rho p * H.rho q) φ = (∑ p, H.rho p * φ p) ^ 2 := by
  unfold quad
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))

/-- Inner product on the rung space. -/
noncomputable def ip (u φ : X × Y → ℝ) : ℝ := ∑ p, u p * φ p

theorem QT_decomp (φ : X × Y → ℝ) :
    quad H.Tt φ = quad H.Ss φ +
      (∑ k, S.sig k * (ip (H.Jk S k) φ * ip (H.Fk S k) φ) +
        ∑ k, S.sig k * (ip (H.Fk S k) φ * ip (H.Jk S k) φ)) + (ip H.rho φ) ^ 2 := by
  have hker : H.Tt = fun p q => (H.Ss p q + ((∑ k, S.sig k * (H.Jk S k p * H.Fk S k q)) +
      ∑ k, S.sig k * (H.Fk S k p * H.Jk S k q))) + H.rho p * H.rho q := by
    funext p q
    rw [H.Tt_decomp S p q, ← Finset.sum_add_distrib]
    simp_rw [mul_add]
  rw [hker, quad_add, quad_add, quad_add,
    quad_rank_sum (fun k => S.sig k) (fun k p => H.Jk S k p) (fun k q => H.Fk S k q) φ,
    quad_rank_sum (fun k => S.sig k) (fun k p => H.Fk S k p) (fun k q => H.Jk S k q) φ,
    quad_rho]
  unfold ip
  ring

/-- The nonnegative error form `B`. -/
noncomputable def QB (φ : X × Y → ℝ) : ℝ :=
  ∑ k, (S.sig k / 2) * (ip (H.Fk S k) φ - ip (H.Jk S k) φ) ^ 2

theorem QT_ge (φ : X × Y → ℝ) : quad H.Ss φ - H.QB S φ ≤ quad H.Tt φ := by
  rw [QT_decomp H S φ]
  unfold QB
  have h1 : ∑ k, S.sig k * (ip (H.Jk S k) φ * ip (H.Fk S k) φ) +
      ∑ k, S.sig k * (ip (H.Fk S k) φ * ip (H.Jk S k) φ) +
      ∑ k, (S.sig k / 2) * (ip (H.Fk S k) φ - ip (H.Jk S k) φ) ^ 2 =
      ∑ k, (S.sig k / 2) * (ip (H.Fk S k) φ + ip (H.Jk S k) φ) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have h2 : 0 ≤ ∑ k, (S.sig k / 2) * (ip (H.Fk S k) φ + ip (H.Jk S k) φ) ^ 2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (by linarith [S.sig_nonneg k]) (sq_nonneg _))
  nlinarith [sq_nonneg (ip H.rho φ)]

theorem QB_nonneg (φ : X × Y → ℝ) : 0 ≤ H.QB S φ :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (by linarith [S.sig_nonneg k]) (sq_nonneg _))

/-- The orthogonal vectors defining `B`. -/
noncomputable def Uk (k : Y) (p : X × Y) : ℝ := H.Fk S k p - H.Jk S k p

theorem sum_UU (k l : Y) (hk : 0 < S.sig k) (hl : 0 < S.sig l) :
    ∑ p, H.Uk S k p * H.Uk S l p = if k = l then 2 - 2 * S.sig k else 0 := by
  have h1 : ∀ p, H.Uk S k p * H.Uk S l p = H.Fk S k p * H.Fk S l p - H.Fk S k p * H.Jk S l p
      - H.Fk S l p * H.Jk S k p + H.Jk S k p * H.Jk S l p := by
    intro p; simp only [Uk]; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, H.sum_FF S,
    H.sum_FJ S, H.sum_FJ S, H.sum_JJ S]
  by_cases hkl : k = l
  · subst hkl; simp [hk]; ring
  · simp [hkl, Ne.symm hkl]

theorem QB_eq (φ : X × Y → ℝ) :
    H.QB S φ = ∑ k ∈ Finset.univ.filter (fun k => 0 < S.sig k),
      (S.sig k / 2) * (∑ p, H.Uk S k p * φ p) ^ 2 := by
  unfold QB
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with hk
  · have : ip (H.Fk S k) φ - ip (H.Jk S k) φ = ∑ p, H.Uk S k p * φ p := by
      unfold ip Uk
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [this]
  · have : S.sig k = 0 := le_antisymm (not_lt.mp hk) (S.sig_nonneg k)
    simp [this]

end Host

end Green12Spectral
