import Conjectures.Green12Spectral.Eig
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Singular value decomposition of a real matrix, in elementary form
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

/-- An orthonormal singular system for `g`: right vectors `gv k` form an orthonormal basis, the
left vectors `fv k` are orthonormal for `sig k > 0` and vanish otherwise. -/
structure SVDData {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (g : X → Y → ℝ) where
  sig : Y → ℝ
  fv : Y → X → ℝ
  gv : Y → Y → ℝ
  sig_nonneg : ∀ k, 0 ≤ sig k
  gv_orth : ∀ k l, ∑ y, gv k y * gv l y = if k = l then 1 else 0
  fv_orth : ∀ k l, ∑ x, fv k x * fv l x = if k = l ∧ 0 < sig k then 1 else 0
  rep : ∀ x y, g x y = ∑ k, sig k * fv k x * gv k y

section existence

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem exists_svd (g : X → Y → ℝ) : Nonempty (SVDData g) := by
  obtain ⟨lam, w, horth, heig⟩ := exists_eig (fun y y' : Y => ∑ x, g x y * g x y')
    (fun a b => Finset.sum_congr rfl (fun x _ => mul_comm _ _))
  set v : Y → X → ℝ := fun k x => ∑ y, g x y * w k y with hv
  have hvv : ∀ k l, ∑ x, v k x * v l x = lam l * (if k = l then 1 else 0) := by
    intro k l
    have h1 : ∀ x, v k x * v l x = ∑ y, ∑ y', g x y * w k y * (g x y' * w l y') := by
      intro x
      simp only [hv]
      rw [Finset.sum_mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ y, ∑ x, ∑ y', g x y * w k y * (g x y' * w l y') =
        w k y * (lam l * w l y) := by
      intro y
      rw [← heig l y, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    simp_rw [h2]
    have h3 : ∀ y, w k y * (lam l * w l y) = lam l * (w k y * w l y) := fun y => by ring
    simp_rw [h3]
    rw [← Finset.mul_sum, horth k l]
  have hlam : ∀ k, 0 ≤ lam k := by
    intro k
    have := hvv k k
    simp only [ite_true, mul_one] at this
    rw [← this]
    exact Finset.sum_nonneg (fun x _ => mul_self_nonneg _)
  set sg : Y → ℝ := fun k => Real.sqrt (lam k) with hsg
  have hsg2 : ∀ k, sg k * sg k = lam k := fun k => Real.mul_self_sqrt (hlam k)
  have hsg0 : ∀ k, 0 ≤ sg k := fun k => Real.sqrt_nonneg _
  have hvz : ∀ k, sg k = 0 → ∀ x, v k x = 0 := by
    intro k hk x
    have h := hvv k k
    simp only [ite_true, mul_one] at h
    have : lam k = 0 := by rw [← hsg2 k, hk]; ring
    rw [this] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (v k x))).mp h x
      (Finset.mem_univ x)
    exact mul_self_eq_zero.mp this
  set fvv : Y → X → ℝ := fun k x => if 0 < sg k then v k x / sg k else 0 with hfv
  have hvf : ∀ k x, v k x = sg k * fvv k x := by
    intro k x
    simp only [hfv]
    split_ifs with h
    · field_simp
    · have : sg k = 0 := le_antisymm (not_lt.mp h) (hsg0 k)
      rw [this, hvz k this x]; ring
  refine ⟨⟨sg, fvv, w, hsg0, horth, ?_, ?_⟩⟩
  · intro k l
    by_cases hk : 0 < sg k
    · by_cases hl : 0 < sg l
      · have : ∑ x, fvv k x * fvv l x = (∑ x, v k x * v l x) / (sg k * sg l) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp only [hfv, hk, hl, ite_true]
          field_simp
        rw [this, hvv k l]
        by_cases hkl : k = l
        · subst hkl
          simp only [ite_true, mul_one, hk, and_self]
          rw [← hsg2 k]
          field_simp
        · simp [hkl]
      · have : ∀ x, fvv l x = 0 := by intro x; simp [hfv, hl]
        have hne : ¬ (k = l ∧ 0 < sg k) := fun ⟨h1, h2⟩ => hl (h1 ▸ h2)
        simp [this, hne]
    · have : ∀ x, fvv k x = 0 := by intro x; simp [hfv, hk]
      simp [this, hk]
  · intro x y
    have hc := eig_complete w horth
    calc g x y = ∑ y', g x y' * (if y' = y then 1 else 0) := by simp
      _ = ∑ y', g x y' * ∑ k, w k y' * w k y := by
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          rw [hc y' y]
      _ = ∑ k, v k x * w k y := by
          simp only [hv, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun y' _ => by ring))
      _ = ∑ k, sg k * fvv k x * w k y := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hvf k x]

end existence

section facts

theorem sum_sum_mul {X Y : Type*} [Fintype X] [Fintype Y] (c : ℝ) (a : X → ℝ) (b : Y → ℝ) :
    ∑ x, ∑ y, c * (a x * b y) = c * ((∑ x, a x) * ∑ y, b y) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {g : X → Y → ℝ} (S : SVDData g)

theorem SVDData.bilin (φ : X → ℝ) (ψ : Y → ℝ) :
    ∑ x, ∑ y, φ x * g x y * ψ y =
      ∑ k, S.sig k * ((∑ x, S.fv k x * φ x) * (∑ y, S.gv k y * ψ y)) := by
  have h1 : ∀ x y, φ x * g x y * ψ y = ∑ k, S.sig k * ((S.fv k x * φ x) * (S.gv k y * ψ y)) := by
    intro x y
    rw [S.rep x y, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp_rw [h1]
  calc ∑ x, ∑ y, ∑ k, S.sig k * ((S.fv k x * φ x) * (S.gv k y * ψ y))
      = ∑ x, ∑ k, ∑ y, S.sig k * ((S.fv k x * φ x) * (S.gv k y * ψ y)) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ k, ∑ x, ∑ y, S.sig k * ((S.fv k x * φ x) * (S.gv k y * ψ y)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun k _ => sum_sum_mul _ _ _)

theorem SVDData.bilin_self (k : Y) (hk : 0 < S.sig k) :
    ∑ x, ∑ y, S.fv k x * g x y * S.gv k y = S.sig k := by
  rw [S.bilin]
  have h1 : ∀ l, (∑ x, S.fv l x * S.fv k x) = if l = k ∧ 0 < S.sig l then 1 else 0 :=
    fun l => S.fv_orth l k
  have h2 : ∀ l, (∑ y, S.gv l y * S.gv k y) = if l = k then 1 else 0 := fun l => S.gv_orth l k
  rw [Finset.sum_eq_single k]
  · rw [h1 k, h2 k]; simp [hk]
  · intro l _ hl
    rw [h2 l]; simp [hl]
  · simp

theorem SVDData.sig_le {s : ℝ} (hs : 0 ≤ s)
    (hop : ∀ (φ : X → ℝ) (ψ : Y → ℝ),
      (∑ x, ∑ y, φ x * g x y * ψ y) ^ 2 ≤ s ^ 2 * ((∑ x, φ x ^ 2) * ∑ y, ψ y ^ 2))
    (k : Y) : S.sig k ≤ s := by
  by_cases hk : 0 < S.sig k
  · have h := hop (S.fv k) (S.gv k)
    rw [S.bilin_self k hk] at h
    have h1 : ∑ x, S.fv k x ^ 2 = 1 := by
      have := S.fv_orth k k
      simp only [hk, and_self, ite_true] at this
      simpa [sq] using this
    have h2 : ∑ y, S.gv k y ^ 2 = 1 := by
      have := S.gv_orth k k
      simpa [sq] using this
    rw [h1, h2] at h
    nlinarith [S.sig_nonneg k]
  · have := S.sig_nonneg k
    have : S.sig k = 0 := le_antisymm (not_lt.mp hk) this
    rw [this]; exact hs

theorem SVDData.gram (y y' : Y) :
    ∑ x, g x y * g x y' = ∑ k, S.sig k ^ 2 * (S.gv k y * S.gv k y') := by
  have h1 : ∀ x, g x y * g x y' = ∑ k, ∑ l, S.sig k * S.sig l *
      ((S.fv k x * S.fv l x) * (S.gv k y * S.gv l y')) := by
    intro x
    rw [S.rep x y, S.rep x y', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  have h2 : ∀ l, ∑ x, S.sig k * S.sig l * ((S.fv k x * S.fv l x) * (S.gv k y * S.gv l y')) =
      S.sig k * S.sig l * ((if k = l ∧ 0 < S.sig k then 1 else 0) * (S.gv k y * S.gv l y')) := by
    intro l
    rw [← S.fv_orth k l, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [h2]
  rw [Finset.sum_eq_single k]
  · by_cases hk : 0 < S.sig k
    · have hh : (k = k ∧ 0 < S.sig k) := ⟨rfl, hk⟩
      simp only [hh, and_self, ite_true]
      ring
    · have : S.sig k = 0 := le_antisymm (not_lt.mp hk) (S.sig_nonneg k)
      simp [this]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

theorem SVDData.orth_sq (c : Y → ℝ) :
    ∑ y, (∑ k, c k * S.gv k y) ^ 2 = ∑ k, c k ^ 2 := by
  have h1 : ∀ y, (∑ k, c k * S.gv k y) ^ 2 = ∑ k, ∑ l, c k * c l * (S.gv k y * S.gv l y) := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  have h2 : ∀ l, ∑ y, c k * c l * (S.gv k y * S.gv l y) = c k * c l * (if k = l then 1 else 0) := by
    intro l
    rw [← S.gv_orth k l, Finset.mul_sum]
  simp_rw [h2]
  simp [sq]

theorem SVDData.sum_gram_sq :
    ∑ y, ∑ y', (∑ x, g x y * g x y') ^ 2 = ∑ k, S.sig k ^ 4 := by
  simp_rw [S.gram]
  have h1 : ∀ y, ∑ y', (∑ k, S.sig k ^ 2 * (S.gv k y * S.gv k y')) ^ 2 =
      ∑ k, (S.sig k ^ 2 * S.gv k y) ^ 2 := by
    intro y
    have := S.orth_sq (fun k => S.sig k ^ 2 * S.gv k y)
    rw [← this]
    refine Finset.sum_congr rfl (fun y' _ => ?_)
    refine congrArg (· ^ 2) (Finset.sum_congr rfl (fun k _ => by ring))
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have : ∑ y, (S.sig k ^ 2 * S.gv k y) ^ 2 = S.sig k ^ 4 * ∑ y, S.gv k y * S.gv k y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [this, S.gv_orth k k]
  simp

end facts

end Green12Spectral
