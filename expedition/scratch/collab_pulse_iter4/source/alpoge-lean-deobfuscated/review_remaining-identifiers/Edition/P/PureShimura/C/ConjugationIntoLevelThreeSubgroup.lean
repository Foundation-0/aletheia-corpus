/- Reading edition
Shows that conjugating a deep congruence element by a bounded p-adic matrix lands in the
level-three subgroup, using monotonicity of width subgroups and a lower bound on the norm
of three.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework

set_option autoImplicit false

namespace PureShimura2.PadicLevelBounds
open Matrix

theorem matBound_mono4 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : RationalPeriodMap v r A) (hr : r ≤ r') : RationalPeriodMap v r' A := fun i j => (h i j).trans hr

theorem inv_pow_le_norm_three {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have hOneLeL10 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeL10)).trans h2

theorem width_mono {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    congruenceSubgroup3 L (padicVal l) r ≤ congruenceSubgroup3 L (padicVal l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨hMulInv, hInvMul⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, matBound_mono4 a2 h⟩, ⟨hMulInv, matBound_mono4 hInvMul h⟩⟩⟩

theorem conj_sub_one_bound {n l : ℕ} [Fact l.Prime] (m : ℕ) (r : ℝ) (k t : GL (Fin n) ℚ_[l])
    (hk : RationalPeriodMap (padicVal l) |r| (k.1 - 1)) (ht : Control (padicVal l) ((l : ℝ) ^ m) t) :
    RationalPeriodMap (padicVal l) ((l : ℝ) ^ m * |r| * (l : ℝ) ^ m) ((t⁻¹ * k * t).1 - 1) := by
  have e : (t⁻¹ * k * t).1 - 1 = (t⁻¹).1 * (k.1 - 1) * t.1 := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]
  rw [e]
  exact (ht.2.mul hk (by positivity) (abs_nonneg r)).mul ht.1 (by positivity) (by positivity)

theorem conj_mem_level_three {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m)
    (k t : GL (Fin n) ℚ_[l]) (hk : k ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (3 * m))⁻¹) (hTMem13 : t ∈ G L ℚ_[l])
    (ht : Control (padicVal l) ((l : ℝ) ^ m) t) : t⁻¹ * k * t ∈ ProductExpansionNormBounds L l := by
  have hLPos13 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLeL10 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have val : (l : ℝ) ^ m * |((l : ℝ) ^ (3 * m))⁻¹| * (l : ℝ) ^ m = ((l : ℝ) ^ m)⁻¹ := by
    rw [abs_of_nonneg (by positivity), show 3 * m = m + m + m by ring, pow_add, pow_add]
    have : (0 : ℝ) < (l : ℝ) ^ m := by positivity
    field_simp
  have base : ∀ k' ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (3 * m))⁻¹,
      RationalPeriodMap (padicVal l) 1 (t⁻¹ * k' * t).1 ∧ RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) := by
    intro k' hk'
    obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hk'
    obtain ⟨⟨_, a2⟩, _⟩ := (Submonoid.mem_units_iff _ _).1 hu
    have b := conj_sub_one_bound m _ k' t a2 ht
    rw [val] at b
    have b' : RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) :=
      matBound_mono4 b (by rw [abs_of_nonneg (norm_nonneg _)]; exact inv_pow_le_norm_three m h3)
    refine ⟨?_, b'⟩
    have : (t⁻¹ * k' * t).1 = 1 + ((t⁻¹ * k' * t).1 - 1) := by abel
    rw [this]
    exact RationalPeriodMap.add entryBound_one (matBound_mono4 b (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeL10)))
  have hkMemG : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hk).1
  refine Subgroup.mem_inf.2 ⟨(G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem ((G L ℚ_[l]).inv_mem hTMem13) hkMemG) hTMem13,
    (Submonoid.mem_units_iff _ _).2 ⟨base k hk, ?_⟩⟩
  rw [show (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t by group]
  exact base k⁻¹ ((congruenceSubgroup3 L (padicVal l) _).inv_mem hk)

theorem conjugation_bound_holds : uniformApprox := by
  intro n L l _ δ w t e m ht hb h3
  have hLPos13 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLeL10 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hTMem13 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 ht).1
  have hInvPowLe : ((l : ℝ) ^ (3 * m))⁻¹ ≤ ((l : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeL10 (by omega))
  have a3 : |((l : ℝ) ^ (3 * m))⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact hInvPowLe.trans (inv_pow_le_norm_three m h3)
  have a1 : |((l : ℝ) ^ m)⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_pow_le_norm_three m h3
  refine ⟨⟨le_rfl, width_mono L a3, width_mono L a1, hTMem13, hb⟩, ?_, ?_⟩
  · refine ⟨{(QuotientGroup.mk (1 : padicGL n l) : padicGL n l ⧸ ProductExpansionNormBounds L l)}, (Finset.card_singleton _).le, ?_, ?_⟩
    · intro k hk o ho
      rw [Finset.mem_singleton] at ho ⊢
      subst ho
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa using (ProductExpansionNormBounds L l).inv_mem (Subgroup.mem_inf.1 hk).1
    · intro k hk
      have c := conj_mem_level_three L m h3 k t hk hTMem13 hb
      refine ⟨t, ht, ?_, 1, (generatedGroup L ℚ_[l]).one_mem, by simpa using c⟩
      rw [Finset.mem_singleton, QuotientGroup.eq]
      simpa using (ProductExpansionNormBounds L l).inv_mem c
  · refine ⟨{1}, Finset.card_singleton _, ?_⟩
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    refine ⟨(congruenceSubgroup3 L (padicVal l) _).one_mem, ⟨1, (generatedGroup L ℚ_[l]).one_mem, by simp⟩, ?_⟩
    intro k' hk' _ _ _ _
    rw [Finset.mem_singleton] at hk'
    exact hk'.symm

end PureShimura2.PadicLevelBounds
