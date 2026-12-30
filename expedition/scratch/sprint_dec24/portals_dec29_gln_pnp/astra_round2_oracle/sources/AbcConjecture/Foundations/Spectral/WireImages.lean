module

public import AbcConjecture.Foundations.Statement.RingIdentity
public import AbcConjecture.Foundations.Spectral.Array
public import AbcConjecture.Foundations.Spectral.RotatedGrid
public import AbcConjecture.Foundations.Spectral.Preorder
import AbcConjecture.Foundations.Spectral.WireImages.Block
import AbcConjecture.Foundations.Spectral.WireImages.SingleSite
import AbcConjecture.Foundations.Spectral.WireImages.Grid

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace SpectralArray

def Short (u J : ℕ) (D : (Leg → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (Leg → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    Res (R j) (wireSystem sideLeg fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem exists_block (h : ¬ NoRingIdentity) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (Leg → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧ (J : ℝ) ≤ 2 ^ (δ * u) ∧
      Short u J (L 0) ∧ Split L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  have hev : ∀ᶠ u : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * u) ∧ RingIdentity u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u)) := by
    by_contra hc
    refine h (NoRingIdentityHalf.weaken ⟨δ, C₀ + 5, hδ.1, (not_eventually.1 hc).mono fun u hu J hJ hI => ?_⟩)
    exact hu ⟨J, hJ, hI⟩
  filter_upwards [hev, eventually_ge_atTop 2]
  rintro u ⟨J, hJ, hI⟩ hu
  have hJ' : (J : ℝ) ≤ 2 ^ u := by
    rw [← Real.rpow_natCast]
    exact hJ.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := split_of_identity hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | hJ0
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le, IsWireImage.zero.res⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, hJ0, hJ, ⟨_, hL, fun j => ⟨_, (t j).hp, (Res.smul _ _).trans (ringSum_intRestriction_wireSystem (t j)).res⟩⟩, hsplit⟩

private theorem intRestriction_smul_of_dvd {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (Leg → Q) → ℚ) :
    IsIntegerRestriction ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using IsIntegerRestriction.smul_int c ((a : ℚ) • T)

theorem lanes_wire_image_bound {u J : ℕ} (hJ : 0 < J) (L : Fin 3 → (Leg → Fin (2 ^ u)) → ℚ) (hL : Short u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (Leg → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        lanes L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ IsBoundedDenomRestriction (H ^ k) (R P) (wireSystem sideLeg fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).exists_ratRestriction_of_restriction.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => exists_integral_smul (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have hq0 : 0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq0
  have hL' : ∀ c, Integral (((q : ℚ) • L) c) := fun c =>
    (intRestriction_smul_of_dvd ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).integral (hint c)
  have hR' : ∀ j, IsWireImage sideLeg (((q : ℚ) • R) j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e := fun j =>
    (intRestriction_smul_of_dvd ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(part L R c o z : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then named L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q ^ k, pow_pos hq0 k, ?_, ?_⟩, ?_, sum_log_le hJ hτ P⟩⟩⟩
  · rw [lanes_eq_sum_namedPart hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have : ∑ i, (ν i).elim 0 p ≤ u * k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩ : Fin (u * k + 1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [namedPart_smul, smul_sum] using wired_sum_namedPart (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((sum_abs_namedPart_le τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp

theorem array_ratRestriction_wireSystem {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R : Site g → (Leg → Q) → ℚ) (sz : Site g → Fin 4 → ℕ) (hsz : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, IsBoundedDenomRestriction H (R s) (wireSystem sideLeg fun i => Fin (sz s i))) (π : Joint g → Λ) (hm : End g → Λ) :
    IsBoundedDenomRestriction (H ^ g ^ 2) (push hm (arr R))
      (wireSystem (E := Site g × Fin 4 ⊕ End g)
        (Sum.elim (fun w b => π (arm w.1 (sideLeg w.2 b))) fun e b => cond b (hm e) (π (port e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq hqH hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => hqH s).trans_eq (by simp)
  · have := array_intRestriction_wireSystem sideLeg _ sz hsz hR π hm
    rw [array_smul] at this
    rw [Nat.cast_prod]
    exact this

end SpectralArray

end AbcFoundations
