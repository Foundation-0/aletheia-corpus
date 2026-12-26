/- Reading edition
Proves that summing characters induced from all powers of a linear subgroup character
yields the character induced from the trivial character of its kernel.
-/

module

public import P.Zeta.I.InducedCharacterStatements
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


theorem sum_induced_powers_eq_induced_ker : inducedPowerSum := by
  intro G _ _ H ψ g
  set n := orderOf ψ with hn
  have hfin : ψ ^ Fintype.card H = 1 := MonoidHom.ext fun h => by
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one, map_one, MonoidHom.one_apply]
  have hnpos : 0 < n :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hfin⟩)
  have hPsiPowApply : ∀ (j : ℕ) (h : H), ((ψ ^ j) h : ℂ) = (ψ h : ℂ) ^ j := fun j h => by
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  have hPsiPowNEqOne : ∀ h : H, (ψ h : ℂ) ^ n = 1 := fun h => by
    rw [← hPsiPowApply, hn, pow_orderOf_eq_one, MonoidHom.one_apply, Units.val_one]
  have hPsiGeomSum : ∀ h : H,
      ∑ j ∈ Finset.range n, (ψ h : ℂ) ^ j = if ψ h = 1 then (n : ℂ) else 0 := by
    intro h
    split_ifs with h1
    · simp [h1]
    · have hCharNeOne : (ψ h : ℂ) ≠ 1 := fun e => h1 (Units.ext e)
      rw [geom_sum_eq hCharNeOne, hPsiPowNEqOne h, sub_self, zero_div]
  have hCharacterSum : ∀ χ : H →* ℂˣ,
      ∑ h : H, (χ h : ℂ) = if χ = 1 then (Nat.card H : ℂ) else 0 := by
    intro χ
    split_ifs with h1
    · subst h1
      simp [Nat.card_eq_fintype_card]
    · have hCharNeOne : (Units.coeHom ℂ).comp χ ≠ 1 := by
        intro h
        apply h1
        ext a
        have := congrArg (fun f => f a) h
        simpa using this
      simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) hCharNeOne
  have hKerCardEqFilter : Nat.card ψ.ker = (Finset.univ.filter fun h : H => ψ h = 1).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun h => MonoidHom.mem_ker)
  have hNMulKerCard : (n : ℂ) * Nat.card ψ.ker = Nat.card H := by
    have e1 : ∑ h : H, ∑ j ∈ Finset.range n, (ψ h : ℂ) ^ j = n * Nat.card ψ.ker := by
      simp_rw [hPsiGeomSum]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm, hKerCardEqFilter]
    have e2 : ∑ h : H, ∑ j ∈ Finset.range n, (ψ h : ℂ) ^ j = Nat.card H := by
      rw [Finset.sum_comm]
      simp_rw [← hPsiPowApply, hCharacterSum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        rw [if_neg]
        exact pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj)
      · intro h0
        exact absurd (Finset.mem_range.mpr hnpos) h0
    rw [← e1, e2]
  have hK : Nat.card (ψ.ker.map H.subtype) = Nat.card ψ.ker :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hMemMappedKer : ∀ y : G, y ∈ ψ.ker.map H.subtype ↔ ∃ hy : y ∈ H, ψ ⟨y, hy⟩ = 1 := by
    intro y
    simp [Subgroup.mem_map, MonoidHom.mem_ker]
  have hNCastNeZero : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hKerCardNeZero : (Nat.card ψ.ker : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hConjPowSum : ∀ x : G, (∑ j ∈ Finset.range n,
      if hy : x⁻¹ * g * x ∈ H then ((ψ ^ j) ⟨x⁻¹ * g * x, hy⟩ : ℂ) else 0) =
      n * if x⁻¹ * g * x ∈ ψ.ker.map H.subtype then 1 else 0 := by
    intro x
    by_cases hy : x⁻¹ * g * x ∈ H
    · simp only [dif_pos hy, hPsiPowApply, hPsiGeomSum]
      by_cases h1 : ψ ⟨x⁻¹ * g * x, hy⟩ = 1
      · rw [if_pos h1, if_pos ((hMemMappedKer _).mpr ⟨hy, h1⟩), mul_one]
      · rw [if_neg h1, if_neg (fun hm => h1 (by
          obtain ⟨hy', h'⟩ := (hMemMappedKer _).mp hm
          exact h')), mul_zero]
    · rw [if_neg (fun hm => hy ((hMemMappedKer _).mp hm).1), mul_zero]
      exact Finset.sum_eq_zero fun j _ => dif_neg hy
  simp only [inducedCharacter, inducedFunction2, MonoidHom.one_apply, Units.val_one, dite_eq_ite]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hConjPowSum]
  rw [← Finset.mul_sum, hK, ← hNMulKerCard, mul_inv, mul_comm (n : ℂ)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ hNCastNeZero]

end ZetaTheory
