/- Reading edition
Derives a germ-type conclusion from the core foundations, working over an algebraically
closed field with a coordinate weight and a nonarchimedean absolute value, using algebraic
closedness and algebraicity instances.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.N.NonarchimedeanDerivationAdjunction
set_option autoImplicit false

open IntermediateField Set UniformBounds2
namespace ProjectiveVarieties2.K

open UltrametricSumsAndDerivations in
theorem germ_of_core_foundations : ImportedAssumptions → Germ := by
  intro o k E L _ _ _ _ _ _ _ _ cl n μ O u i v fg coordWeight un hValAux val
  have := cl.isAlgClosed
  have := cl.isAlgebraic
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨D, hDSpec, -⟩ := (o.left_supplement_of_base k E fg (Fin n) u coordWeight.1).1
  choose D' hD using fun j => ((o.latticeInput k L).2.2 E).1 (D j)
  obtain ⟨⟨-, hValCondAlg⟩, hSecondProp, -⟩ := o.dvr_of_transcendence_center k E fg (Fin n) O u i coordWeight
  obtain ⟨m, t, d, m0, tm, c1, c2⟩ := exists_ceilDiv_parameters μ
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E L (u i)) m0
  have le : ∀ a, v (algebraMap E L a) ≤ 1 ↔ a ∈ O := fun a => by
    rw [← O.valuation_le_one_iff, ← O.valuation.map_one, ← val, map_one, map_one]
  have lt : ∀ a, v (algebraMap E L a) < 1 ↔ O.valuation a < 1 := fun a => by
    rw [← not_le, ← not_le, ← O.valuation.map_one, ← val, map_one, map_one]
  have ev : v (algebraMap E L (u i)) = v r ^ m := by rw [← e, map_pow]
  have hrNeZero : r ≠ 0 := fun z => (map_ne_zero _).2 un.1 (by rw [← e, z, zero_pow m0.ne'])
  have r1 : v r < 1 := (pow_lt_one_iff_of_nonneg (v.nonneg r) m0.ne').1 (ev ▸ (lt _).2 un.2.1)
  have w : ∀ j : ℕ, v (r ^ j) ≤ 1 := fun j => (map_pow v r j).trans_le (pow_le_one₀ (v.nonneg r) r1.le)
  have du : ∀ a b, D' a (algebraMap E L (u b)) = if a = b then 1 else 0 := fun a b => by
    rw [hD, hDSpec.dual]; split_ifs <;> simp
  have hDerivDual : ∀ j, (m : L) * (r ^ (m - 1) * D' j r) = if j = i then 1 else 0 := fun j => by
    rw [← du, ← e, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  have m1 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  have d0 : ∀ j, j ≠ i → D' j r = 0 := fun j h => by
    have := hDerivDual j
    rw [if_neg h] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left m1)).resolve_left (pow_ne_zero _ hrNeZero)
  have d1 : r ^ t * D' i r = r ^ d * algebraMap E L (algebraMap k E (m : k)⁻¹) := by
    have := hDerivDual i
    rw [if_pos rfl] at this
    rw [map_inv₀, map_inv₀, map_natCast, map_natCast, ← eq_inv_of_mul_eq_one_right this, ← mul_assoc, ← pow_add, show d + (m - 1) = t by omega]
  have cm : ∀ a b y, D' a (D' b y) = D' b (D' a y) := fun a b y => sub_eq_zero.1 ((Derivation.commutator_apply y).symm.trans
    (((o.latticeInput k L).1 _ y).1 ((coordWeight.1.algebraMap_comp (A := L)).isAlgebraic_field.isAlgebraic y) ⁅D' a, D' b⁆ (by
      rintro _ ⟨c, rfl⟩
      rw [Derivation.commutator_apply, Function.comp_apply, du, du]
      split_ifs <;> simp)))
  have hrMem := mem_adjoin_simple_self E r
  obtain ⟨s, hs⟩ : ∃ s : Fin n → L, ∀ j, s j = if j = i then r ^ t else 1 := ⟨_, fun _ => rfl⟩
  have s1 : ∀ j, s j ∈ E⟮r⟯ ∧ v (s j) ≤ 1 := fun j => by
    rw [hs]
    split_ifs
    · exact ⟨pow_mem hrMem t, w t⟩
    · exact ⟨one_mem _, (map_one v).le⟩
  have s0 : ∀ a b, a ≠ b → D' a (s b) = 0 := fun a b h => by
    rw [hs]
    split_ifs with c
    · rw [Derivation.leibniz_pow, d0 a (c ▸ h), smul_zero, smul_zero]
    · exact Derivation.map_one_eq_zero _
  have ap : ∀ j a, (s j • D' j) a = s j * D' j a := fun _ _ => rfl
  have hsMemBound : ∀ j, s j * D' j r ∈ E⟮r⟯ ∧ v (s j * D' j r) ≤ 1 := fun j => by
    by_cases c : j = i
    · rw [hs, if_pos c, c, d1, map_mul]
      exact ⟨mul_mem (pow_mem hrMem d) (IntermediateField.algebraMap_mem _ _), mul_le_one₀ (w d) (v.nonneg _) ((le _).2 (hValCondAlg _))⟩
    · rw [d0 j c, mul_zero, map_zero]
      exact ⟨zero_mem _, zero_le_one⟩
  refine ⟨E⟮r⟯.toSubfield, fun j => s j • D' j, val, fun a => IntermediateField.algebraMap_mem E⟮r⟯ a, fun j a haSpec => ?_, fun a b y => ?_,
    u, i, D, r ^ t, coordWeight, un, hDSpec, fun j a => by rw [ap, hD, hs], fun c => ?_, by rw [ev, map_pow, ← pow_mul, ← pow_mul, c2]⟩
  · refine derivation_mem_adjoin_and_bounded hValAux m0 e hrNeZero r1 (fun a h => ev ▸ (val _ _).2 (un.2.2 a ((lt a).1 h))) _ (fun a => ?_) (hsMemBound j).1 (hsMemBound j).2 haSpec
    rw [ap, hD, map_mul]
    refine ⟨mul_mem (s1 j).1 (IntermediateField.algebraMap_mem _ _), fun h => mul_le_one₀ (s1 j).2 (v.nonneg _) ((le _).2
      (o.shiftDerivation k E fg (Fin n) O u i ((D j).restrictScalars ℤ) coordWeight un ?_ a trivial ((le a).1 h)))⟩
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩) -
    · exact ((D j).map_algebraMap c).symm ▸ O.zero_mem
    · show D j (u c) ∈ O
      rw [hDSpec.dual]
      split_ifs
      · exact O.one_mem
      · exact O.zero_mem
  · by_cases h : a = b
    · rw [h]
    · simp only [ap, Derivation.leibniz, smul_eq_mul, s0 a b h, s0 b a (Ne.symm h), cm a b y]
      ring
  · rw [ev, map_pow, ← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one (v.nonneg r) r1.le (c1 c)

end ProjectiveVarieties2.K
