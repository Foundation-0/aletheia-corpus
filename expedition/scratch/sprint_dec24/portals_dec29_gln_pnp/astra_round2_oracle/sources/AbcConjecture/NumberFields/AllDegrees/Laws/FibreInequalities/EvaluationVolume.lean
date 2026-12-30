import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.KernelImageStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace EvalVolumeOf

theorem word_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (e : ℕ) : A.B.toLeveledPartitionPartyModel.Word (E.Gam e) :=
  (E.word_hFam (fun v => (E.fin v).2) e e).2

theorem one_le_max {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem natAbs_evRow_le (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (evRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [evRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem img_evRow_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) {p : ℤ × ℤ} (hp : E.Off ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.Gam (j + 1)).map (intCastMatrix₂ A.F (evRow p (j + 1))) =
      (E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j) := by
  have hidx : E.idx ((E.RR : ℝ) - j) = j + 1 := by
    show ((E.RR : ℤ) - ⌈(E.RR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.RR : ℝ) - j⌉ = (E.RR : ℤ) - j := by
      rw [show (E.RR : ℝ) - j = (((E.RR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.fib_step hp, hidx]
  exact congrArg (fun t => (E.Gam (j + 1)).map t) (evRow_map (Int.castRingHom A.F) p (j + 1))

end EvalVolumeOf

open EvalVolumeOf in
theorem evalVolume : ∀ (_ : AbcNumberFields.DegreeFree.Laws.CurveA.VolumeBound), EvalVolume := by
  intro hVol A k E p j hcop hp hj
  have pos := one_le_max hcop
  have K := hVol A (evRow p (j + 1)) (E.Gam (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (word_gam A E (j + 1)) (pow_ne_zero j (by omega)) (natAbs_evRow_le p j)
  rw [img_evRow_gam A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : mg (j + 1 + 1) ≤ mg (4 * E.RR + 1) := margin_mono₂ (by omega)
  have h₀ := margin_nonneg₂ (4 * E.RR + 1)
  have hK : volume A (E.Gam (j + 1)) (evRow p (j + 1)) ≤
      FiniteLengthSystem.lg ((E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j)) * (j * ht p) + 2 * mg (j + 1 + 1) := by
    unfold volume
    rw [ht, img_evRow_gam A E hp j]
    exact K
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveB
