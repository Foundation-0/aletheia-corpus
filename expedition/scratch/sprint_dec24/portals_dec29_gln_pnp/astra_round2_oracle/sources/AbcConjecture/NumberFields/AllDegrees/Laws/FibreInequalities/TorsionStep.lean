import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace TorsionStep

theorem word_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (e : ℕ) : A.B.toLeveledPartitionPartyModel.Word (E.Gam e) :=
  (E.word_hFam (fun v => (E.fin v).2) e e).2

theorem cast_ev_zero (F : Type) [Field F] (e : ℕ) : intCastMatrix₂ F (Contact.ev 0 e) = evRow ((0 : F), 1) e := by
  ext k i
  simp [evRow]

theorem castMatrix_mulVariable_eq_mulLin (F : Type) [Field F] (e : ℕ) : intCastMatrix₂ F (Contact.mulFirstVarMatrix e) = mulLin (1 : F) 0 e := by
  ext i j
  simp [mulLin]

theorem ker_ev_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (h₀ : E.Off (0, 1)) (e : ℕ) :
    E.Gam (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap (intCastMatrix₂ A.F (Contact.ev 0 (e + 1))) =
      (E.Gam e).map (intCastMatrix₂ A.F (Contact.mulFirstVarMatrix e)) := by
  have off : E.Off (0, -1) := ⟨by simp, fun v => by simpa [Data.lin] using h₀.2 v⟩
  rw [cast_ev_zero, castMatrix_mulVariable_eq_mulLin, comap_evRow_bot (by simp), neg_zero, ← E.Gam_comap off e, PP.Sub.map_comap,
    inf_comm]

theorem img_ev_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (h₀ : E.Off (0, 1)) (e : ℕ) :
    (E.Gam (e + 1)).map (intCastMatrix₂ A.F (Contact.ev 0 (e + 1))) = (E.fib (0, 1)).step ((E.RR : ℝ) - e) := by
  have hidx : E.idx ((E.RR : ℝ) - e) = e + 1 := by
    show ((E.RR : ℤ) - ⌈(E.RR : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.RR : ℝ) - e⌉ = (E.RR : ℤ) - e := by
      rw [show (E.RR : ℝ) - e = (((E.RR : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.fib_step h₀, hidx, cast_ev_zero]

end TorsionStep

open TorsionStep in
theorem torsionStep : ∀ (_ : EvalKernelImage) (_ : MulTBound), TorsionStep := by
  intro hKer hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.tauAtE ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1))).toReal * Real.log ℓ ≤
      A.B.tau (Contact.ev 0 (e + 1)) (E.Gam (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (Contact.ev 0 (e + 1)) _ (word_gam A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hKer A _ (word_gam A E (e + 1))
  have h₂ := hMul A _ (word_gam A E e)
  rw [ker_ev_gam A E h₀, img_ev_gam A E h₀] at h₁
  have h₄ : mg (e + 1 + 1) ≤ mg (2 * e + 2) := margin_mono₂ (by omega)
  have h₅ : mg (2 * e + 1) ≤ mg (2 * e + 2) := margin_mono₂ (by omega)
  unfold Host.deg
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveB
