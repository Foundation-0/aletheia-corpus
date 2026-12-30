import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace StepLower

theorem word_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (e : ℕ) : A.B.toLeveledPartitionPartyModel.Word (E.Gam e) :=
  (E.word_hFam (fun v => (E.fin v).2) e e).2

theorem castMatrix_evRow_int (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    intCastMatrix₂ F (evRow p e) = evRow ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [evRow, intCastMatrix₂]

theorem castMatrix_mulLin_int (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    intCastMatrix₂ F (mulLin α β e) = mulLin (α : F) (β : F) e := by
  ext i j
  simp [mulLin, intCastMatrix₂]

theorem ker_evRow_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) {p : ℤ × ℤ} (hp : E.Off ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.Gam (j + 1) ⊓ PP.Sub.comap (intCastMatrix₂ A.F (evRow p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.Gam j).map (intCastMatrix₂ A.F (mulLin p.2 (-p.1) j)) := by
  have off : E.Off (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have hv := hp.2 v
      simp only [Data.lin] at h hv
      exact hv (by linear_combination -h)
  rw [castMatrix_evRow_int, comap_evRow_bot hp.1, castMatrix_mulLin_int, Int.cast_neg, ← E.Gam_comap off j,
    PP.Sub.map_comap, inf_comm]

theorem img_evRow_gam (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) {p : ℤ × ℤ} (hp : E.Off ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.Gam (j + 1)).map (intCastMatrix₂ A.F (evRow p (j + 1))) =
      (E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j) := by
  have hidx : E.idx ((E.RR : ℝ) - j) = j + 1 := by
    show ((E.RR : ℤ) - ⌈(E.RR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.RR : ℝ) - j⌉ = (E.RR : ℤ) - j := by
      rw [show (E.RR : ℝ) - j = (((E.RR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.fib_step hp, hidx, castMatrix_evRow_int]

theorem sum_le_tau (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toLeveledPartitionPartyModel.Word S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.tauAtE ℓ t S).toReal ≤ A.B.tau t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end StepLower

open StepLower in
theorem stepLower : ∀ (_ : DivisionBound) (_ : TorsionLower), StepLower := by
  intro hDiv hTor A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.Gam j) hc (word_gam A E j)
  have tau := sum_le_tau A (evRow p (j + 1)) (word_gam A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (hTor A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [img_evRow_gam A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (nodeValue E v p) * Real.log ℓ) *
      FiniteLengthSystem.lg ((E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).mean) * padicValInt ℓ (nodeValue E v p) *
        FiniteLengthSystem.lg ((E.fib ((p.1 : A.F), (p.2 : A.F))).step ((E.RR : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold volume Host.deg
  rw [ker_evRow_gam A E hp, img_evRow_gam A E hp]
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveB
