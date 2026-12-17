/- Reading edition
Proves monotonicity of pair regularity data, antitonicity of point conditions, and
downward persistence of unit place bounds, then combines them to establish a placewise
regularity bound.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.P.PairHeightTransferPreliminaries
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds Real

namespace PlacewiseRegularityBound

theorem small_unit_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : IsFrame2 g P T u) : IsFrame2 g' P T u :=
  ⟨fun l => alg_of_size_mono2 h (hu.1 l), hu.2⟩

theorem regular_data_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {e s : ℕ} {t : Fin s → P.K}
    {b : P.K} (h : g ≤ g') (hr : isUnitStepSetup g P T e t b) : isUnitStepSetup g' P T e t b := by
  obtain ⟨h1, h2, h3, h4, h5, hComp, h7, hTail⟩ := hr
  exact ⟨pair_bounded_mono h h1, h2, h3.trans h, h4.trans h, fun j => alg_of_size_mono2 h (h5 j),
    alg_of_size_mono2 h hComp, h7, hTail⟩

theorem point_condition_antitone {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : RationalPoint2 K F} (h : e ≤ e')
    (hz : ContainsAlgebraicElementsOfSize e' y z) : ContainsAlgebraicElementsOfSize e y z :=
  fun f hf => hz f (alg_of_size_mono2 h hf)

theorem place_bound_eq_one_of_le (hP : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {a b : ℕ}
    (hab : a ≤ b) (hb : w.bound (factorialPNat b) = 1) : w.bound (factorialPNat a) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.factorial_pos b).ne'
    · exact h0
  have hfac : factorialPNat b = factorialPNat a * ⟨c, hcpos⟩ := PNat.eq (by simp only [factorialPNat, PNat.mul_coe, PNat.mk_coe]; exact hc)
  obtain ⟨h1, hmul, -, -⟩ := (hP F).2.1 w (factorialPNat a) ⟨c, hcpos⟩
  have h2 := ((hP F).2.1 w ⟨c, hcpos⟩ 1).1
  rw [hfac, hmul] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end PlacewiseRegularityBound

open PlacewiseRegularityBound in
theorem placewise_regularity_bound : PlacewiseRegularityBound := by
  intro hP G G' hG2 hR g L P T e s t b u _ hL hreg hu F _ _ z w hz hw ht hu1
  have hG := hG2.1
  have hIterLe : ∀ j ≤ g, G^[j] g ≤ G' g := fun j hj =>
    (hG.iterate_le_jump (hj.trans (hG.le_growth_iterate 99 g))).trans (by simpa using hG2.2 g)
  have key : ∀ j ≤ L, ∃ u', IsFrame2 (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.logJacobian2 u')) ^ e ∨
        exp (j * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u)) ≤ w (z.val (P.logJacobian2 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hvSpec, hv1, hAlternative⟩ := ih (by omega)
      have hSuccLe : j + 1 ≤ g := hj.trans hL
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.iterate_growth_le_tower (by omega) le_rfl
      rcases hAlternative with hstop | hLeStep
      · exact ⟨v, small_unit_mono hmono hvSpec, hv1, Or.inl hstop⟩
      · have hIterSucc : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hle : G (G^[j] g) ≤ G' g := hIterSucc ▸ hIterLe (j + 1) hSuccLe
        have hGrowth : g ≤ G^[j] g := hG.le_growth_iterate j g
        obtain ⟨v', hv', hValSpec, hStopOrGrowth⟩ := hR (G^[j] g) 1 P T e s t b v rfl (by omega)
          (regular_data_mono hGrowth hreg) hvSpec F z w (point_condition_antitone hle hz)
          (place_bound_eq_one_of_le hP _ hle hw) ht hv1
        refine ⟨v', hIterSucc ▸ hv', hValSpec, ?_⟩
        rcases hStopOrGrowth with h | h
        · exact Or.inl h
        · right
          calc exp (((j + 1 : ℕ) : ℝ) * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u))
              = exp (((1 : ℕ) : ℝ) * IndexSet.logNorm2 (.inr w)) *
                  (exp ((j : ℝ) * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (((1 : ℕ) : ℝ) * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 v)) :=
                mul_le_mul_of_nonneg_left hLeStep (exp_pos _).le
            _ ≤ w (z.val (P.logJacobian2 v')) := h
  obtain ⟨u', hu', huSpec, hAlternative⟩ := key L le_rfl
  exact ⟨u', small_unit_mono (hIterLe L hL) hu', huSpec, hAlternative⟩

end ArithmeticCore.ProofSteps
