import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum

theorem effectiveSetup_of_parts (hE : ExistsTiledExactSetup) (hL : LiftsAtAll) (hA : SetupArithmetic) : EffectiveSetup := by
  intro A d c₀ M hc hM n J hJ
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J hJ
  have m1 : n ≤ mW M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m2 : 10 ≤ mW M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have m3 : M ≤ mW M n := le_max_right _ _
  have m4 : (2 : ℝ) ≤ (mW M n : ℝ) := by exact_mod_cast (show 2 ≤ mW M n by omega)
  have m5 : c₀ ≤ (mW M n : ℝ) := hM.trans (by exact_mod_cast m3)
  have lifts := hL d c₀ hc n 10 (mW M n) (bW M n) (cW n) 2 J le_rfl m1 m2 m4 m5 le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (bW M n) (ScaleConstant₂ M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show T0 ≤ Real.log W.J
  rw [hW]
  exact h0

theorem existsLev_of (h : ExistsLevOf) (i : GoodWindowPrimesReduction) (ii : LevLiftsOf) (iii : WindowCurveBoundOf) (iv : LevZeta) (k : KapNum)
    (w : WindowPrimeCount) (l : ScaleSumLifts) (c : CurveTile) : ExistsLev :=
  h (i w) (ii l) (iii c) iv k

theorem setupLemmas_of_parts (b1 : BdMono) (b2 : BdMul) (b3 : BdAdd) (b4 : BdPow) (b5 : BdSqrt) (b6 : BdNat) (b7 : BdSum)
    (m1 : MostMono) (m2 : MostAnd) (m3 : MostAll) (m4 : MostExists) (m5 : MostOfForall) (m6 : MostOfSum)
    (m7 : MostNotDvd) (w1 : ExistsTiledExactSetup) (w2 : LiftsAtAll) (w3 : SetupArithmetic) (l0 : ExistsLevOf) (l1 : ScaleSumLifts)
    (l2 : CurveTile) (l3 : WindowPrimeCount) (l4 : KapNum) (e1 : GoodWindowPrimesReduction) (e2 : LevLiftsOf) (e3 : WindowCurveBoundOf) (e4 : LevZeta)
    (ns : NumSmall) : SetupLemmas :=
  ⟨b1, b2, b3, b4, b5, b6, b7, m1, m2, m3, m4, m5, m6, m7, effectiveSetup_of_parts w1 w2 w3, existsLev_of l0 e1 e2 e3 e4 l4 l3 l1 l2, ns⟩

end AbcNumberFields.E
