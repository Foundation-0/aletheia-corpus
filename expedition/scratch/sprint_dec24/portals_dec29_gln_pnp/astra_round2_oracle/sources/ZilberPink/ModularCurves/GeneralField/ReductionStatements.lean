import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.JInvariant.Statements
import ZilberPink.ModularCurves.GeneralField.Statements
import ZilberPink.ModularCurves.GaloisOrbits.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

noncomputable section

def BoundedDegreeCMValues (m : ℕ) : Set ℂ :=
  {x | IsCMValue x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def IsNormalisedSpecialPair {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCMValue (x i) else ¬ IsCMValue (x i) ∧ ∃ N : ℕ, ModRel N (x i) (x k)

def ptC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def ModularRelSelfFinite : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | ModRel N x x}.Finite

def C2stab : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), ModRel N x x → ModRel N (σ x) (σ x)

def ModularRelSelfAlgebraic : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, ModRel N x x → x ∈ algebraicClosure ℚ ℂ

def BoundedDegreeCMValuesFinite : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B → ∀ m : ℕ, (BoundedDegreeCMValues m).Finite

def LargeOrbitOverField : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → IsogenyEstimate.AbcPoly A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (RationalAdjoinTuple t) x → IsAlgebraic (RationalAdjoinTuple t) y →
          (minpoly (RationalAdjoinTuple t) x).natDegree ≤ m → (minpoly (RationalAdjoinTuple t) y).natDegree ≤ m →
            ¬ IsCMValue x → ModRel N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (RationalAdjoinTuple t) x → (minpoly (RationalAdjoinTuple t) x).natDegree ≤ m → IsCMValue x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ ModRel N x x

def CTower : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (RationalAdjoinTuple t) ℂ, FiniteDimensional (RationalAdjoinTuple t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ ComplexZeroSet p, (fun a => σ (x a)) ∈ ComplexZeroSet p

def CurveCoreBoundOfAbc : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → NotSpecialOn {i, k, i', k'} p →
          {x | x ∈ ComplexZeroSet p ∧ IsNormalisedSpecialPair x i k ∧ IsNormalisedSpecialPair x i' k'}.Finite

def ZilberPinkGeneralField : Prop := ZilberPinkModularCurves.ZilberPinkModularCurves₂

def MvPolynomialDescent : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def VanishingIdealBaseChange : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ ZeroLocusPoints p, MvPolynomial.eval (ptC y) G = 0) →
        ∀ x ∈ ComplexZeroSet p, MvPolynomial.eval x G = 0

def C2_given : Prop :=
  ZilberPinkModularCurves.J.J4b → ZilberPinkModularCurves.J.IsCMIffModularRelSelf → ZilberPinkModularCurves.G.G1b → C1 → ModularRelSelfFinite ∧ ModularRelSelfAlgebraic

def BoundedDegreeCMFiniteOfLargeOrbits : Prop := ModularRelSelfFinite → LargeGaloisOrbits → BoundedDegreeCMValuesFinite

def LargeOrbitOverFieldImplication : Prop :=
  BoundedDegreeCMValuesFinite → C3 → C4 → G0 → ZilberPinkModularCurves.G.G1b → ZilberPinkModularCurves.J.IsCMIffModularRelSelf → LargeGaloisOrbits → ModularRelSelfAlgebraic → LargeOrbitOverField

def CoreImplication : Prop :=
  C1 → G0 → ZilberPinkModularCurves.G.G1b → ZilberPinkModularCurves.J.IsCMIffModularRelSelf → CurvePointCount → LargeOrbitOverField → CTower → CurveCoreBoundOfAbc

def ZilberPinkGeneralFieldOfCore : Prop := CurveCoreBoundOfAbc → ZilberPinkModularCurves.J.ModularRelPreservesCM → ZilberPinkGeneralField

def VanishingIdealBaseChangeImplication : Prop := MvPolynomialDescent → VanishingIdealBaseChange

def AndreOortOfCore : Prop :=
  CurveCoreBoundOfAbc → VanishingIdealBaseChange → ZilberPinkModularCurves.P.J2 → ZilberPinkModularCurves.J.J4b → ZilberPinkModularCurves.J.ModularRelSymm → ZilberPinkModularCurves.AbcImpliesAndreOortForCurves

def BlockC2 : Prop :=
  ModularRelSelfFinite ∧ C2stab ∧ ModularRelSelfAlgebraic ∧ BoundedDegreeCMValuesFinite ∧ LargeOrbitOverField ∧ CTower ∧ CurveCoreBoundOfAbc ∧ MvPolynomialDescent ∧ VanishingIdealBaseChange

def ZilberPinkImplication : Prop :=
  CurvePointCount → LargeGaloisOrbits → ZilberPinkModularCurves.G.G1b → ZilberPinkModularCurves.J.J4b → ZilberPinkModularCurves.J.ModularRelPreservesCM → ZilberPinkModularCurves.J.IsCMIffModularRelSelf →
    C1 → CoefficientSpanDescent → ModularPolynomialDecomposition → C4 → G0 → CTower → ZilberPinkModularCurves.ZilberPinkModularCurves₂

def AndreOortCurveImplication : Prop :=
  CurvePointCount → LargeGaloisOrbits → ZilberPinkModularCurves.G.G1b → ZilberPinkModularCurves.J.J4b → ZilberPinkModularCurves.J.ModularRelSymm → ZilberPinkModularCurves.J.IsCMIffModularRelSelf → ZilberPinkModularCurves.P.J2 →
    C1 → CoefficientSpanDescent → ModularPolynomialDecomposition → C4 → G0 → CTower → MvPolynomialDescent → ZilberPinkModularCurves.AbcImpliesAndreOortForCurves

theorem zilberPinkGeneralField_eq_zilberPink : ZilberPinkGeneralField = ZilberPinkModularCurves.ZilberPinkModularCurves₂ := rfl

theorem modularRelSelfStable_of_transport (h : ZilberPinkModularCurves.G.G1b) : C2stab := fun N σ x hx => h σ N x x hx

theorem cond_of_nCond {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsNormalisedSpecialPair x i k) : IsSpecialPair x i k := by
  unfold IsNormalisedSpecialPair at h
  unfold IsSpecialPair
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem core_subset {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (hne : s(i, k) ≠ s(i', k')) :
    {x | x ∈ ComplexZeroSet p ∧ IsNormalisedSpecialPair x i k ∧ IsNormalisedSpecialPair x i' k'} ⊆
      {x | x ∈ ComplexZeroSet p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsSpecialPair x i k ∧ IsSpecialPair x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', hne, cond_of_nCond h1, cond_of_nCond h2⟩

theorem ptC_mem_complexZeroLocus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ ZeroLocusPoints p) : ptC y ∈ ComplexZeroSet p :=
  subset_VC p y hy

theorem zilberPinkImplication_of_steps (h2 : C2_given) (hB : BoundedDegreeCMFiniteOfLargeOrbits) (hL : LargeOrbitOverFieldImplication) (hC : CoreImplication)
    (hZ : ZilberPinkGeneralFieldOfCore) : ZilberPinkImplication := by
  intro hcountStatement hLO hG1 hJ4b hModularRelPreservesCM hIsCMIffModularRelSelf hC1 hyp127 hModularPolynomialDecomposition hC4 hG0 hT
  have c2 := h2 hJ4b hIsCMIffModularRelSelf hG1 hC1
  have bm := hB c2.1 hLO
  have lok := hL bm (c3_of_dec hJ4b hyp127 hModularPolynomialDecomposition) hC4 hG0 hG1 hIsCMIffModularRelSelf hLO c2.2
  exact hZ (hC hC1 hG0 hG1 hIsCMIffModularRelSelf hcountStatement lok hT) hModularRelPreservesCM

theorem andreOortCurveImplication_of_steps (h2 : C2_given) (hB : BoundedDegreeCMFiniteOfLargeOrbits) (hL : LargeOrbitOverFieldImplication) (hC : CoreImplication)
    (hBr : VanishingIdealBaseChangeImplication) (hA : AndreOortOfCore) : AndreOortCurveImplication := by
  intro hcountStatement hLO hG1 hJ4b hModularRelSymm hIsCMIffModularRelSelf hJ2 hC1 hyp127 hModularPolynomialDecomposition hC4 hG0 hT hDm
  have c2 := h2 hJ4b hIsCMIffModularRelSelf hG1 hC1
  have bm := hB c2.1 hLO
  have lok := hL bm (c3_of_dec hJ4b hyp127 hModularPolynomialDecomposition) hC4 hG0 hG1 hIsCMIffModularRelSelf hLO c2.2
  exact hA (hC hC1 hG0 hG1 hIsCMIffModularRelSelf hcountStatement lok hT) (hBr hDm) hJ2 hJ4b hModularRelSymm

end

end ZilberPinkModularCurves.C
