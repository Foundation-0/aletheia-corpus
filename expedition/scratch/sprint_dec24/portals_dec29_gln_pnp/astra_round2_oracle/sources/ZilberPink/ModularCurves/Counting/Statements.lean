import Mathlib
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.JInvariant.Statements
import ZilberPink.ModularCurves.LocalCount.Statements
import ZilberPink.ModularCurves.AxSchanuel.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.E

noncomputable section

def ComplexPointsZeroLocus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ ComplexZeroSet p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def CountSetC {n : ℕ} (C : Curve n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ Rel N x i k ∧ Rel N' x i' k'}

def E1a : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (ComplexPointsZeroLocus p F).Finite ∧ ∀ x ∈ ComplexPointsZeroLocus p F, ∃ y ∈ ZeroLocusPoints p, x = toC y

def E1b : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : Curve n, C.V = ComplexZeroSet p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def E1 : Prop := E1a ∧ E1b

def E2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), NotSpecialOn T p →
          ∀ C : Curve n, C.V = ComplexZeroSet p → ∀ P : Piece n, Over P C → Indep P (C.S ∩ T)

def CountCurve : Prop :=
  ∀ (n : ℕ) (C : Curve n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : Piece n, Over P C → Indep P (ZilberPinkModularCurves.H.S0 C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCMValue (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ ModRel N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (CountSetC C i k i' k' X).Finite ∧ ((CountSetC C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def E3 : Prop := CountCurve

def CountOfCurveCount : Prop := E1 → E2 → CountCurve → ZilberPinkModularCurves.CurvePointCount

def BlockE : Prop := E1 ∧ E2 ∧ E3

def E2_given : Prop :=
  ZilberPinkModularCurves.I.AxSchanuelForPieces → ZilberPinkModularCurves.J.J4b → ZilberPinkModularCurves.J.J5b → ZilberPinkModularCurves.J.J5c → ZilberPinkModularCurves.P.J1 → ZilberPinkModularCurves.P.J2 → E1a → E2

def CurveCountOfPieces : Prop :=
  ZilberPinkModularCurves.P.P5 → ZilberPinkModularCurves.J.J5b → ZilberPinkModularCurves.J.J5c → ZilberPinkModularCurves.J.J5d → ZilberPinkModularCurves.H.H8 → CountCurve

theorem countSet_eq_countSetC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : Curve n) (hC : C.V = ComplexZeroSet p)
    (i k i' k' : Fin n) (X : ℝ) : CountSet p i k i' k' X = CountSetC C i k i' k' X := by
  unfold CountSet CountSetC
  rw [hC]

theorem countSetC_mono {n : ℕ} (C : Curve n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    CountSetC C i k i' k' X ⊆ CountSetC C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem countSetC_empty {n : ℕ} (C : Curve n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    CountSetC C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.one_le
  linarith

theorem toComplex_mem_curve {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : Curve n) (hC : C.V = ComplexZeroSet p)
    (y : Fin n → K) (hy : y ∈ ZeroLocusPoints p) : toC y ∈ C.V := by
  rw [hC]
  exact subset_VC p y hy

theorem algebraMap_coord_eq_curve_const {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : Curve n) (hC : C.V = ComplexZeroSet p)
    (y : Fin n → K) (hy : y ∈ ZeroLocusPoints p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (toComplex_mem_curve p C hC y hy)

theorem count_of_E : CountOfCurveCount := by
  intro hE1 hE2 hCC K iF iAC iA n p hp hdim i k i' k' hne hNS ε hε
  obtain ⟨C, hCV, -, -⟩ := hE1.2 K n p hp hdim
  have hInd : ∀ P : Piece n, Over P C → Indep P (ZilberPinkModularCurves.H.S0 C.S i k i' k') :=
    fun P hP => hE2 K n p hp hdim {i, k, i', k'} hNS C hCV P hP
  have hCM : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCMValue (C.c a) := by
    intro a ha haS hcm
    obtain ⟨y, hy, hy'⟩ := hNS.1 a ha (C.c a) hcm
    exact hy' (algebraMap_coord_eq_curve_const p C hCV y hy a haS)
  have hMR : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ ModRel N (C.c a) (C.c b) := by
    intro a ha b hb haS hbS hab N hN
    obtain ⟨y, hy, hy'⟩ := hNS.2 a ha b hb N hab
    rw [algebraMap_coord_eq_curve_const p C hCV y hy a haS, algebraMap_coord_eq_curve_const p C hCV y hy b hbS] at hy'
    exact hy' hN
  obtain ⟨C0, hC0⟩ := hCC n C i k i' k' hne hInd hCM hMR ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [countSet_eq_countSetC p C hCV]
  exact hC0 X hX

theorem over_nonempty : ∃ (C : Curve 1) (P : Piece 1), Over P C :=
  ⟨ZilberPinkModularCurves.I.exCurve, ZilberPinkModularCurves.I.exPiece, ZilberPinkModularCurves.I.exOver⟩

end

end ZilberPinkModularCurves.E
