/- Reading edition
Defines a backward recursion on chain digits, proves that the induced digit remapping is
injective and establishes nondegeneracy for selected high residues.
-/

module

public import P.Zeta.C.ChainGatheringInterpolation
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open scoped NumberField

namespace ZetaTheory.SmallDigitFold.ChainDigitRecursion
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

def digitRec (G : ChainGluingData b c) (t : 𝓞 L) (y : ∀ k : ℕ, ResidueVector D (G.stepModulus k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => lift2 b (coordReduce b (G.stepModulus (G.n - (j + 1)))
      (lift2 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * digitRec G t y j))

theorem smallRec_eq_digitRec (G : ChainGluingData b c) (top : SampleDomain → 𝓞 L) (ω : SampleDomain) (j : ℕ) :
    G.descendFromTop top j ω = digitRec G (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [ChainGluingData.descendFromTop, digitRec, ih]

theorem digitRec_eq_of_suffix_eq (G : ChainGluingData b c) (t : 𝓞 L) {y y' : ∀ k : ℕ, ResidueVector D (G.stepModulus k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : digitRec G t y j = digitRec G t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [digitRec, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

theorem digitRec_at_sub (G : ChainGluingData b c) (t : 𝓞 L) (y : ∀ k : ℕ, ResidueVector D (G.stepModulus k)) {k : ℕ} (hk : k < G.n) :
    digitRec G t y (G.n - k) = lift2 b (coordReduce b (G.stepModulus k) (lift2 b (y k) + G.π k * digitRec G t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

theorem coordReduce_digitRec_at_sub (G : ChainGluingData b c) (t : 𝓞 L) (y : ∀ k : ℕ, ResidueVector D (G.stepModulus k)) {k : ℕ} (hk : k < G.n) :
    coordReduce b (G.stepModulus k) (digitRec G t y (G.n - k)) = y k + coordReduce b (G.stepModulus k) (G.π k * digitRec G t y (G.n - (k + 1))) := by
  rw [digitRec_at_sub G t y hk, coordReduce_integerLift, coordReduce_add, coordReduce_integerLift]

def extendDigitsByZero (G : ChainGluingData b c) (x : (k : Fin G.n) → ResidueVector D (G.stepModulus k)) : ∀ k : ℕ, ResidueVector D (G.stepModulus k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

def squareInterp (G : ChainGluingData b c) (t : 𝓞 L) (x : (k : Fin G.n) → ResidueVector D (G.stepModulus k)) : (k : Fin G.n) → ResidueVector D (G.stepModulus k) :=
  fun k => coordReduce b (G.stepModulus k) (digitRec G t (extendDigitsByZero G x) (G.n - k))

theorem square_interp_injective (G : ChainGluingData b c) (t : 𝓞 L) : Function.Injective (squareInterp G t) := by
  intro x x' hx
  have key : ∀ k : Fin G.n, digitRec G t (extendDigitsByZero G x) (G.n - k) = digitRec G t (extendDigitsByZero G x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [squareInterp, digitRec_at_sub G t _ k.2, coordReduce_integerLift] at e ⊢
    rw [e]
  have hCoordEq : ∀ k : Fin G.n,
      digitRec G t (extendDigitsByZero G x) (G.n - (k + 1)) = digitRec G t (extendDigitsByZero G x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  funext k
  have e := congrFun hx k
  simp only [squareInterp] at e
  rw [coordReduce_digitRec_at_sub G t (extendDigitsByZero G x) k.2, coordReduce_digitRec_at_sub G t (extendDigitsByZero G x') k.2, hCoordEq k] at e
  have e' := add_right_cancel e
  simpa [extendDigitsByZero, k.2] using e'

end ZetaTheory.SmallDigitFold.ChainDigitRecursion

namespace ZetaTheory.SmallDigitFold.ChainDigitNondegeneracy
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold ZetaTheory.SmallDigitFold.RenamingApprox

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_small_high_residues (w : Setup2 L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (residueVector : SampleDomain → ResidueVector w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ))) (hScaleCases : residueVector = G.R ∨ ∃ j < G.N, residueVector = G.modulus5 j)
    (c' : ℤ) : Uniform2 fun o (k : Fin G.n) => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (intMulGaloisIntegerLift w c' residueVector) k o) := by
  classical
  let E : SampleDomain → ((k : Fin G.n) → ResidueVector w.D (G.stepModulus k)) := fun ω k => G.X k ω
  have hU : AuxiliaryTheory.PrimeCoordinates.Uniform2 (AuxiliaryTheory.PrimeCoordinates.pair2 E (fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω)))) := G.exists_uniform_multiplier_of_lifts
  obtain ⟨hE, -, hI⟩ := AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.1 hU
  have hIndepE : AuxiliaryTheory.PrimeCoordinates.Indep E residueVector := by
    refine AuxiliaryTheory.PrimeCoordinates.Indep.mono hI (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self E) ?_
    intro ω ω' h
    rcases hScaleCases with rfl | ⟨j, hj, rfl⟩
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => (t.2.2 ⟨j, hj⟩).1) h
  let e : ResidueVector w.D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') →
      ((k : Fin G.n) → ResidueVector w.D (G.stepModulus k)) ≃ ((k : Fin G.n) → ResidueVector w.D (G.stepModulus k)) := fun z =>
    Equiv.ofBijective (ChainDigitRecursion.squareInterp G ((c' : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) z))
      (ChainDigitRecursion.square_interp_injective G _).bijective_of_finite
  have hIndepProp := (AuxiliaryTheory.PrimeCoordinates.Indep.shearMatrix hE hIndepE e).1
  convert hIndepProp using 1
  funext o k
  show coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (intMulGaloisIntegerLift w c' residueVector) k o) =
    ChainDigitRecursion.squareInterp G ((c' : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (residueVector o)) (E o) k
  simp only [ChainDigitRecursion.squareInterp, ChainGluingData.small, ChainDigitRecursion.smallRec_eq_digitRec]
  congr 1
  exact ChainDigitRecursion.digitRec_eq_of_suffix_eq G _ (by omega) (fun m _ hm => by simp [ChainDigitRecursion.extendDigitsByZero, hm, E])

end ZetaTheory.SmallDigitFold.ChainDigitNondegeneracy
