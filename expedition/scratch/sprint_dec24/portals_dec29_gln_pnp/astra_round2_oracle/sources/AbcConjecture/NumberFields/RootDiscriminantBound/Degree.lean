import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

def sharpLoss (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def IsWideShear {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def ExistsWideShear : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), IsWideShear x ε I ∧ IsWideShear x ε I'

def ReducedBasis : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → IsDualVector (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def IsPlaneBasis {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def ExistsPlaneBasis : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), IsPlaneBasis e

section Laws
variable {A : Arith} {F : Type} [Field F] [NumberField F]

structure IsBuiltOnPowers {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : ArithOver A F) extends IsBuiltOn (ω := ω) B where
  pow : ∀ ℓ, IsPower (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  e_bar : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.bar ℓ S) = A.bar ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (regular ω t)

namespace ArithOver
variable (B : ArithOver A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def tauOver (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.bar ℓ (S.map (toField t))) (B.op ℓ t (B.bar ℓ S))
def IsStable (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end ArithOver

structure OperatorLaws (B : ArithOver A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  unimodular : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.IsStable ℓ n → B.bAt ℓ (S.map (toField t) : B.M.Sub ι) n = B.bAt ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.Fin' y → B.IsStable ℓ ((B.pl ℓ).nu y)

def VolumeLaw {d : Degree A} {B : ArithOver A F} (dg : DegreeOver d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.Word S →
    0 ≤ c → (∀ k i, lh (t k i) ≤ c) → (∀ ℓ, B.tauOver ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ PP.Sub.comap (toField t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (toField t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.tauOver ℓ t S).toReal ≤ FiniteLengthSystem.lg (S.map (toField t) : B.M.Sub κ) * (c + sharpLoss F) +
      2 * (mg (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def ExistsSharpOver : Prop := ∀ (A : Arith) (d : Degree A) (F : Type) [Field F] [NumberField F], FrobeniusLaw A →
  ∃ (B : ArithOver A F) (dg : DegreeOver d B), OperatorLaws B ∧ VolumeLaw dg

def ReducedBasisOf : Prop := ExistsKorkineZolotarev → GramSchmidtUpper → GramSchmidtLower → UnipotentReduction →
  ReducedBasis
def ExistsPlaneBasisOf : Prop := ExistsWideShear → ReducedBasis → ExistsPlaneBasis
def PowersOf : Prop := ExistsPower → PowerAct → ForAllOver fun {A} {𝔽} _ _ {ω} E => E.WordLaws →
  (E.ScalarIndex fun _ _ _ => True) → E.RedLength → E.RedLaws → E.RedSum →
  ∃ B : ArithOver A 𝔽, Nonempty (IsBuiltOnPowers (ω := ω) B)
def OperatorLawsOf : Prop := ∀ (A : Arith) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : ArithOver A F), IsBuiltOnPowers (ω := ω) B → OperatorLaws B
def SharpDegreeOf : Prop := ∀ (A : Arith) (d : Degree A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : ArithOver A F), IsPlaneBasis e → IsBuiltOnPowers (ω := ω) B → ∃ dg : DegreeOver d B, VolumeLaw dg

theorem existsSharpOver_of (plane : ExistsPlaneBasis) (power : ExistsPower) (act : PowerAct) (stable : ExistsStablePart)
    (party : ExistsPartitionModelExtensionParty) (char : NormCharacter) (prime : PairPrime) (words : WordLawsHold) (sw : ScalarIndexWords)
    (sa : ScalarIndexAll) (rl : RedLengthOf) (rw : RedLawsHold) (rs : RedSumOf) (powers : PowersOf)
    (operators : OperatorLawsOf) (degree : SharpDegreeOf) : ExistsSharpOver := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := party stable A.toLeveledPartitionPartyModel F ω
  have index := sa words (sw char words)
  obtain ⟨B, ⟨built⟩⟩ := powers power act A F ω E (words A F ω E) (index A F ω E) (rl prime index A F ω E frob)
    (rw A F ω E) (rs prime A F ω E)
  obtain ⟨e, he⟩ := plane F
  obtain ⟨dg, hdg⟩ := degree A d F ω e B he built
  exact ⟨B, dg, operators A F ω B built, hdg⟩

end AbcNumberFields.DegreeFree
