import AbcConjecture.NumberFields.AllDegrees.ArithmeticModel

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

def regular {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def amplify {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure IsPower (T T' : Closed) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (amplify n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.comap t) = (e κ S).comap (amplify n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  pw : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.pw t S) = T.pw t (e ι S)

def ExistsPower : Prop := ∀ (T : Closed) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : Closed, Nonempty (IsPower T T' n)

def PowerAct : Prop := ∀ (T T' : Closed) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : IsPower T T' n)
  (a : T.Act (GG Name)), ∃ a' : T'.Act (GG Name), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure IsStablePart {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : FiniteLengthSystem.{0} ℚ)
    (N : FiniteLengthSystem.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  lg : ∀ {ι} [Fintype ι] (S : N.Sub ι), FiniteLengthSystem.lg (e ι S) = Fintype.card n * FiniteLengthSystem.lg S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (regular b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.comap t) = (e κ S).comap (regular b t)
  onto : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (regular b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def ExistsStablePart : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FiniteLengthSystem.{0} ℚ), ∃ N : FiniteLengthSystem.{0} 𝔽, Nonempty (IsStablePart b M N)

structure PartitionModelExtensionParty (A : LeveledPartitionPartyModel ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : LeveledPartitionPartyModel 𝔽
  st : IsStablePart b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  e_ext : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = PP.Sub.pi fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def ExistsPartitionModelExtensionParty : Prop := ExistsStablePart → ∀ (A : LeveledPartitionPartyModel ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (PartitionModelExtensionParty A 𝔽 ω)

section Stages
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω)

def PartitionModelExtensionParty.WordLaws : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.Word S → A.Word (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.Word U → E.B.Word (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.Word S' ∧ ValLat.d1 S S' < ε

def PartitionModelExtensionParty.ScalarIndex (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.tauAtE ℓ (regular ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * FiniteLengthSystem.lg S)

def pairRow (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (Kbar π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.res (ω i.2) else 0

def PartitionModelExtensionParty.red (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (pairRow ω π ι)

def PartitionModelExtensionParty.RedLength : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  FiniteLengthSystem.lg (M := (A.res π.1).M) (E.red π S) = FiniteLengthSystem.lg S

def PartitionModelExtensionParty.RedLaws : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.red π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.red π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.red π (S.oplus S' : E.B.M.Sub (ι ⊕ κ)) = (E.red π S).oplus (E.red π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.red π S).map (t.map π.res) ≤ E.red π (S.map (toField t))) ∧
  ∀ U, E.red π (E.ext Unit U) = A.red π.1 U

def PartitionModelExtensionParty.RedSum : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* Witt P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.red ⟨P, τ⟩ (S.map (intCastMatrix₂ 𝔽 t))) ((E.red ⟨P, τ⟩ S).map (intCastMatrix₂ _ t)) ≤
      A.tauAtE P (amplify (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end Stages

def ForAllOver (Q : ∀ {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω → Prop) : Prop :=
  ∀ (A : Arith) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω), Q E

def NormCharacter : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * lh a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * lp q) → ∀ a, a ≠ 0 → χ a = c * logNorm a

def PairPrime : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* Witt P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.res ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* Witt P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def PairLift : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* Kbar P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* Witt P, Pair.res ⟨P, τ⟩ = ψ

def PairCountOf : Prop := PairPrime → PairLift → PairCount
def WordLawsHold : Prop := ForAllOver fun E => E.WordLaws
def ScalarIndexWords : Prop := NormCharacter → WordLawsHold → ForAllOver fun E => E.ScalarIndex fun _ _ S => E.B.Word S
def ScalarIndexAll : Prop := WordLawsHold → (ForAllOver fun E => E.ScalarIndex fun _ _ S => E.B.Word S) →
  ForAllOver fun E => E.ScalarIndex fun _ _ _ => True
def RedLengthOf : Prop := PairPrime → (ForAllOver fun E => E.ScalarIndex fun _ _ _ => True) →
  ForAllOver fun {A} _ _ _ _ E => FrobeniusLaw A → E.RedLength
def RedLawsHold : Prop := ForAllOver fun E => E.RedLaws
def RedSumOf : Prop := PairPrime → ForAllOver fun E => E.RedSum

structure IsBuiltOn {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : ArithOver A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : IsStablePart b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.Word S → A.Word (st.e ι S)
  e_ext : ∀ U, st.e Unit (B.ext U) = PP.Sub.pi fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.tauAtE ℓ t S = A.tauAtE ℓ (amplify (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def ArithOverOf : Prop := ExistsPower → PowerAct → ForAllOver fun {A} {𝔽} _ _ {ω} E => E.WordLaws →
  (E.ScalarIndex fun _ _ _ => True) → E.RedLength → E.RedLaws → E.RedSum →
  ∃ B : ArithOver A 𝔽, Nonempty (IsBuiltOn (ω := ω) B)

def DegreeOverOf : Prop := ∀ (A : Arith) (d : Degree A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : ArithOver A 𝔽), IsGoodBasis 𝔽 ω → IsBuiltOn (ω := ω) B →
  Nonempty (DegreeOver d B)

theorem existsOver_of (basis : ExistsGoodBasis) (power : ExistsPower) (act : PowerAct) (stable : ExistsStablePart)
    (party : ExistsPartitionModelExtensionParty) (char : NormCharacter) (prime : PairPrime) (words : WordLawsHold) (sw : ScalarIndexWords)
    (sa : ScalarIndexAll) (rl : RedLengthOf) (rw : RedLawsHold) (rs : RedSumOf) (arith : ArithOverOf)
    (degree : DegreeOverOf) : ExistsOver := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := party stable A.toLeveledPartitionPartyModel 𝔽 ω
  have all := sa words (sw char words)
  obtain ⟨B, ⟨built⟩⟩ := arith power act A 𝔽 ω E (words A 𝔽 ω E) (all A 𝔽 ω E) (rl prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (rs prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good built⟩

end AbcNumberFields.DegreeFree
