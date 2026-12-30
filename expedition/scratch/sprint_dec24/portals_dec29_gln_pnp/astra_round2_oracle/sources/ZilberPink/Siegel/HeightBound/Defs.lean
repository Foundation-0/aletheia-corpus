import ZilberPink.MumfordTateComplexity.DescentStatements
import ZilberPink.Siegel.AuxiliaryFunction.Statement
import ZilberPink.Siegel.HeightBound.ThetaConstantSystems
import ZilberPink.Siegel.HeightBound.GeometricDefs
import ZilberPink.Siegel.AuxiliaryStatements
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat)
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def Cls (a : SymplecticIntVec g) (c : LevelCharacteristic g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def Qtr (T : Finset (LevelCharacteristic g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : SymplecticIntVec g, ∃ c ∈ T, Cls a c
def TateComplexityEstimateAt (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : Pt g) k η, ThetaPointInField M k τ → House M k τ η →
  ∃ N, MumfordTateComplexityBound.HasDerivedComplexity τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def IsGoodLevelWithMarking (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, Lvl g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ Qtr T) ∧ GaloisMarkingExistsAtLevel g M ∧ TateComplexityEstimateAt g M
structure Idx (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : LevelCharacteristic g M → Fin m)
abbrev ThetaNullType (g M : ℕ) := (Finset (LevelCharacteristic g M) × LevelCharacteristic g M) ⊕ (Finset (LevelCharacteristic g M) × (LevelCharacteristic g M → ℕ) × LevelCharacteristic g M)
def IsOfThetaNullType {F : Type} [CommRing F] (I : Idx g M m) (X : ℕ) (ξ : Fin m → F) : ThetaNullType g M → Prop
  | .inl (T, c₁) => Qtr T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, Qtr T ∧ Disjoint T Z) ∧ ∃ b : SymplecticIntVec g, ∀ c, Cls b c → c ∈ Z ∨ 0 < a c
def IsThetaPointOfPair (I : Idx g M m) (c₀ : LevelCharacteristic g M) (τ τ' : Pt g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ siegel g ∧ τ' ∈ siegel g ∧ thetaNull₂ M τ c₀ ≠ 0 ∧ thetaNull₂ M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = ratio M c₀ τ c ∧ ξ (I.u' c) = ratio M c₀ τ' c
def un (l : ℕ) (c₀ : LevelCharacteristic g M) (τ : Pt g) (a : SymplecticIntVec g) : ℂ := uC (2 * l) τ a / thetaNull₂ M τ c₀
def CongPlusMinusOne (N : ℕ) (a : Mat g ℤ) : Prop := Cong N a 1 ∨ Cong N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : MatrixTensorSquare₂ g ℤ) (ω z : F) (U U' : SymplecticIntVec g → F) (O : ValuationSubring F)
def Rel (a : Mat g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def ExistsLevelRelation : Prop := ∃ γ : Sp g, CongPlusMinusOne 32 γ.1 ∧ Rel ω U U' O γ.1
def IsSkewCommutingMod (N : Mat g ℤ) : Prop := DvdEntries l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ DvdEntries l (adT N * v - v * adT N)
def HasValuationSlope (a η : SymplecticIntVec g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def QuadraticOrderCongruence (N : Mat g ℤ) (s : ℤ) (a : SymplecticIntVec g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * sp (N *ᵥ a) a) = D * l * b
def PP : ThetaNullType g M → Prop
  | .inl _ => ∃ γ : Sp g, CongPlusMinusOne 32 γ.1 ∧ Rel ω U U' O γ.1 ∧ DvdEntries l (AdjointTensor γ * v - v' * AdjointTensor γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ IsSkewCommutingMod l v N ∧ ∀ a, ∃ η D k, HasValuationSlope l z U O a η D k ∧ QuadraticOrderCongruence l N s a D k
def MM : ThetaNullType g M → Prop
  | .inl _ => ∀ γ : Sp g, CongPlusMinusOne 32 γ.1 → Rel ω U U' O γ.1 → DvdEntries l (AdjointTensor γ * v - v' * AdjointTensor γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ IsSkewCommutingMod l v N ∧ ∀ a η D k, HasValuationSlope l z U O a η D k → QuadraticOrderCongruence l N s a D k
end
def Ine (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure Gen (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : SymplecticIntVec g → L)
  j : L →+* ℂ
  (τ τ' : Pt g)
structure Gen.Ok (G : Gen g L) (I : Idx g M m) (c₀ : LevelCharacteristic g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : IsThetaPointOfPair I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = zC (2 * l) k
  sys : ∀ a, G.j (G.U a) = un l c₀ G.τ a ∧ G.j (G.U' a) = un l c₀ G.τ' a
def Gen.SpecializesSystemTo (G : Gen g L) (c₀ : LevelCharacteristic g M) (l : ℕ) (φ : L → ℂ) (τ τ' : Pt g) : Prop :=
  (∀ k, φ (G.ζ k) = zC (2 * l) k) ∧ ∀ a, φ (G.U a) = un l c₀ τ a ∧ φ (G.U' a) = un l c₀ τ' a
def Gen.K (G : Gen g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (K0 T) L :=
  IntermediateField.adjoin (K0 T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def res {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def pl {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def Thru (T : Fin (n + 1) → L) (E : IntermediateField (K0 T) L) (ev : IntegralClosureRat T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ AZ T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure Dat (I : Idx g M m) (c₀ : LevelCharacteristic g M) (t : ThetaNullType g M) (τ τ' : Pt g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : IntegralClosureRat T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : Model S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, ScaleAuxiliaryFunction.PS Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : IsThetaPointOfPair I c₀ τ τ' S
  ty : IsOfThetaNullType I X ξ t
def cw (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def hO (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev TT (g n m : ℕ) := Tot (g + g) (Option (Fin n)) (Fin m)
def t1 (q : Fib (g + g) (Fin m)) : Pt g := sym (prV false q.1)
def t2 (q : Fib (g + g) (Fin m)) : Pt g := sym (prV true q.1)
structure Cov (I : Idx g M m) (c₀ : LevelCharacteristic g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (TT g n m)) (Γ : Subgroup (Sp (g + g)))
    (ρ : Bool → Γ →* Sp g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : Size Y (hO J)
  deg : J.totalDegree ≤ Y
  cov : IsCov (intPolynomialToComplex (hO J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ AxSchanuelOnArc.HS (g + g)
  equi : ∀ γ : Γ, ∀ p ∈ S, t1 (AxSchanuelOnArc.actF γ.1 p.2) = act (ρ false γ).1 (t1 p.2) ∧
    t2 (AxSchanuelOnArc.actF γ.1 p.2) = act (ρ true γ).1 (t2 p.2)
  conn : IsConnected S
  blk : Blk S Γ ρ
  four : ∀ γ ∈ Γ, Cong 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ stab g M ∧ Cong 4 (ρ j γ).1 1
  fibreOrbitsLe₂ : FibreOrbitsLe Y S Γ
  pts : ∀ p ∈ S, IsThetaPointOfPair I c₀ (t1 p.2) (t2 p.2) p.2.2 ∧ ∃ φ : IntegralClosureRat T →+* ℂ,
    p.1 = cw (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[K0 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ IntegralClosureRat T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * intPolyEval T J) ^ k
end

def ExistsLevelQuarterTransversals : Prop := ∀ g, Lev fun M => ∃ 𝒯, Lvl g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ Qtr T
def ThetaHeightInequality : Prop := ∀ g, Lev fun M => ∃ A B : ℕ, ∀ (τ : Pt g) (k : Fld) [NumberField k] (c₀ : LevelCharacteristic g M) (y : LevelCharacteristic g M → k),
  ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = ratio M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def FewRamifiedPrimesOrSmallIdeal : Prop := ∀ g M, IsGoodLevelWithMarking g M → ∃ c : ℕ, ∀ (τ : Pt g) (k : Fld) [NumberField k] (c₀ : LevelCharacteristic g M) (y : LevelCharacteristic g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = ratio M c₀ τ c) →
  Adm' 𝔥 τ → Den (𝔥 : Set (Mat g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ Ine O σ ∧ ∃ c, σ (y c) ≠ y c) →
  Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def OneClassBound : Prop := ∀ g M m, IsGoodLevelWithMarking g M → ∃ c : ℕ, ∀ (I : Idx g M m) (c₀ : LevelCharacteristic g M) (t : ThetaNullType g M) (τ τ' : Pt g)
  (k : Fld) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : MatrixTensorSquare₂ g ℤ) (v' : ℕ → MatrixTensorSquare₂ g ℤ) (𝒬 : Finset ℕ),
  IsThetaPointOfPair I c₀ τ τ' (fun i => y i) → IsOfThetaNullType I P y t → y I.z ≠ 0 → Adm' 𝔥 τ → IsProj 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → MM l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (un l c₀ τ) (un l c₀ τ') O t) →
  Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def LevelFieldPlaceProportion : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : Idx g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  Dat I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → Adm' 𝔥 τ → IsProj 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  Small τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (Nb : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < Nb ∧ Nb ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → X ^ c < l →
    ∃ (G : Gen g L) (ev' : IntegralClosureRat T →+* ℂ) (O : ValuationSubring L), Dat I c₀ t τ τ' S X Z T ξ ev' N ∧
      G.Ok I c₀ l ξ ∧ G.SpecializesSystemTo c₀ l (val ev') τ τ' ∧ Sep T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[K0 T] L, O.valuation (σ (ξ I.z)) < 1 → ExistsLevelRelation (ξ I.ζ) G.U G.U' (pl O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[K0 T] L), B.card * K ≤ c * Module.finrank (K0 T) (G.K T ξ) ∧ Sat O B ∧
        ∀ σ : L ≃ₐ[K0 T] L, O.valuation (σ (ξ I.z)) < 1 →
          PP l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (pl O σ) t → res (G.K T ξ) σ ∈ B
end SiegelZilberPink.SiegelHeightBound
