import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

open MvPolynomial IsogenyEstimate.G

noncomputable section

def below {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def upSet {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def sVars (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def sSet (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def rho (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def Theta (δ : ℕ) : ℕ := δ ^ 20000

def muE (δ : ℕ) : ℕ := δ ^ 28

def deltaPowTwentySeven (δ : ℕ) : ℕ := δ ^ 27

def kRel (δ : ℕ) : ℕ := 11 ^ 10 * rho δ

def HasPurePowerLeadingTerm {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ below j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def Lead {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  HasPurePowerLeadingTerm j m ∧ 0 < m.totalDegree

def shear {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def shearInv {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def xOf {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def Tri (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → Lead j (m j) ∧ (m j).totalDegree ≤ δ ∧ mvNorm (m j) ≤ 2 ^ (δ ^ 2)

def LinPair (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ mvNorm (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ mvNorm (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def IsState {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ LinPair δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ Tri z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def Generic {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ sVars z → HasDegreeAndNormLe G (Theta δ) → aeval ξ G ≠ 0

section GenericPoint

variable {Kf : Type*} [Field Kf] [CharZero Kf]

def sAlg (z : ℕ) (η : Fin 10 → Kf) : Subalgebra ℚ Kf := Algebra.adjoin ℚ (η '' sSet z)

def sField (z : ℕ) (η : Fin 10 → Kf) : IntermediateField ℚ Kf :=
  IntermediateField.adjoin ℚ (η '' sSet z)

def initialCoordinateField (z : ℕ) (η : Fin 10 → Kf) : IntermediateField ℚ Kf :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def yAt (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) : Fin 5 → Kf :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def genericQ (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) : Fin 5 → Kf :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def tAt (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) : Kf :=
  genericQ lam η 0 - yAt lam η 0

def GenPt {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (sAlg z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (sField z η) Kf ∧ Module.finrank (sField z η) Kf ≤ rho δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def IsDual (z : ℕ) (η : Fin 10 → Kf) (d : Derivation ℚ Kf Kf) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def Delta (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ upSet z, pderiv j (m j)

def uu (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) : Kf :=
  aeval η (Delta z m) * aeval (yAt lam η) (D2 ℤ) * aeval (genericQ lam η) (D2 ℤ)

def Fr (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) (k : ℕ) : Set Kf :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / uu z lam m η ^ k}

end GenericPoint

def yVar (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def qVar (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def gPoly (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * qVar i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ yVar ((D ℤ)^[j] (X i)) * (qVar 0 - yVar 0) ^ j

def E1a : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ below j →
    ∀ (L : Type) [Field L] [CharZero L] (l0 : L) (l1 : Fin n → L),
      (l0 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          l0 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          HasPurePowerLeadingTerm j (bind₁ (shear j c) G)

def E1b : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (shear j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (shearInv j c) H).totalDegree = H.totalDegree ∧
    mvNorm (bind₁ (shear j c) H) ≤ mvNorm H * (b + 1) ^ H.totalDegree ∧
    mvNorm (bind₁ (shearInv j c) H) ≤ mvNorm H * (b + 1) ^ H.totalDegree ∧
    bind₁ (shear j c) (bind₁ (shearInv j c) H) = H ∧
    bind₁ (shearInv j c) (bind₁ (shear j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (HasPurePowerLeadingTerm j' H → HasPurePowerLeadingTerm j' (bind₁ (shear j c) H)) ∧
        pderiv j' (bind₁ (shear j c) H) = bind₁ (shear j c) (pderiv j' H)

def E2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        IsState x z δ ξ lam mu m ∧ Generic z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → mvNorm (m j) ≤ 2 ^ δ) ∧
          ∀ i, mvNorm (lam i) ≤ 2 ^ δ ∧ mvNorm (mu i) ≤ 2 ^ δ

def E3a : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → IsState x z δ ξ lam mu m →
      ∃ (Kf : Type) (_ : Field Kf) (_ : CharZero Kf) (η : Fin 10 → Kf), GenPt z δ ξ m η

def E3b : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Kf : Type) [Field Kf] [CharZero Kf] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → GenPt z δ ξ m η →
      GenPt z δ (fun i => aeval ξ (shearInv j c i)) (fun i => bind₁ (shear j c) (m i))
        (fun i => aeval η (shearInv j c i))

def E4a : Prop :=
  ∀ (n z0 T' ω D0 : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → Lead j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ D0) →
    T' * (∏ j ∈ upSet (n := n) z0, ((Rel j).coeff 0).totalDegree) * (D0 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ D0 + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ upSet (n := n) z0, A j * Rel j).coeff i = 0

def E4b : Prop :=
  ∀ (n z0 T' ω D0 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → Lead j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ D0) →
    (∀ ι, mvNorm (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mvNorm ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ upSet (n := n) z0, ((Rel j).coeff 0).totalDegree) * (D0 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let Nu := Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (Nu * (2 * h + Nu))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ D0 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (Nu * (2 * h + Nu))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ upSet (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def NuRel (z δ γ : ℕ) : ℕ := (kRel δ * γ + 1) ^ z * (kRel δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def RelationCoeffBound (z δ γ β : ℕ) : ℕ := 2 ^ (NuRel z δ γ * (2 * (β * kRel δ) + NuRel z δ γ))

def E5a : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → Tri z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → mvNorm u ≤ 2 ^ β → mvNorm v ≤ 2 ^ β →
      ∃ b : Fin (kRel δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ sVars z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (RelationCoeffBound z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (kRel δ + 1), b i * u ^ (kRel δ - i.val) * v ^ i.val = ∑ j ∈ upSet z, A j * m j

def E5b : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Kf : Type) [Field Kf] [CharZero Kf] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → Tri z δ m → GenPt z δ ξ m η →
    v.totalDegree ≤ γ → mvNorm v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (kRel δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ sVars z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (RelationCoeffBound z δ γ β : ℤ)) ∧
        ∑ i : Fin (kRel δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def E5c : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Kf : Type) [Field Kf] [CharZero Kf] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → Tri z δ m → GenPt z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def RamLe : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsPrimeVal (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def E5d : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → IsState (xOf y q) z δ ξ lam mu m → Generic z δ ξ →
    ∀ (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf), GenPt z δ ξ m η →
      aeval (yAt lam η) (r0 ℤ) = 0 ∧ aeval (genericQ lam η) (r0 ℤ) = 0 ∧ tAt lam η ≠ 0 ∧
        aeval (yAt lam η) (D2 ℤ) ≠ 0 ∧ aeval (genericQ lam η) (D2 ℤ) ≠ 0 ∧ aeval η (Delta z m) ≠ 0

def E6a : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Kf : Type) [Field Kf] [CharZero Kf] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf),
    GenPt z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ Kf Kf, IsDual z η d i

def E6b : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Kf : Type) [Field Kf] [CharZero Kf] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf)
    (d : Derivation ℚ Kf Kf) (i : Fin 10),
    1 ≤ δ → Tri z δ m → GenPt z δ ξ m η → aeval η (Delta z m) ≠ 0 → i.val < z → IsDual z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (Delta z m) * d (η j) = aeval η G

def E6c : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Kf : Type) [Field Kf] [CharZero Kf] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf),
    1 ≤ δ → LinPair δ lam mu → Tri z δ m → GenPt z δ ξ m η → uu z lam m η ≠ 0 →
      (∀ k, (0 : Kf) ∈ Fr z δ lam m η k ∧
        ∀ φ ψ, φ ∈ Fr z δ lam m η k → ψ ∈ Fr z δ lam m η k →
          φ + ψ ∈ Fr z δ lam m η k ∧ -φ ∈ Fr z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ Fr z δ lam m η k → ψ ∈ Fr z δ lam m η k' → φ * ψ ∈ Fr z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → Fr z δ lam m η k ⊆ Fr z δ lam m η k') ∧
      (∀ (d : Derivation ℚ Kf Kf) (i : Fin 10), i.val < z → IsDual z η d i →
        ∀ k φ, φ ∈ Fr z δ lam m η k → d φ ∈ Fr z δ lam m η (k + 2))

def E6d : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Kf : Type) [Field Kf] [CharZero Kf] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → LinPair δ lam mu → Tri z δ m → GenPt z δ ξ m η →
    uu z lam m η ≠ 0 →
    ∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
      ∀ φ ∈ Fr z δ lam m η 20, φ ≠ 0 →
        ((-(deltaPowTwentySeven δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((deltaPowTwentySeven δ : ℕ) : ℤ) : WithTop ℤ)

def E6e : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (Kf : Type) [Field Kf] [CharZero Kf]
    (η : Fin 10 → Kf) (d : Fin 10 → Derivation ℚ Kf Kf),
    1024 ≤ δ → IsState (xOf y q) z δ ξ lam mu m → GenPt z δ ξ m η →
    (∀ i : Fin 10, i.val < z → IsDual z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (yAt lam η 0) = 0) →
      hgt (y 0) ≤ (Theta δ : ℝ)

end

end IsogenyEstimate.E
