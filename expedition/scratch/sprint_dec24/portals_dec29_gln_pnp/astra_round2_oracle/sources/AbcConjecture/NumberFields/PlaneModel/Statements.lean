import AbcConjecture.NumberFields.PlaneModel.Main
import AbcConjecture.NumberFields.LinearHeightBound.Statement

noncomputable section
namespace AbcNumberFields.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero D

structure Curve (Ω : Type) [Field Ω] [Algebra Qb Ω] where
  t : Ω
  transcendental : Transcendental Qb t
  finite : FiniteDimensional Qb⟮t⟯ Ω
  d : Derivation Qb Ω Ω
  d_t : d t = 1

namespace Curve
variable {Ω : Type} [Field Ω] [Algebra Qb Ω] (C : Curve Ω)

def degree : ℕ := finrank Qb⟮C.t⟯ Ω
def Over (v : Place Ω) (b : Qb) (e : ℕ) : Prop := 0 < e ∧ v.1 (C.t - algebraMap Qb Ω b) = exp (-e : ℤ)
def SimplePoles : Prop := ∀ v : Place Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def Immersive (s : Ω) : Prop := IsIntegral (Algebra.adjoin Qb {C.t}) s ∧ Qb⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def kill (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end Curve

section Model
variable {K : Type} [Field K] [NumberField K]

def Sized (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop := P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def value {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure Model (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  bezout : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : Sized g (2 * δ ^ 3) Λ ∧ Sized B (2 * δ ^ 3) Λ ∧ Sized (C Δ) (2 * δ ^ 3) Λ ∧ Sized (C R) (2 * δ ^ 3) Λ

def Model.Generic {δ : ℕ} {Λ : ℝ} (M : Model K δ Λ) (i : K →+* Qb) {Ω : Type} [Field Ω] [Algebra Qb Ω] (C : Curve Ω)
    (y : Ω) : Prop :=
  value ((algebraMap Qb Ω).comp i) C.t y M.g = 0 ∧ Qb⟮C.t, y⟯ = ⊤ ∧ C.degree = M.g.natDegree
end Model

def PlaceFacts : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω),
  (∀ v : Place Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.degree) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.degree) ∧
  ∀ w : Ω, (∀ v : Place Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin Qb {C.t}) w

def LogDerivative : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω) (v : Place Ω) (b : Qb) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1 (e * (C.t - algebraMap Qb Ω b) * C.d w - j * w) < v.1 w

def PoleKilling : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω) (v : Place Ω) (b : Qb) (e N M : ℕ)
  (R : Qb[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.kill (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.kill (aeval C.t R) N M w) = v.1 w)
def PoleKillingOf : Prop := LogDerivative → PoleKilling

def Uniformiser : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : Model K δ Λ) (i : K →+* Qb)
  (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω) (y : Ω) (v : Place Ω) (b : Qb) (e : ℕ), M.Generic i C y →
    C.Over v b e → 2 ≤ e → value i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → Qb,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / value ((algebraMap Qb Ω).comp i) C.t y (.C M.Δ)) = exp (-1 : ℤ)

def Denominator : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω) (g : ℕ) (s : Ω) (S : Finset Qb), 2 ≤ g →
  Genus Ω g → C.SimplePoles → C.Immersive s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.degree ∧ ∃ l ≤ S.card * C.degree, ∀ A B : Qb[X], B ≠ 0 →
      (Algebra.norm Qb⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → 2 * C.degree < B.natDegree

def DataOf : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qb) (Ω : Type) [Field Ω] [Algebra Qb Ω]
  (C : Curve Ω) (s : Ω) (a l : ℕ) (G : (BinaryFormRing K)[X]), 1 ≤ a → 2 ≤ C.degree → Form a C.degree G → Qb⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap Qb Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : Qb[X], B ≠ 0 → (Algebra.norm Qb⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      2 * C.degree < B.natDegree) →
    Data a C.degree G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def ModelExists : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Qb) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → High (MvPolynomial.map i G) → (∀ m, AbcVojtaHyperbolicity.ht (G.coeff m) ≤ H) →
    ∃ (M : Model K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra Qb Ω) (C : Curve Ω)
      (y : Ω) (g : ℕ), M.Generic i C y ∧ C.SimplePoles ∧ 2 ≤ g ∧ Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcVojtaHyperbolicity.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, value (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcVojtaHyperbolicity.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcVojtaHyperbolicity.ht t₀)

def Numerator : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : Model K δ Λ) (i : K →+* Qb)
  (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.Generic i C y →
    Sized A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], Sized A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := value ((algebraMap Qb Ω).comp i) C.t y
      C.kill (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) = ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def GoodFunction : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : Model K δ Λ) (i : K →+* Qb)
  (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω) (y : Ω), M.Generic i C y →
    ∃ A : (𝓞 K)[X][X], Sized A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := value ((algebraMap Qb Ω).comp i) C.t y
      C.Immersive (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def GoodFunctionOf : Prop := PlaceFacts → LogDerivative → PoleKilling → Uniformiser → Numerator → GoodFunction

def CharacteristicForm : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ) (M : Model K δ Λ)
  (i : K →+* Qb) (Ω : Type) [Field Ω] [Algebra Qb Ω] (C : Curve Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.Generic i C y →
    Sized A m L → n ≤ m →
    let ev := value ((algebraMap Qb Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin Qb {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (BinaryFormRing K)[X], Form (2 * δ * m) C.degree G ∧ hG G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap Qb Ω).comp i) ![1, C.t]) (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, value (RingHom.id K) t₀ y₀ M.g = 0 →
        AbcVojtaHyperbolicity.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def PlaneData : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Qb) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → High (MvPolynomial.map i G) → (∀ m, AbcVojtaHyperbolicity.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (BinaryFormRing K)[X]) (α β : K) (lam : BinaryFormRing K), Data (28 * δ ^ 9) N G' α β lam ∧
      hG G' + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcVojtaHyperbolicity.ht (P j) ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcVojtaHyperbolicity.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcVojtaHyperbolicity.ht t)
def PlaneDataOf : Prop :=
  ModelExists → Uniformiser → GoodFunction → CharacteristicForm → Denominator → DataOf → PlaneData
def WrittenOf : Prop := PlaneData → Linear.CurveWritten → Written

end AbcNumberFields.PlaneModel
