module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.TorusNormalFields
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement
public import AbcConjecture.NumberFields.Chevalley.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)

structure Sheet (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace Sheet
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def Size (g : ℕ) : Prop := card γ ≤ g ∧ BoundedPoly g 𝒮.W ∧ BoundedPoly g 𝒮.B ∧ (∀ l, BoundedPoly g (𝒮.A l)) ∧
  ∀ i, Bounded g (ρ i)

def coord (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := evalRoot c t ϑ (𝒮.A l) / evalRoot c t ϑ 𝒮.B

def Regular (t : Fin s → S) (ϑ : S) : Prop := evalRoot c t ϑ 𝒮.W = 0 ∧ evalRoot c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.coord c t ϑ l ≠ 0

def slope (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalRoot c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalRoot c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalRoot c t ϑ (Polynomial.derivative 𝒮.W)

def logSlope (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.slope c t ϑ z (𝒮.A l) / evalRoot c t ϑ (𝒮.A l) - 𝒮.slope c t ϑ z 𝒮.B / evalRoot c t ϑ 𝒮.B

def minor (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def Valid (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.Regular (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.coord (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.coord (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def Tangential (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.coord c t ϑ) (pderiv l (ρ i)) *
  (𝒮.coord c t ϑ l * 𝒮.logSlope c t ϑ (Sum.elim z 0) l) = 0

def Spanning (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.logSlope c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def Witness (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (ϑ₀ : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.Regular c t₀ ϑ₀ ∧ 𝒮.Spanning c t₀ ϑ₀ z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.Regular c' t ϑ → ∀ b, 𝒮.Tangential ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.minor c' t ϑ I ≠ 0 →
      let v := 𝒮.logSlope c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.minor c' t ϑ I' / 𝒮.minor c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end Sheet

variable (a : ℕ) (G : ℕ → ℕ)

def IntegralDegree : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def GenericWitness : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.Size ρ g → 𝒮.Valid ρ c e → 𝒮.Regular c t ϑ → AlgebraicIndependent ℚ (𝒮.coord c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ ϑ₀, 𝒮.Witness ρ c (G g) z q t₀ ϑ₀

def WitnessSystem : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, Bounded (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ ϑ₀, 𝒮.Witness ρ c n z q t₀ ϑ₀ → Chevalley.Soluble Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ ϑ₀,
        𝒮.Witness ρ c n z q t₀ ϑ₀ ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def ValidSystem : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.Size ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, Bounded (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.Valid ρ c e ∧ 𝒮.Regular c (x ∘ e) ϑ ∧ 𝒮.coord c (x ∘ e) ϑ ∘ .inl = x

def RationalWitness : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ ϑ₀,
  𝒮.Witness ρ (algebraMap ℚ E ∘ c) n z q t₀ ϑ₀ → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.Spanning (algebraMap ℚ E ∘ c) t₀ ϑ₀ (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.Regular c t ϑ → ∀ b, 𝒮.Tangential ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.minor c t ϑ I ≠ 0 → (∀ I', absAt w (𝒮.minor c t ϑ I') ≤ absAt w (𝒮.minor c t ϑ I)) →
        (∀ j, 𝒮.logSlope c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          absAt w (m₀ * 𝒮.logSlope c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def ComponentAtPoint : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : Locus σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.Size g → 𝓛.At x V A →
  let t := fun i => x (.inl (𝓛.e i))
  HasRelation (G g) (G g * 𝓛.height) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : Sheet γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.Size ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.height) ∧ 𝒮.Valid ρ c 𝓛.e ∧ 𝒮.Regular c t ϑ ∧ 𝒮.coord c t ϑ = x ∧
    QuotOfSize (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (ϑ₀ : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular (algebraMap ℚ E ∘ c) t₀ ϑ₀ →
      𝒮.Spanning (algebraMap ℚ E ∘ c) t₀ ϑ₀ (fun b k => (z b k : E)) →
        HasRelation (G g) (G g * (𝓛.height + |h|)) t ∨ 𝒮.Spanning c t ϑ fun b k => (z b k : ℚ)

def IntegralDegreeOf : Prop := Chevalley.LinearNormalisation → Size.MinpolyDegree →
  ∀ a G G', Step a G G' → IntegralDegree a G'
def GenericWitnessOf : Prop := Bertini.LogPlace → Bertini.DualDerivations → Bertini.DerivationExt →
  ∀ a G G', Step a G G' → IntegralDegree a G → GenericWitness a G'
def SystemsOf : Prop := ∀ a G G', Step a G G' → WitnessSystem a G' ∧ ValidSystem a G'
def ComponentAtPointOf : Prop := EffSharp.Adjunction.RelativeLift → ∀ a G G', Step a G G' → QuotHeight G →
  EtaleParameters a G → Generator a G → InverseInRoot G → ComponentAtPoint a G'
def NormalFieldsOf : Prop := Chevalley.Transfer → Chevalley.SmallSolution → RationalWitness → ∀ a G G', Step a G G' →
  ComponentAtPoint a G → GenericWitness a G → WitnessSystem a G → ValidSystem a G →
  NormalFields a G' fun g => 2 ^ G' g

end AbcNumberFields.V.Four
