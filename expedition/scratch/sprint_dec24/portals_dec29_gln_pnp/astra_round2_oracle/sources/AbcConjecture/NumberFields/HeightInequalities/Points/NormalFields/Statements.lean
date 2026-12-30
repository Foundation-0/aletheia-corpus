import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.NormalFields

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.Relative (At height HasNormalFields Normal)
open AbcVojtaHyperbolicity (ht)
open Fintype (card)

def MulLogSlope : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  BoundedPoly g₀ 𝒮.W → BoundedPoly g₀ 𝒮.B → BoundedPoly g₀ (𝒮.A l) → QuotOfSize g₀ w ϑ → 𝒮.Regular c t ϑ →
  QuotOfSize (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.logSlope c t ϑ (Sum.elim z 0) l)

def NormalOfDirections : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), At 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : Sheet γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.coord c t ϑ = x →
  (∀ j l, 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.Spanning c t ϑ z' →
  (∀ b, 𝒮.Tangential ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.minor c t ϑ I ≠ 0 →
    (∀ j, 𝒮.logSlope c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.minor c t ϑ I') ≤ w (𝒮.minor c t ϑ I)) →
        w (𝒮.logSlope c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.minor c t ϑ I') ≤ w (𝒮.minor c t ϑ I)) →
        w (𝒮.logSlope c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  Normal 𝓛 c₀ x A (fun b l => x l * 𝒮.logSlope c t ϑ (Sum.elim (z' b) 0) l) Λ

def SolubleOrExceptional : Prop := Chevalley.Transfer → ∀ (a : ℕ) (G G' : ℕ → ℕ), Step a G G' →
  GenericWitness a G → ValidSystem a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : Sheet γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.Size ρ (G g) → 𝒮.Valid ρ c e →
  𝒮.Regular c (fun i => x (.inl (e i))) ϑ → 𝒮.coord c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, Bounded (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ ϑ₀,
    𝒮.Witness ρ c (G (G g)) z q t₀ ϑ₀ → Chevalley.Soluble Y c) →
  Exceptional (2 ^ G' g) (x ∘ .inl) ∨ Chevalley.Soluble Y (algebraMap F (AlgebraicClosure F) ∘ c)

def SmallWitness : Prop := Chevalley.SmallSolution → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (ϑ₀ : S), 𝒮.Witness ρ c n z q t₀ ϑ₀ ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  Chevalley.Soluble Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (ϑ₀ : E), 𝒮.Witness ρ (algebraMap F E ∘ c) n z q t₀ ϑ₀ ∧
    finrank F E ≤ Chevalley.eliminantSize M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ Chevalley.eliminantSize M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def traceSize (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def traceHeight (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((traceSize G g m r s : ℝ) + 2) ^ 6 *
    ((Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def LambdaBounds : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), Step a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  traceHeight G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |traceHeight G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def FieldsOfDirections : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), Step a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  At 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : Sheet γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.Size ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.Regular c t ϑ →
  𝒮.coord c t ϑ = x → QuotOfSize (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.Spanning c t ϑ z' →
  (∀ b, 𝒮.Tangential ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.minor c t ϑ I ≠ 0 →
    (∀ j, 𝒮.logSlope c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.minor c t ϑ I') ≤ w (𝒮.minor c t ϑ I)) →
        w (𝒮.logSlope c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.minor c t ϑ I') ≤ w (𝒮.minor c t ϑ I)) →
        w (𝒮.logSlope c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  HasNormalFields 𝓛 c₀ x A (G' g) Λ

def Parts : Prop := FieldsOfDirections → SolubleOrExceptional → SmallWitness → LambdaBounds →
  AbcNumberFields.Points.NormalFieldsOf

end AbcNumberFields.Extra.Points.NormalFieldsOf
