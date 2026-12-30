import AbcConjecture.NumberFields.Vojta.Effective.Statement
import AbcConjecture.NumberFields.AllDegrees.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open NumberField Height MvPolynomial Module AbcNumberFields.V
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded Exceptional Specialises Tangent tangentJac PairBounded CoverBounded)

variable (G : ℕ → ℕ)

def FramesWith : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent ρ x v →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, tangentJac x v (a w) ≠ 0) → (∀ w, tangentJac x v (b w) ≠ 0) →
        frameSum (tangentJac x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * threshold (G g) F

def GaussWith : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, GaussHyp.Small β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent ρ x v →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ GaussHyp.Small (β ∘ .inl) (G n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, GaussHyp.blockHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, GaussHyp.blockHeight β x b +
            finrank ℚ F * threshold (G n) F

def TermsWith : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), Exceptional (G g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), Charts.logNorm w) +
      finrank ℚ F * threshold (G g) F

def HypersurfaceWith : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (G g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ finrank ℚ F * threshold (G g) F

def VojtaWith : Prop :=
  ∀ (g : ℕ) (P : AbcVojtaHyperbolicity.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : Charts.Cover P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), PairBounded g P T → CoverBounded g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + threshold (G g) F

def AllWith : Prop := FramesWith G ∧ GaussWith G ∧ TermsWith G ∧ HypersurfaceWith G ∧ VojtaWith G

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
