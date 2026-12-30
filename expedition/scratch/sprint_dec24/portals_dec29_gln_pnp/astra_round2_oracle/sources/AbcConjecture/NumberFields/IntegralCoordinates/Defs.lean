module
public import AbcConjecture.NumberFields.Foundations.UniformReduction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

def discrSize (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

def cTh (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormCoeffConst (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def integralCoordDegreeBound (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormCoeffConst k + cTh k)
def weightShift (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem one_le_discrSize (F : Type) [Field F] [NumberField F] : 1 ≤ discrSize F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrSize
  linarith

theorem integralCoordDegreeBound_pos (k : ℕ) : 0 < integralCoordDegreeBound k := by
  unfold integralCoordDegreeBound cTh
  positivity

theorem sq_le_integralCoordDegreeBound (k : ℕ) : k ^ 2 ≤ integralCoordDegreeBound k := by
  unfold integralCoordDegreeBound
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ cRel k k + normFormCoeffConst k + cTh k := by
    have : 0 < cTh k := by unfold cTh; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (cRel k k + normFormCoeffConst k + cTh k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2

structure ThetaData (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  natDeg : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  bezout : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  lpΔ : lp Δ ≤ cTh d * discrSize F
  logSizeMinpolyCoeffLe : ∀ i, lp (f.coeff i) ≤ cTh d * discrSize F
  hθ : Real.log (max 1 (house (θ : F))) ≤ cTh d * discrSize F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  logSizeCoordinateLe : ∀ x a, lp (co x a) ≤ Real.log (max 1 (house (x : F))) + cTh d * discrSize F

def homog {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def basisPlace {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def CalcVanishes (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (JetTheory.Kb p) n k' (fun i => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ' i)) τ' γ'
      (fun j _ => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (JetTheory.Kb p) (fun _ : ι => n) (auxiliaryPoint p (JetTheory.Kb p) z') G = 0

def CalcOVanishes (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (JetTheory.Kb p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, bar p _ _ (X (u j, i))) ^ g j) s,
        ev (JetTheory.Kb p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end AbcNumberFields
