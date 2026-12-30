import Mathlib
import ZilberPink.Siegel.AxSchanuel.Defs
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def U1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), MatrixAnalyticOnNhd 𝕜 f s → MatrixAnalyticOnNhd 𝕜 f' s →
    MatrixAnalyticOnNhd 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, entrywiseDirectionalDeriv 𝕜 (fun y => f y * f' y) x v = entrywiseDirectionalDeriv 𝕜 f x v * f' x + f x * entrywiseDirectionalDeriv 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), MatrixAnalyticOnNhd 𝕜 f s → ∀ v, MatrixAnalyticOnNhd 𝕜 (fun x => entrywiseDirectionalDeriv 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', entrywiseDirectionalDeriv 𝕜 (fun y => entrywiseDirectionalDeriv 𝕜 f y v) x v' = entrywiseDirectionalDeriv 𝕜 (fun y => entrywiseDirectionalDeriv 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), MatrixAnalyticOnNhd 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ MatrixAnalyticOnNhd 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → MatrixAnalyticOnNhd 𝕜 (fun x => (f x)⁻¹) s)
def U2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), MatrixAnalyticOnNhd 𝕜 f {x} → (f x).det ≠ 0 →
    entrywiseDirectionalDeriv 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * entrywiseDirectionalDeriv 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * entrywiseDirectionalDeriv 𝕜 f x v).trace
def U2_of : Prop := U1 → U2

def J1 : Prop := ∀ (g : ℕ), ∀ τ ∈ siegel g, IsComplexStructureOf τ (SiegelComplexStructure τ) ∧ IsCompatibleComplexStructure (SiegelComplexStructure τ) ∧
  ∀ a : Mat g ℝ, a.map ofReal * fromRows τ (1 : Pt g) = 0 → a = 0
def J2 : Prop := ∀ (g : ℕ), (∀ τ ∈ siegel g, sym (upperTriangleCoords τ) = τ) ∧ (∀ v : SymmetricCoordinateSpace g, upperTriangleCoords (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ HS g, actV 1 v = v) ∧ ∀ (γ : Sp g), ∀ v ∈ HS g, (den γ.1 (sym v)).det ≠ 0 ∧ actV γ v ∈ HS g ∧
    spR ℂ γ * fromRows (sym v) (1 : Pt g) = fromRows (sym (actV γ v)) (1 : Pt g) * den γ.1 (sym v) ∧
    ∀ γ' : Sp g, actV (γ' * γ) v = actV γ' (actV γ v)
def J2g : Prop := ∀ (g : ℕ) (v : SymmetricCoordinateSpace g), actV 1 v = v ∧ ∀ γ : Sp g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (actV γ) v ∧ sym (actV γ v) = act γ.1 (sym v) ∧
    spR ℂ γ * fromRows (sym v) (1 : Pt g) = fromRows (sym (actV γ v)) (1 : Pt g) * den γ.1 (sym v) ∧
    ∀ γ' : Sp g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (actV γ v)) * den γ.1 (sym v) ∧
      actV (γ' * γ) v = actV γ' (actV γ v)
def SymplecticActionOfMatrixCalculus : Prop := U1 → J2g
def J3 : Prop := ∀ (g : ℕ), IsOpen (HS g) ∧ MatrixAnalyticOnNhd ℝ (SiegelComplexStructureOfCoords (g := g)) (HS g) ∧
  ∀ γ : Sp g, AnalyticOnNhd ℂ (actV γ) (HS g) ∧ ∀ v ∈ HS g, SiegelComplexStructureOfCoords (actV γ v) = AdR ℝ γ (SiegelComplexStructureOfCoords v)
def J3_of : Prop := U1 → J1 → J2 → J3
def J4 : Prop := ∀ (g : ℕ), ∀ v ∈ HS g, ∀ w : SymmetricCoordinateSpace g,
  entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v (I • w) = -(SiegelComplexStructureOfCoords v * entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v w) ∧ entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v w ∈ pp (SiegelComplexStructureOfCoords v)
def ComplexStructureDerivativeImplication : Prop := U1 → J1 → J3 → J4
def HAd : Prop := ∀ (g : ℕ), ∃ R : HRep g (NN g × NN g),
  (∀ γ (b : Mat g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : Mat g ℝ, R.dρ a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def AdjointHodgeRepImplication : Prop := U1 → J1 → J2 → J3 → J4 → HAd
def BlockDiagonalHodgeRep : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : HRep g p), ∃ R' : HRep g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.dρ a = blockDiagonal fun _ => R.dρ a

def prj {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def logGramDet {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def K1a : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (prj H B * A * (1 - prj H B) * A).trace ∧
    ((prj H B * A * (1 - prj H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def K1 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), MatrixAnalyticOnNhd ℝ H {u0} → MatrixAnalyticOnNhd ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, entrywiseDirectionalDeriv ℝ H u w = H u * entrywiseDirectionalDeriv ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ lap (fun u => logGramDet (H u) B) u0 ∧
    (lap (fun u => logGramDet (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, entrywiseDirectionalDeriv ℝ K u0 1 * B = B * C)
def K1_of : Prop := U1 → U2 → K1a → K1
def K2a : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → lap f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    lap (fun z => f z + c * f' z) u = lap f u + c * lap f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ lap (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < lap (fun t => (‖t - a‖ ^ 2)⁻¹) u
def K2 : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ lap f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def K2_of : Prop := K2a → K2
def K3a : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f UpperHalfPlaneSet₃ → Set.MapsTo f UpperHalfPlaneSet₃ UpperHalfPlaneSet₃ → ∀ u ∈ UpperHalfPlaneSet₃,
  (f I).im / kap u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ kap u * (f I).im
def K3 : Prop := ∀ (g : ℕ), ∀ v0 ∈ HS g, ∃ C : ℝ, ∀ β : ℂ → SymmetricCoordinateSpace g, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ →
  Set.MapsTo β UpperHalfPlaneSet₃ (HS g) → β I = v0 → ∀ u ∈ UpperHalfPlaneSet₃, ∀ i j, |SiegelComplexStructureOfCoords (β u) i j| ≤ C * kap u ^ 3
def ComplexStructureGrowthOfSchwarzPick : Prop := K3a → K3

def C0 : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (w0 : d → ℂ) (y0 : ℂ),
  evP P w0 y0 = 0 → evP (Polynomial.derivative P) w0 y0 ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y w0 ∧
    y w0 = y0 ∧ (∀ᶠ w in 𝓝 w0, evP P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (w0, y0), evP P q.1 q.2 = 0 → q.2 = y q.1
def C0i : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def C1a : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)) (w0 : d → ℂ) (q0 : Fib g e), Sol U Q w0 q0 → ∃ σ : (d → ℂ) → Fib g e,
    AnalyticAt ℂ σ w0 ∧ σ w0 = q0 ∧ ∀ᶠ p in 𝓝 (w0, q0), Sol U Q p.1 p.2 → p.2 = σ p.1
def C1a_of : Prop := C0 → C0i → C1a
def C1b : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ K : Set (Fib g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 w0, ∀ q, Sol U Q w q → ∃ γ ∈ U.Γ, actF γ q ∈ K
def C1c : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → Fib g e) × Set (Fib g e)), 𝓑.Finite ∧
      (∀ w ∈ ball w0 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball w0 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball w0 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, Sol U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball w0 r, ∀ q, Sol U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, actF γ q ∈ b.2
def C1c_of : Prop := C1a → C1b → C1c
def C1 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)), IsCov Q.h (sheets U Q) U.Γ
def C1_of : Prop := J2g → C1a → C1c → C1
def C2o : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def C2a : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → ∀ p ∈ S,
    ∃ Γ0 ≤ Γ, IsCov h (connectedComponentIn S p) Γ0
def C2a_of : Prop := J2g → C2a
def C2b : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def C2b_of : Prop := C2o → C2b
def C2c : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsPreconnected S → ∀ F : Tot g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ w0 σ, ContinuousAt σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def C2c_of : Prop := J2g → C2c
def C2d : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def C2d_of : Prop := J2g → C2d
def C2e : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ →
    (∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ UpperHalfPlaneSet₃, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → Fib g e, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ β u0 = q ∧ ∀ u ∈ UpperHalfPlaneSet₃, (f u, β u) ∈ S
def C2e_of : Prop := J2g → C2d → C2e
end SiegelZilberPink.AxSchanuelOnArc
