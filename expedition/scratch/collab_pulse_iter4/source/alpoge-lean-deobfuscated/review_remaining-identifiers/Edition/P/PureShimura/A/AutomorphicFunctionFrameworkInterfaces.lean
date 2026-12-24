/- Reading edition
Defines an abstract automorphic setup consisting of a ring of functions with evaluations,
derivations, a group action, and Jacobian factors, together with Prop-valued interfaces
for analytic division, theta generation, and integrality.
-/

import P.PureShimura.V.ValuedFieldChartsAndDerivationBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusNorm
open Matrix MvPolynomial PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open Siegel2 (NonzeroScalarProportional)
open normProduct (IsBoundedIsogeny translateWitt queryKey ratMatrixToComplex)

structure gramBoundConstant where
  Y : Type
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [norm2 : IsIntegrallyClosed H]
  ev : Y → H →ₐ[ℂ] ℂ
  cm : Set Y
  den : ∀ f, (∀ y ∈ cm, ev y f = 0) → f = 0
  n : ℕ
  d : Fin n → Derivation ℂ H H
  G : Type
  [grp : Group G]
  [act : MulAction G Y]
  π : G →* (H ≃ₐ[ℂ] H)
  hPiCompat : ∀ g f y, ev (g • y) (π g f) = ev y f
  hInvariant10 : ∀ g : G, ∀ y ∈ cm, g • y ∈ cm
  j : G → H
  ch : ∀ g, ∃ A : Matrix (Fin n) (Fin n) H, A.det = j g ∧ ∀ f p, d p (π g f) = ∑ q, A p q * π g (d q f)
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
attribute [instance] gramBoundConstant.ring gramBoundConstant.dom gramBoundConstant.alg gramBoundConstant.norm2 gramBoundConstant.grp gramBoundConstant.act
namespace gramBoundConstant
variable (a : gramBoundConstant)
def HasAutomorphyWeight (A : Subgroup a.G) (w : ℕ) (f : a.H) : Prop := ∀ g ∈ A, a.j g ^ w * a.π g f = f
def firstJetDet (f : Fin (a.n + 1) → a.H) : a.H :=
  (Matrix.of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H).det
structure ExpansionTermIndex (Γ : Subgroup a.G) (w : ℕ) {κ : Type} (θ : κ → a.H) : Prop where
  op : Γ ∈ a.Op ∧ 0 < w
  full : ∀ i f, a.HasAutomorphyWeight Γ (w * i) f ↔ ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous i ∧ f = aeval θ P
  alg : ∀ y ∈ a.cm, ∀ i l, a.ev y (θ i) / a.ev y (θ l) ∈ AlgNumbers
  exists_homogeneous_form : ∀ I, ∃ Q : MvPolynomial κ AlgNumbers, Q.IsHomogeneous ((a.n + 1) * w + 1) ∧ a.firstJetDet (θ ∘ I) ^ w = aeval θ (map (algebraMap AlgNumbers ℂ) Q)
  wz : ∀ y, ∃ I, a.ev y (θ (I 0) * a.firstJetDet (θ ∘ I)) ≠ 0
def IsAdmissibleWeight3 (k : ℕ) : Prop := (∃ (Γ : _) (w r e : ℕ) (θ : Fin r → a.H), a.ExpansionTermIndex Γ w θ ∧ k = w * (e + 1)) ∧ ∀ A ∈ a.Op,
  (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → a.H), a.ExpansionTermIndex Γ w θ) ∧ ∀ w (f : Option (Fin (a.n + 1)) → a.H), (∀ o, a.HasAutomorphyWeight A w (f o)) →
    ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0
structure IsFreeSeparatingTheta (Γ : Subgroup a.G) (w : ℕ) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) : Prop
    extends a.ExpansionTermIndex Γ w θ where
  idx : ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  hOrderAux : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.HasAutomorphyWeight A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  model : Siegel2.F.ImportedModel Set.univ (fun y i => a.ev y (θ i)) 𝒯
structure CombinedMaskIndex (σ : ℂ ≃+* ℂ) (Γ : ℕ → Subgroup a.G) (ℛ : ℕ → a.Y → a.Y → Prop) : Prop where
  cof : ∀ A ∈ a.Op, ∃ N, 0 < N ∧ Γ N ≤ A
  tot : ∀ N, 0 < N → (∀ y, ∃ y', ℛ N y y') ∧ (∀ y', ∃ y, ℛ N y y') ∧
    ∀ y y', ℛ N y y' → (y ∈ a.cm ↔ y' ∈ a.cm) ∧ ∀ L, L ∣ N → ℛ L y y'
  lin : ∀ N, 0 < N → ∃ (w r : ℕ) (θ : Fin r → a.H) (B : Matrix (Fin r) (Fin r) ℂ), a.ExpansionTermIndex (Γ N) w θ ∧ B.det ≠ 0 ∧
    ∀ y y', ℛ N y y' → NonzeroScalarProportional (fun i => σ (a.ev y (θ i))) (B *ᵥ fun i => a.ev y' (θ i))
structure shareChannel (T : AuxiliaryBounds) where
  pt : ℂˣ × a.Y ≃ T.X
  g : a.G ≃* T.G
  sc : ∀ (s t : ℂˣ) y, s • pt (t, y) = pt (s * t, y)
  act : ∀ γ y, ∃ s : ℂˣ, pt (1, γ • y) = s • g γ • pt (1, y) ∧ s.1 = a.ev (γ • y) (a.j γ) ^ T.k
  op : ∀ A, A ∈ T.Op ↔ A.comap g.toMonoidHom ∈ a.Op
  can : T.IsCanonicalAction ∧ T.n = a.n
  holomorphic : ∀ b, ∃ f, ∀ y, a.ev y f = T.ev (pt (1, y)) b
  coordForm : ∀ A ∈ a.Op, ∀ i f, a.HasAutomorphyWeight A (T.k * i) f → ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R),
    (∀ e, T.extendedDegree i (b e) ∧ ∀ γ ∈ A, T.ρ (g γ) (b e) = b e) ∧ ∀ y, a.ev y f = ∑ e, c e * T.ev (pt (1, y)) (b e)
  hFinMod : ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e, a.IsFreeSeparatingTheta Γ w θ 𝒯 → T.k = w * (e + 1) →
    ∃ (m : T.termModel) (ε : m.κ ≃ (Fin (e + 1) → κ)), (∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ) ∧
      (∀ y i, T.ev (pt (1, y)) (m.z i) = ∏ l, a.ev y (θ (ε i l))) ∧ (∀ A ∈ 𝒯, A.card ≤ m.e) ∧
      (∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l) ∧
      ∃ E : Finset AlgNumbers, ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.CombinedMaskIndex σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
        (∀ y y', ℛ 1 y y' → NonzeroScalarProportional (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.IsFrobeniusMatrix σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
          ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
            ∃ s : ℂˣ, T.SingleStepContraction σ Φ A (pt (t, y)) (s • pt (t', y'))
end gramBoundConstant
def ExistsFieldConstruction : Prop := ∀ (a : gramBoundConstant) (k : ℕ), a.IsAdmissibleWeight3 k → ∃ T : AuxiliaryBounds, T.k = k ∧ Nonempty (a.shareChannel T)
def analyticDivisionProperty : Prop := ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (f b : (Fin n → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω → AnalyticOnNhd ℂ f Ω →
  AnalyticOnNhd ℂ b Ω → (∃ v ∈ Ω, b v ≠ 0) → (∀ v ∈ Ω, ∃ C : ℝ, ∀ᶠ u in nhds v, ‖f u‖ ≤ C * ‖b u‖) →
    ∃ h, AnalyticOnNhd ℂ h Ω ∧ ∀ v ∈ Ω, f v = b v * h v
def ComponentBoundsAssembly : Prop := ∀ (D D' : Datum2) d α, IsBoundedIsogeny D D' d α → ∃ j ∈ D.polynomialGrowthFunctions, j⁻¹ ∈ D.polynomialGrowthFunctions ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ (D = D' → α ≍ (1 : SquareMatrix D.n ℚ) → j = 1) ∧
  (∀ f ∈ D'.polynomialGrowthFunctions, (fun y => f (translateWitt α y)) ∈ D.polynomialGrowthFunctions) ∧ (∀ g g', D.EquivariantBasisChanges D g → D'.EquivariantBasisChanges D' g' → α * g = g' * α → ∀ y ∈ D.X,
    D'.idx5 (ratMatrixToComplex g') (translateWitt α y) * j y = j (translateWitt g y) * D.idx5 (ratMatrixToComplex g) y) ∧ ∀ (c : FunctionalTranscendence.ThetaCoordinateChange D) (c' : FunctionalTranscendence.ThetaCoordinateChange D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ),
      s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.polynomialGrowthFunctions) → ∀ y ∈ D.X, LinearGroup.chartJetDet c (fun i x => f i (translateWitt α x)) y * j y = s * LinearGroup.chartJetDet c' (f ∘ Fin.cast e) (translateWitt α y)
def ExistsThetaCoordModel : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M, 0 < M → 3 ∣ M → ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D) (m : T.termModel), Is o 1 C M m ∧
  HasLocalProductExpansion.LaurentPoly D M (C.θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin (C.r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * C.θ M y (ε i)
def modelInputsFromAnalyticInputs : Prop := ExistsFieldConstruction → analyticDivisionProperty → ComponentBoundsAssembly → ExistsJointDomainModels ∧ ExistsThetaCoordModel

def invariantIntegralityAtPrimes : Prop := ModPFrobenius.ForAllGaloisExtensions fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.EtaleIdentityChart V A → ∀ h ∈ m.A V ⊤, (∃ x, m.CoordinateFamily V x ∧ V.valuation (T.ev x h) = 1) →
  ∀ (l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.fixedPoints A) →
    (∀ x, m.CoordinateFamily V x → m.CoordinatesIn AlgNumbers x → V.valuation (T.ev x h) = 1 → ∑ i, a i * T.ev x (f i) ∈ V) → ∀ c ∈ m.χ,
      ∃ (N r : ℕ) (a' : Fin r → V) (b : Fin r → m.B V A), ∀ x,
        T.ev x (m.generatorMonomial c) ^ N * ∑ i, a i * T.ev x (f i) = ∑ i, (a' i).1 * T.ev x (b i).1
def ModularFormStatement : Prop := ∀ (T : AuxiliaryBounds) (D D' : Datum2) (o : TorsionExponents T D) α (C : D'.ThetaFamilyData) M₀ m M w, (∃ d, IsBoundedIsogeny D D' d α) → 0 < M₀ → 3 ∣ M₀ → Is o α C M₀ m →
  0 < M → 3 ∣ M → HasLocalProductExpansion.LaurentPoly D' M (C.θ M) w → ∀ A : Subgroup T.G, (∀ g, g ∈ A ↔ ∃ γ ∈ D'.level2 M, α * o.mat g = queryKey γ.1 * α) →
    ∃ (b : (Fin T.k → Fin (C.r M)) → T.R) (s : T.X → ℂ),
    (∀ I, T.extendedDegree w (b I) ∧ b I ∈ T.fixedPoints A ∧ ∀ x, s x ≠ 0 ∧ T.ev x (b I) = s x * ∏ l, C.θ M (translateWitt α (o.pr x)) (I l)) ∧
    ∀ j, ∀ f ∈ T.fixedPoints A, T.extendedDegree (w * j) f → ∃ P : MvPolynomial _ AlgNumbers, P.IsHomogeneous j ∧ f = aeval b P

end PureShimura2.FrobeniusNorm
