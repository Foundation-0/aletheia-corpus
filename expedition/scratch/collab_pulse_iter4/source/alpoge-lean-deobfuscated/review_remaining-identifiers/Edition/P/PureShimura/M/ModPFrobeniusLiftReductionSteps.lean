/- Reading edition
States the reduction-mod-p steps for Hecke-type correspondences, covering integrality of
transported coordinates, dual derivation frames, p-basis criteria, Frobenius-like residue
maps and their p-th roots, and uniform integral denominators.
-/

import P.PureShimura.V.ValuedFieldChartsAndDerivationBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds

variable {T : AuxiliaryBounds} (m m' : T.termModel) (V : ValuationSubring ℂ) (p : ℕ) (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[AlgNumbers] T.R)
def finiteIndex : ℕ := (m'.Γ.comap (MulAut.conj g).toMonoidHom).relIndex m.Γ
structure CoordStepRel : Prop where
  hRelation3 : T.IsCanonicalAction ∧ TaggedIndex m V p ∧ TaggedIndex m' V p ∧ m.MonomialRadical V
  pb : encodedChartWitness s g Φ ∧ s.1 ∈ AlgNumbers ∧ V.valuation (s.1 * p ^ T.k) = 1
  le : finiteIndex m' m g⁻¹ ≤ p + 1
def BoxRow (x : T.X) : Prop := m.CoordinateFamily V x ∧ m'.CoordinateFamily V (s • g • x)
abbrev traceOrthogonalCenter : Set T.R := .range fun j => Φ (m'.z j)
def correspondence_integrality_and_places : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) V p s g Φ, CoordStepRel m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) ∧
  (∀ w, m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) → m.IsAdaptedValuation2 V w ∧ EventuallyForUniformizers V fun K π =>
    BadPrimesBound (HasCompatibleGaloisLift T K (traceOrthogonalCenter m' Φ)) (HasCompatibleGaloisLift T K (traceOrthogonalCenter m' Φ ∪ .range m.z)) w p (algToOmega T π) fun i => T.ι (m.z i)) ∧
  ∀ x, BoxRow m m' V s g x → ∃ w, m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w) ∧ ∃ i, w.valuation (T.ι (m.z i)) = 1
def valuationTransfer : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) V p s g Φ x, CoordStepRel m m' V p s g Φ → BoxRow m m' V s g x → ∀ N ∈ T.Op,
  (N.subgroupOf m'.Γ).Normal → (∀ γ ∈ N, γ ∈ m'.Γ → g⁻¹ * γ * g ∈ m.Γ) → p ∣ N.relIndex m'.Γ
variable {κ κ' : Type} [Field κ] [Field κ'] {m m' V}
def LevelFunction (r : m.A V ⊤ →+* κ) : Prop := (∀ a, r a = 0 ↔ a ∈ m.toFamily2 V ⊤) ∧ ∀ b, ∃ a a', b = r a / r a'
def intCastMatrixHom (m : T.termModel) (V : ValuationSubring ℂ) (i : m.κ) : m.A V ⊤ := ⟨m.z i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
variable (r : m.A V ⊤ →+* κ) (r' : m'.A V ⊤ →+* κ') (φ : κ' →+* κ)
def iteratedPderiv4 (j : ℕ) (b : κ) : Prop := ∃ (d : ℕ) (a a' : m.A V ⊤), T.extendedDegree (d + j) a.1 ∧ T.extendedDegree d a'.1 ∧ r a' ≠ 0 ∧ b * r a' = r a
def IsCongruenceCompatible (τ : T.R →ₐ[AlgNumbers] productCoeff T ℂ) : Prop := ∀ a', rescaleRange V (τ (Φ a'.1)) ∧ ∀ a b, φ (r' a') * r b = r a → Condition V (τ (Φ a'.1 * b.1 - a.1))
def AdditiveUnits (N : ℕ) : Prop := (∀ j, iteratedPderiv4 r 1 (φ (r' (intCastMatrixHom m' V j)))) ∧ HasSpanningSetOfCard φ.fieldRange ⊤ N ∧
  φ '' (r' '' {a | a.1 ∈ T.constantLift V ⊤}) = r '' {a | a.1 ∈ T.constantLift V ⊤}
structure CongruenceData : Prop where
  pb : encodedChartWitness s g Φ
  sum_product_of_injective_placement : ∃ w, m.IsAdaptedValuation2 V w ∧ m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w) ∧ ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1
  hgZero2 : AdditiveUnits r r' φ p
  ins : (∀ y, y ^ p ∈ φ.range) ∧ ¬ Function.Surjective φ
  int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))
  reg : ∀ γ ∈ m.Γ, ∀ γ' ∈ m'.Γ, ∀ Φ' x I τ, encodedChartWitness s (γ' * g * γ) Φ' → IsGoodPoint4 m V x I τ → m'.CoordinateFamily V (s • (γ' * g * γ) • x) →
    IsCongruenceCompatible Φ' r r' φ τ
def ForAllLevelData (P : ∀ (T : AuxiliaryBounds) (m m' : T.termModel) (V : ValuationSubring ℂ) (_ : ℕ) (κ κ' : Type) [Field κ] [Field κ'],
    (m.A V ⊤ →+* κ) → (m'.A V ⊤ →+* κ') → Prop) : Prop := ∀ T m m' V p (κ κ' : Type) [Field κ] [Field κ'] r r',
  TaggedIndex m V p → TaggedIndex m' V p → LevelFunction r → LevelFunction r' → P T m m' V p κ κ' r r'
def GramDeterminantAndGenerationBounds : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) V p s g Φ, CoordStepRel m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) →
  ∀ f, T.ι f ∈ HasCompatibleGaloisLift T ⊤ (.range m.z ∪ traceOrthogonalCenter m' Φ) → (∀ w, m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) →
    m.IsAdaptedValuation2 V w ∧ T.ι f ∈ w ∧ EventuallyForUniformizers V fun K π => ∀ y ∈ HasCompatibleGaloisLift T K (.range m.z ∪ traceOrthogonalCenter m' Φ), y ∈ w →
      ∃ a ∈ HasCompatibleGaloisLift T K (.range m.z), w.valuation (y - a) ≤ w.valuation (algToOmega T π)) →
  ∀ x I τ, IsGoodPoint4 m V x I τ → m'.CoordinateFamily V (s • g • x) → rescaleRange V (τ f)
def ValuationLowerBound2 : Prop := ForAllLevelData fun _ m m' V p _ _ _ _ r r' => ∀ s g Φ s' Φ' x x', CoordStepRel m m' V p s g Φ → CoordStepRel m' m V p s' g⁻¹ Φ' →
  BoxRow m m' V s g x → BoxRow m' m V s' g⁻¹ x' → ∃ φ, CongruenceData p s g Φ r r' φ
def HolomorphicCoordinateHeightComparison : Prop := ForAllLevelData fun T m m' V _ _ κ' _ _ r r' => ∀ (m'' : T.termModel) (TargetField2 : Type) [Field TargetField2] (r'' : m''.A V ⊤ →+* TargetField2)
  s g Φ φ x I τ Φ' (φ' : TargetField2 →+* κ') I' τ', encodedChartWitness s g Φ → IsGoodPoint4 m V x I τ → IsCongruenceCompatible Φ r r' φ τ → IsGoodPoint4 m' V (s • g • x) I' τ' →
    IsCongruenceCompatible Φ' r' r'' φ' τ' → IsCongruenceCompatible (Φ'.trans Φ) r r'' (φ.comp φ') τ
def boundedRationalInteriorBall : Prop := ForAllGaloisExtensions fun T m V _ => ∀ w, m.IsAdaptedValuation2 V w → ∀ E : Finset T.R, (∀ f ∈ E, T.ι f ∈ w) → ∃ a : m.A V ⊤,
  a ∉ m.toFamily2 V ⊤ ∧ ∀ x, (∀ i, T.ev x (m.z i) ∈ V) → V.valuation (T.ev x a.1) = 1 → ∃ γ ∈ m.Γ, ∀ f ∈ E, T.ev (γ • x) f ∈ V ∧
    (V.valuation (T.ev (γ • x) f) < 1 ↔ w.valuation (T.ι f) < 1)

def partialDeriv {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun μ => (μ i + 1) * coeff (μ + .single i 1) F
structure right2 (c : m.κ →₀ ℕ) (I : LayeredIndex m) (D : Fin (T.n + 1) → Derivation ℤ κ κ) : Prop where
  dual : (of fun i b => D i (r (intCastMatrixHom m V (I b)))) = 1
  span : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
    ∀ y, δ y = ∑ i, δ (r (intCastMatrixHom m V (I i))) * χ (D i y)
  jac : ∀ (I' : LayeredIndex m) (J J' : m.A V ⊤), J.1 = m.J I → J'.1 = m.J I' → r J' = r J * (of fun i b => D i (r (intCastMatrixHom m V (I' b)))).det ^ T.k
  eulerDerivation3 : ∀ j y, iteratedPderiv4 r j y → ∑ i, r (intCastMatrixHom m V (I i)) * D i y = j * y
  ker : ∀ y, (∀ i, D i y = 0) ↔ ∃ y', y = y' ^ p
  reg : ∀ i (a h : m.A V ⊤), h.1 = logHeight2 m c I → ∃ (N : ℕ) (b : m.A V ⊤), r h ^ N * D i (r a) = r b ∧ ∀ x τ, T.ev x h.1 ≠ 0 →
    InputCodeIndex m x I τ → τ h.1 ^ N * partialDeriv i (τ a.1) = τ b.1
def p_basis_of_dual_derivations : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) (y : Fin r → κ)
  (D : Fin r → Derivation ℤ κ κ), (of fun i b => D i (y b)) = 1 →
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) ∧
    ((∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) → ∀ x, (∀ i, D i x = 0) → ∃ x', x = x' ^ p)
def exists_dual_derivation_frame : Prop := ForAllLevelData fun T m _ V p _ _ _ _ r _ => T.IsCanonicalAction → ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = logHeight2 m c I → r h ≠ 0 → ∃ D, right2 p r c I D
def GaloisEquivThetaRatios : Prop := ForAllLevelData fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = logHeight2 m c I → ∀ b : κ,
  (∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 → (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) →
    b ∈ O) → ∃ (N : ℕ) (a : m.A V ⊤), r h ^ (N + 1) * b = r a
def ExistsIntegralTransfer : Prop := ForAllLevelData fun T m m' V _ κ κ' _ _ r r' => T.IsCanonicalAction → m.MonomialRadical V → m'.MonomialRadical V → ∀ χ : κ' →+* κ, AdditiveUnits r r' χ 1 →
  ∃ θ, θ ≠ 0 ∧ iteratedPderiv4 r 0 θ ∧ ∀ j, r.IsIntegralElem (θ * χ (r' (intCastMatrixHom m' V j)))
def TranscendenceStatement : Prop := ForAllLevelData fun T m m' V p κ κ' _ _ r r' => T.IsCanonicalAction → m.MonomialRadical V → m'.MonomialRadical V → ∀ φ : κ' →+* κ, AdditiveUnits r r' φ (p ^ T.n) →
  (∀ j l, ∃ y, φ (r' (intCastMatrixHom m' V j) / r' (intCastMatrixHom m' V l)) = y ^ p) → ∃ χ : κ' →+* κ, AdditiveUnits r r' χ 1 ∧ (∀ y, iteratedPderiv4 r' 0 y → χ y ^ p = φ y) ∧
    (∀ j, r.IsIntegralElem (χ (r' (intCastMatrixHom m' V j)))) ∧ ∀ i, (χ.comp r').IsIntegralElem (r (intCastMatrixHom m V i))
def exists_uniform_integral_denominator : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) K π s, m.IsLinearlyDisjoint K → ∃ (d : ℕ) (D : T.R), T.extendedDegree d D ∧ ∀ K' V p, K ≤ K' → m.IsLinearlyDisjoint K' →
  m.Good V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), LevelFunction r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, iteratedPderiv4 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.extendedDegree (d + j) a.1 ∧ r D' * b = r a
def detectsGradedKernel (m : T.termModel) (V : ValuationSubring ℂ) (d : ℕ) (S : Set T.X) : Prop :=
  ∀ a : m.A V ⊤, T.extendedDegree d a.1 → (∀ x ∈ S, V.valuation (T.ev x a.1) < 1) → a ∈ m.toFamily2 V ⊤
def VanishingSetReductionBound : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) (d : ℕ) (S : Set T.X), (∀ x ∈ S, m.CoordinatesIn AlgNumbers x) →
  (∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ ForAlmostAllPrimes fun _ V => detectsGradedKernel m V d S₀ ∧ ∀ x ∈ S₀, m.CoordinateFamily V x
def IsTangentDerivationFamily (m : T.termModel) (x : T.X) (v : Fin T.n → T.R →ₗ[AlgNumbers] ℂ) : Prop := (∀ i f f', v i (f * f') = T.ev x f * v i f' + T.ev x f' * v i f) ∧
  ∀ (c₀ : ℂ) (c : Fin T.n → ℂ), (∀ j, c₀ * T.ev x (m.z j) + ∑ i, c i * v i (m.z j) = 0) → c = 0
structure StructuralData (r : m.A V ⊤ →+* κ) (x : T.X) (s : Fin T.n → ℂˣ) (δ : Fin T.n → T.G) (Φ : Fin T.n → T.R ≃ₐ[AlgNumbers] T.R)
    (φ : Fin T.n → κ →+* κ) : Prop where
  pf : ∀ j, CongruenceData p (s j) (δ j) (Φ j) r r (φ j)
  fix : m.CoordinateFamily V x ∧ ∀ j, s j • δ j • x = x ∧ ∀ i, Commute (δ i) (δ j)
  tg : ∃ (v : _) (l : Fin T.n → Fin T.n → ℂ), IsTangentDerivationFamily m x v ∧ ∀ j i, (∀ f, v i (Φ j f) = l j i * v i f) ∧
    V.valuation (l j i) = if i = j then V.valuation p else 1
def frobenius_product_commutes_and_bounds : Prop := ForAllLevelData fun T m _ V p _ _ _ _ r _ => T.IsCanonicalAction → ∀ x s δ Φ φ, StructuralData p r x s δ Φ φ → (∀ i j, Commute (φ i) (φ j)) ∧
  AdditiveUnits r r (List.ofFn φ).prod (p ^ T.n) ∧ ∀ j l, ∃ y, (List.ofFn φ).prod (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) = y ^ p
def RetractionForLocalCharts : Prop := ForAllLevelData fun T m _ V p _ _ _ _ r _ => T.IsCanonicalAction → m.MonomialRadical V → ∀ x s δ Φ φ, StructuralData p r x s δ Φ φ → ∀ (d : ℕ) (D : m.A V ⊤) S,
  r D ≠ 0 → (∀ b, iteratedPderiv4 r 1 b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.extendedDegree (d + 1) a.1 ∧ r D * b = r a) → detectsGradedKernel m V (d + 2) S →
  (∀ y ∈ S, m.CoordinateFamily V y ∧ (∀ i, V.valuation (T.ev y (m.z i) ^ p - T.ev y (m.z i)) < 1) ∧
    ∀ j, ∃ γ ∈ m.Γ, ∃ γ' ∈ m.Γ, s j • (γ' * δ j * γ) • y = y) →
  ∀ j l, (List.ofFn φ).prod (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) = (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) ^ p

end PureShimura2.ModPFrobenius
