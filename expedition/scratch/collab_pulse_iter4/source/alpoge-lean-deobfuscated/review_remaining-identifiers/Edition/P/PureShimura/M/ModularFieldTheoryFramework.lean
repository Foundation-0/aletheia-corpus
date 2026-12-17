/- Reading edition
Defines an abstract field-theoretic setup with graded rings, group actions and Taylor
expansions, plus models with étaleness, good reduction and equivariance conditions phrased
as propositions for almost all primes.
-/

import P.PureShimura.R.ReductionAndHeckeAtlasData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MatrixGroup
open Matrix MvPolynomial
open scoped Classical

abbrev AlgNumbers := algebraicClosure ℚ ℂ
def harm {X : Type} [MulAction ℂˣ X] (j : ℕ) (f : X → ℂ) : Prop := ∀ (s : ℂˣ) x, f (s • x) = s.1 ^ j * f x
structure AuxiliaryBounds where
  X : Type
  [sc : MulAction ℂˣ X]
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra AlgNumbers R]
  [norm2 : IsIntegrallyClosed R]
  ev : X → R →ₐ[AlgNumbers] ℂ
  inducedMap : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, harm j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  ind : ∀ s : Set R, LinearIndepOn AlgNumbers id s → LinearIndepOn ℂ (fun f x => ev x f) s
  Ω : Type
  [kerFixedField : Field Ω]
  [finiteDim2 : Algebra R Ω]
  [rescaleUnit : IsFractionRing R Ω]
  F : Type
  [instField8 : Field F]
  φ : F →+* Ω
  mem_const_range_iff : ∀ a, a ∈ φ.range ↔ ∃ (j : ℕ) (f g : R), harm j (ev · f) ∧ harm j (ev · g) ∧ a = algebraMap R Ω f / algebraMap R Ω g
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  stabilizer_proj_eq_of_cond_indep : ∀ (g : G) (s : ℂˣ) (x : X), g • s • x = s • g • x
  ρ : G →* (R ≃ₐ[AlgNumbers] R)
  ev_smul_action : ∀ g f x, ev (g • x) (ρ g f) = ev x f
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
  exists_finite_valuation_conditions : ∀ f, ∃ A ∈ Op, ∀ g ∈ A, ρ g f = f
  n : ℕ
  k : ℕ
  kpos : 0 < k
  d : Module.Basis (Fin n) F (Derivation ℤ F F)
  ν : R
  hNeZeroUnit : ν ≠ 0 ∧ harm 1 (ev · ν)
  h : Fˣ
attribute [instance] AuxiliaryBounds.sc AuxiliaryBounds.ring AuxiliaryBounds.dom AuxiliaryBounds.alg AuxiliaryBounds.norm2 AuxiliaryBounds.kerFixedField AuxiliaryBounds.finiteDim2 AuxiliaryBounds.rescaleUnit AuxiliaryBounds.instField8 AuxiliaryBounds.grp AuxiliaryBounds.act
namespace AuxiliaryBounds
variable (T : AuxiliaryBounds)
abbrev ι : T.R →+* T.Ω := algebraMap _ _
abbrev extendedDegree (j : ℕ) (f : T.R) : Prop := harm j (T.ev · f)
def detPowerForm (t : Fin T.n → T.F) : T.Ω := T.ι T.ν * T.φ (T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k)
def ext (Φ : T.R ≃+* T.R) : T.Ω ≃+* T.Ω := IsFractionRing.ringEquivOfRingEquiv Φ
def IsFrobeniusMatrix (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) : Prop := (∀ (a : AlgNumbers) x, T.ev x (Φ (algebraMap AlgNumbers _ a)) = σ a) ∧
  (∀ j f, T.extendedDegree j f → T.extendedDegree j (Φ f)) ∧ ∀ t t' : Fin T.n → T.F, (∀ b, T.φ (t' b) = T.ext Φ (T.φ (t b))) → T.detPowerForm t' = T.ext Φ (T.detPowerForm t)
def IsCanonicalAction : Prop := ∀ g, T.IsFrobeniusMatrix (.refl ℂ) (T.ρ g).toRingEquiv
def fixedPoints (A : Subgroup T.G) : Set T.R := {f | ∀ g ∈ A, T.ρ g f = f}
def SingleStepContraction (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) (A : Subgroup T.G) (x x' : T.X) : Prop := ∀ f ∈ T.fixedPoints A, T.ev x' (Φ f) = σ (T.ev x f)
def IsLocalExpansion (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (τ : T.R →ₐ[AlgNumbers] MvPowerSeries (Fin T.n) ℂ) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev x f) ∧ τ t₀ = .C (T.ev x t₀) ∧ ∀ b, τ (t b) = .C (T.ev x (t b)) + .X b
structure termModel where
  κ : Type
  [fin : Fintype κ]
  z : κ → T.R
  hOneLeZ2 : ∀ i, T.extendedDegree 1 (z i)
  Γ : Subgroup T.G
  op : Γ ∈ T.Op ∧ ∀ A ∈ T.Op, A.relIndex Γ ≠ 0
  full : ∀ f, f ∈ T.fixedPoints Γ ↔ f ∈ Algebra.adjoin AlgNumbers (Set.range z)
  free : ∀ g ∈ Γ, ∀ (x : T.X) (s : ℂˣ), g • x = s • x → g = 1
  sep : ∀ A ∈ T.Op, A ≤ Γ → ∀ x x', T.SingleStepContraction (.refl ℂ) (.refl _) A x x' → ∃ g ∈ A, x' = g • x
  e : ℕ
  χ : Finset (κ →₀ ℕ)
  mapSub : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  periodPoints2 : ∀ w : κ → ℂ, (∃ x, w = fun i => T.ev x (z i)) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ AlgNumbers, aeval z P = 0 → aeval w P = 0
  J : (Fin (T.n + 1) → κ) → T.R
  jac : ∀ I (t : Fin T.n → T.F), (∀ b, T.φ (t b) = T.ι (z (I b.succ)) / T.ι (z (I 0))) →
    T.ι (J I) = T.ι (z (I 0)) ^ (T.k * (T.n + 1)) * T.detPowerForm t
  hJMem5 : ∀ I, J I ∈ T.fixedPoints Γ
  theta_tangent_eq_zero_of_proportional : ∀ x, ∃ I, T.ev x (z (I 0) * J I) ≠ 0 ∧ ∃! τ, T.IsLocalExpansion x (z (I 0)) (fun b => z (I b.succ)) τ
attribute [instance] termModel.fin
variable {T} (m : T.termModel) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ)
def termModel.generatorMonomial (c : m.κ →₀ ℕ) : T.R := c.prod fun i j => m.z i ^ j
def constantLift (T : AuxiliaryBounds) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring T.R :=
  ((V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap AlgNumbers ℂ)).map (algebraMap AlgNumbers T.R)
def termModel.A : Subring T.R := .closure ((T.constantLift V K : Set T.R) ∪ Set.range m.z)
def termModel.MonomialRadical : Prop := ∀ i, ∃ (N : ℕ) (a : (m.κ →₀ ℕ) → m.A V ⊤), m.z i ^ N = ∑ c ∈ m.χ, (a c).1 * m.generatorMonomial c
def termModel.toFamily2 : Ideal (m.A V K) := .span {a | ∃ b : AlgNumbers, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap AlgNumbers T.R b}
def termModel.B (A : Subgroup T.G) : Subring T.R := .closure {f | f ∈ T.fixedPoints A ∧ IsIntegral (m.A V ⊤) f}
def termModel.CoordinateFamily (x : T.X) : Prop := (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, V.valuation (T.ev x (m.generatorMonomial c)) = 1
def termModel.sameValueAt (A : Subgroup T.G) (x x' : T.X) : Prop := m.CoordinateFamily V x ∧ m.CoordinateFamily V x' ∧ ∀ f ∈ m.B V A, V.valuation (T.ev x f - T.ev x' f) < 1
def termModel.EtaleIdentityChart (A : Subgroup T.G) : Prop := ∃ l : m.A V ⊤ ≤ m.B V A, ∀ c ∈ m.χ, ∀ a : m.A V ⊤, a.1 = m.generatorMonomial c →
  (Localization.awayMap (Subring.inclusion l) a).Etale ∧ (Localization.awayMap (Subring.inclusion l) a).Finite
def termModel.IsAdaptedValuation2 (w : ValuationSubring T.Ω) : Prop := ∀ a : m.A V ⊤, T.ι a.1 ∈ w ∧ (w.valuation (T.ι a.1) < 1 ↔ a ∈ m.toFamily2 V ⊤)
def termModel.IsLinearlyDisjoint : Prop := FiniteDimensional ℚ K ∧ ∀ s : Set T.R, s ⊆ m.A ⊤ K → LinearIndepOn (T.constantLift ⊤ K) id s → LinearIndepOn AlgNumbers id s
def termModel.CoordinatesIn (x : T.X) : Prop := ∀ i, T.ev x (m.z i) ∈ K
structure termModel.Good (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ) (p : ℕ) : Prop where
  exists_poly_derivation_extends : V.valuation p < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V
  paired_common_condition_proof : (m.toFamily2 V ⊤).IsPrime
  scaleChain : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.constantLift V K' ≤ m.A V K'), a.1 = m.generatorMonomial c →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth
  gen : (∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K), m.generatorMonomial c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)
  ratIndicator : ∃ x, m.CoordinateFamily V x
  intervalProjection2 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.constantLift V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
    a.1 = m.generatorMonomial c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale
  theta_congruence_up_to_sign : ∃ S, LinearIndepOn AlgNumbers id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.constantLift V K') S
  noether_normalization2 : let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    let A₀ := Subring.closure ((T.constantLift V K : Set T.R) ∪ Set.range x)
    AlgebraicIndependent AlgNumbers x ∧ (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤,
      D.1 = Polynomial.aeval (∑ i, s i • m.z i) (minpoly A₀ (∑ i, s i • m.z i)).derivative →
        D ∉ m.toFamily2 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {∑ i, s i • m.z i}
def ForAlmostAllPrimes (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def termModel.EquivariantBasisChanges (m' : T.termModel) (g : T.G) : Prop := (∀ f, T.ρ g f ∈ m'.B V ⊥ ↔ f ∈ m.B V ⊥) ∧ ∀ x, m'.CoordinateFamily V (g • x) ↔ m.CoordinateFamily V x
def termModel.ScaledMembership (m' : T.termModel) (p : ℕ) (g : T.G) (x : T.X) (w : ℤ) : Prop :=
  m.CoordinateFamily V x ∧ ∃ s : ℂˣ, V.valuation s.1 = V.valuation p ^ (-w) ∧ m'.CoordinateFamily V (s • g • x)
end AuxiliaryBounds

structure TorsionExponents (T : AuxiliaryBounds) (D : Datum2) where
  pr : T.X → Vec2 D.n ℝ
  mat : T.G →* SquareMatrix D.n ℚ
  im : Set.range pr = D.X ∧ ∀ x x', pr x = pr x' ↔ ∃ s : ℂˣ, x' = s • x
  inj : Function.Injective mat ∧ ∀ α, α ∈ Set.range mat ↔ ∃ d, normProduct.IsBoundedIsogeny D D d α
  eqv : ∀ g x, pr (g • x) = normProduct.translateWitt (mat g) (pr x)
  op : ∀ A, A ∈ T.Op ↔ ∃ M, 0 < M ∧ ∀ g, ∀ γ ∈ D.level2 M, mat g = normProduct.queryKey γ.1 → g ∈ A
  can : T.IsCanonicalAction ∧ T.n = complexDimension2 D.L D.y₀
  sec : Vec2 D.n ℝ → T.X
  sc : ∀ y ∈ D.X, pr (sec y) = y ∧ ∀ g, ∃ s : ℂˣ, sec (normProduct.translateWitt (mat g) y) = s • g • sec y ∧ s.1 = D.idx5 (normProduct.ratMatrixToComplex (mat g)) y ^ T.k
  coordForm : ∀ M j (f : Vec2 D.n ℝ → ℂ), 0 < M → (D.IsAutomorphicForm M (T.k * j) f ↔ ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R), (∀ i, T.extendedDegree j (g i) ∧
    ∀ a, ∀ γ ∈ D.level2 M, mat a = normProduct.queryKey γ.1 → T.ρ a (g i) = g i) ∧ ∀ y ∈ D.X, f y = ∑ i, c i * T.ev (sec y) (g i))
structure Is {T : AuxiliaryBounds} {D D' : Datum2} (o : TorsionExponents T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.ThetaFamilyData) (M : ℕ) (m : T.termModel) : Prop where
  level2 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D'.level2 M, α * o.mat g = normProduct.queryKey γ.1 * α
  hVertical : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → Fin (C.r M))), (∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ M (normProduct.translateWitt α (o.pr x)) (e i j)) ∧
    (∀ A ∈ C.𝒯 M, A.card ≤ m.e) ∧ ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, e i j = l
  positivePowerValues_transport : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u, σ ζ = ζ → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → ∃ Φ, T.IsFrobeniusMatrix σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.level2 N, α * o.mat g = normProduct.queryKey γ.1 * α → g ∈ A) → ∀ x x' v,
      C.GaloisCompatibleData σ (normProduct.translateWitt α (o.pr x)) (normProduct.translateWitt α (o.pr x')) v → sameValueAt (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.SingleStepContraction σ Φ A x (s • x')
def ExistsJointDomainModels : Prop := ∀ (D : Datum2) (l : ℕ) (D' : Fin l → Datum2) (C : ∀ i, (D' i).ThetaFamilyData) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ),
  0 < l → (∀ i, (∃ d, normProduct.IsBoundedIsogeny D (D' i) d (α i)) ∧ 0 < M i ∧ 3 ∣ M i) → ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D), ∀ i, ∃ m, Is o (α i) (C i) (M i) m

open AuxiliaryBounds
def ReductionDenominatorBound : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel), ∃ K₀ π s, m.IsLinearlyDisjoint K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
  m.IsLinearlyDisjoint K ∧ ForAlmostAllPrimes fun p V => m.Good V K π s p
def EtaleCriterionStatement : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) V K π s (p : ℕ), p.Prime → m.IsLinearlyDisjoint K → m.Good V K π s p → ∀ A ∈ T.Op, A ≤ m.Γ →
  (A.subgroupOf m.Γ).Normal → (¬ p ∣ A.relIndex m.Γ ∨ ∃ x I τ, m.CoordinateFamily V x ∧ m.CoordinatesIn AlgNumbers x ∧ V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧
    T.IsLocalExpansion x (m.z (I 0)) (fun b => m.z (I b.succ)) τ ∧ ∀ f ∈ m.B V A, ∀ a, MvPowerSeries.coeff a (τ f) ∈ V) → m.EtaleIdentityChart V A
def ConjugateChartsEquivariant : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) V K π s π' s' (p : ℕ) g, T.IsCanonicalAction → p.Prime → m.IsLinearlyDisjoint K → m'.IsLinearlyDisjoint K → m.Good V K π s p →
  m'.Good V K π' s' p → ∀ A ∈ T.Op, A ≤ m.Γ → A.map (MulAut.conj g).toMonoidHom ≤ m'.Γ → m.EtaleIdentityChart V A →
    m'.EtaleIdentityChart V (A.map (MulAut.conj g).toMonoidHom) → (∀ x, (∃ s : ℂˣ, m.CoordinateFamily V (s • x)) ↔ ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x)) → m.EquivariantBasisChanges V m' g
def FrameChartExistence : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) V K π s (p : ℕ), p.Prime → m.IsLinearlyDisjoint K → m.Good V K π s p → m.MonomialRadical V → ∀ A ∈ T.Op, A ≤ m.Γ →
  m.EtaleIdentityChart V A → ∀ w w', m.IsAdaptedValuation2 V w → m.IsAdaptedValuation2 V w' → ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → w'.valuation (T.ι f) < 1

end PureShimura2.MatrixGroup
