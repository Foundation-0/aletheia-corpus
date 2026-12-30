module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.IntegralClosure

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open AbcNumberFields.SharpDiscriminant.Core MvPolynomial IntermediateField

structure FieldData (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : IntMvPolynomialIntegralClosure s
  hΘ : House X b Θ ∧ (minpoly (IntMvPolynomial s) Θ).natDegree ≤ b
  χ : IntMvPolynomialIntegralClosure s →+* ℂ
  hχ : ∀ i, χ (toInt (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → IntMvPolynomialIntegralClosure s
  hy : ∀ i, (y i : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯ ∧ House X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : IntMvPolynomialIntegralClosure s
  hζ : (ζ : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : ClosureZ s) / g₀) P = ((toInt (MvPolynomial.X j) : IntMvPolynomialIntegralClosure s) : ClosureZ s)

def PrimitiveElement (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → IntMvPolynomialIntegralClosure s), 2 ≤ X → n ≤ b → (∀ k, House X b (g k)) →
    Module.finrank (IntMvPolynomialFractionRing s) (adjoin (IntMvPolynomialFractionRing s) (Set.range fun k => (g k : ClosureZ s))) ≤ b →
    ∃ Θ : IntMvPolynomialIntegralClosure s, House X (G b) Θ ∧ (minpoly (IntMvPolynomial s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯

def FieldStage (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : State X b s r (charCoeff d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (FieldData X (G b) s d S.coords fun i => σ i x₀)

structure Representation (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : IntMvPolynomialIntegralClosure s) (f : Φ → (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯) where
  dl : IntMvPolynomial s
  δ : IntMvPolynomial s
  el : Φ → Polynomial (IntMvPolynomial s)
  small : Small X b dl ∧ Small X b δ ∧ SmallPoly X b (minpoly (IntMvPolynomial s) Θ) ∧
    ∀ φ, SmallPoly X b (el φ) ∧ SmallPoly X b (minpoly (IntMvPolynomial s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((toInt dl : IntMvPolynomialIntegralClosure s) : ClosureZ s) * (f φ : ClosureZ s) = (Polynomial.aeval Θ (el φ) : IntMvPolynomialIntegralClosure s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = coordIn _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (Θ' : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (IntMvPolynomial s) Θ).eval₂ (aeval T').toRingHom Θ' = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom Θ') →
    IsUnit ((minpoly (IntMvPolynomial s) Θ).derivative.eval₂ (aeval T').toRingHom Θ') ∧
    (∀ φ, (minpoly (IntMvPolynomial s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom Θ') = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : IntMvPolynomialIntegralClosure s →+* ℂ, χ (toInt δ) ≠ 0 → ∀ φ,
    ((minpoly (IntMvPolynomial s) (Polynomial.aeval Θ (el φ))).map (χ.comp toInt)).Separable ∧
    ∀ c, ((minpoly (IntMvPolynomial s) (Polynomial.aeval Θ (el φ))).map (χ.comp toInt)).IsRoot c →
      ∃ ϑ, ((minpoly (IntMvPolynomial s) Θ).map (χ.comp toInt)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp toInt) ϑ

def RepStage (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : IntMvPolynomialIntegralClosure s) (f : Φ → (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → House X b Θ → (minpoly (IntMvPolynomial s) Θ).natDegree ≤ b → (∀ φ, Frac X b (f φ)) →
    Nonempty (Representation X (G b) Θ f)

def frameElem {s : ℕ} {K : SubfieldZ s} {Sg : Type} (v : Sg → K) (β : Fin s → Option Sg) (i : Fin s) : K :=
  (β i).elim (coordIn K i) v

def FrameTree (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Sg : Type) [Fintype Sg] [DecidableEq Sg] (Θ : IntMvPolynomialIntegralClosure s) (𝒟 : Grad (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯)
    (v : Sg → (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯), 2 ≤ X → 0 < s → s ≤ b → House X b Θ →
    (minpoly (IntMvPolynomial s) Θ).natDegree ≤ b → (∀ a, Frac X b (v a)) →
    ∃ (S : Finset (Fin s → Option Sg)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (frameElem v β) ≠ 0 ∧ Small X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (coordIn _ (pos β)) (frameElem v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (coordIn _ (pos β)) (frameElem v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (coordIn _ (pos β)) (frameElem v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (frameElem v (par β)) * aeval (fun o => o.elim (coordIn _ (pos β)) (frameElem v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (coordIn _ (pos β)) (frameElem v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (frameElem v β))) ∧
      ∀ H : Fin s → Sg, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def SymbolTransfer : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : Symbol d, (b.base ζ x, b.base ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.grad ζ x g j, b.grad ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → Symbol d, (∀ a, (((H a).base ζ x)⁻¹, ((H a).base ζ' x')⁻¹) ∈ Γ) →
      (jacobian ζ x g H, jacobian ζ' x' g' H) ∈ Γ

def SymbolGradient : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : Symbol d) j, D j (b.base ζ x) = b.grad ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → Symbol d, (∀ a, (H a).base ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * jacobian ζ x (fun i j => D j (x i)) H

def SymbolPoly (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : Symbol d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, Small 2 (G d) P ∧ Small 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.base ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def SplittingInside : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def SpanningMinor : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def CharpolyProd : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def StateHeightOf : Prop := CharpolyProd → HoldsAbove StateHeight

def FieldStageOf : Prop :=
  CharpolyProd → ComplexPoint → HouseCalculus → HouseRoot → RootsLift → HoldsAbove PrimitiveElement →
    HoldsAbove FieldStage

def HouseCoordsOf : Prop :=
  HouseCalculus → ComplexPoint → HouseCoeff → HouseMinpoly → HoldsAbove HouseCoords

def FracCalculusOf : Prop :=
  SmallCalculus → HouseCalculus → HouseMinpoly → ChainRule → HoldsAbove FracCalculus

def ExchangeRelationOf : Prop :=
  HouseCalculus → ComplexPoint → HouseCoeff → HouseMinpoly → ChainRule → HoldsAbove ExchangeRelation

def FrameTreeOf : Prop := ChainRule → HoldsAbove ExchangeRelation → HoldsAbove FrameTree

def RepStageOf : Prop :=
  SmallCalculus → HouseCalculus → ComplexPoint → HouseRoot → RootsLift → RootLift → HouseCoeff → HouseMinpoly →
    HoldsAbove HouseCoords → HoldsAbove RepStage

def StateDescentOf : Prop :=
  SmallCalculus → HouseCalculus → ComplexPoint → HouseRoot → RootsLift → RootLift → HouseCoeff → HouseMinpoly →
    HoldsAbove StateDescent

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
