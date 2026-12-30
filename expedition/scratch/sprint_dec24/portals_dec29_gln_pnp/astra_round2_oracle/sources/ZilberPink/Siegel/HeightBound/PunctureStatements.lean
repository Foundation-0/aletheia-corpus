import ZilberPink.Siegel.HeightBound.ShortGeneratorStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def hq (τ : Pt g) (x : SymplecticIndex g → ℝ) : ℝ := x ⬝ᵥ qf τ *ᵥ x

def HarnackDiscScalar : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) UpperHalfPlaneSet₃ →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def HarnackDiscSiegel : Prop := ∀ (g : ℕ) (a : El g), a.ok → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def HarnackDiscSiegelOfParts : Prop := AxSchanuelOnArc.J1 → AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → HarnackDiscScalar → HarnackDiscSiegel
def HodgeFormComparison : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ siegel g, (∀ (γ : Sp g) x, hq (act γ.1 τ) (spR ℝ γ *ᵥ x) = hq τ x) ∧
  (∀ B, 1 ≤ B → Bd B (cx τ) → Bd (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ siegel g,
    (∀ (B μ : ℝ) (A : Mat g ℝ), 0 ≤ μ → Bd B (cx τ) → Bd B (cx τ') → (∀ x, hq τ' (A *ᵥ x) ≤ μ ^ 2 * hq τ x) →
      Bd (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : Sp g, Eqv κ (act γ.1 τ) (act γ.1 τ')) ∧
      (∀ B, Bd B (cx τ) → Bd (κ * B) (cx τ')) ∧
      ∀ (B : ℝ) (γ : Sp g), τ' = act γ.1 τ → Bd B (cx τ) → Bd (C * B * κ) γ.1 ∧ Bd (C * B * κ) (γ⁻¹).1
def HodgeFormComparisonOfParts : Prop := L1 → L2 → HodgeFormComparison
def HarnackHalfPlaneSiegel : Prop := ∀ (g : ℕ) (β : ℂ → SymmetricCoordinateSpace g), AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ (HS g) → ∀ u₀ ∈ UpperHalfPlaneSet₃, ∀ u ∈ UpperHalfPlaneSet₃,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def HarnackHalfPlaneSiegelOfParts : Prop := HarnackDiscSiegel → HodgeFormComparison → HarnackHalfPlaneSiegel
def ChainLengthBound : Prop := ∀ (g k : ℕ) (a : El g), a.ok → (∀ b, Steps Adj k a b → b.ok ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g'), AnalyticOnNhd ℂ f (HS g) → Set.MapsTo f (HS g) (HS g') →
      (a.map f).ok ∧ Steps Adj k (a.map f) (b.map f)) ∧
  (∀ b : El g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → Adj a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* Sp g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, Steps Adj k a (a.map (actV (ρ δ)))) → Word A m γ → Steps Adj (m * (k + 1) + 1) a (a.map (actV (ρ γ)))
def ChainLengthBoundOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → ChainOperations → HarnackDiscSiegel → HodgeFormComparison → ChainLengthBound
def UnipotentOfLinearGrowth : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), DvdEntries 4 (T - 1) →
  (∀ n : ℕ, Bd (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def PeriodicMapCuspGrowth : Prop := ∀ (g m : ℕ) (β : ℂ → SymmetricCoordinateSpace g), AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ (HS g) → 0 < m →
  (∀ u ∈ UpperHalfPlaneSet₃, β (u + m) = β u) → ∃ b, Lim β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def PeriodicCuspGrowthOfParts : Prop := HarnackDiscSiegel → HodgeFormComparison → PeriodicMapCuspGrowth
def LocalMonodromyAtPuncture : Prop := ∀ (g m : ℕ) (β : ℂ → SymmetricCoordinateSpace g) (T : Sp g), AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ (HS g) → 0 < m →
  Cong 4 T.1 1 → (∀ u ∈ UpperHalfPlaneSet₃, β (u + m) = actV T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ IsSymplecticLie (T.1 - 1) ∧
    (T = 1 → ∃ b, Lim β b) ∧ (Rec β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (act T.1 (sym (β I))) ∧
    ∀ b, Lim β b → Eqv (4 * m) (sym (β I)) (sym b)
def LocalMonodromyOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → HodgeFormComparison → HarnackHalfPlaneSiegel → UnipotentOfLinearGrowth → PeriodicMapCuspGrowth → LocalMonodromyAtPuncture
def BranchPeriodicity : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (Tot g (Option d) e)) (Γ : Subgroup (Sp g)) (X r : ℝ) (y : d → ℂ), IsCov h S Γ → InSiegelHalfSpace S → FibreOrbitsLe X S Γ →
  (∀ u ∈ UpperHalfPlaneSet₃, eval (ray r y u) h ≠ 0) → (∀ u ∈ UpperHalfPlaneSet₃, ∀ q, (ray r y u, q) ∈ S → ∃ β, Branch S r y β ∧ β u = q) ∧
    ∀ β, Branch S r y β → (∀ β', Branch S r y β' → ∀ γ ∈ Γ, β' I = actF γ (β I) → ∀ u ∈ UpperHalfPlaneSet₃, β' u = actF γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ UpperHalfPlaneSet₃, β (u + m) = actF T (β u)
def BranchPeriodicityOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → AxSchanuelOnArc.C2e → LiftUniqueness → BranchPeriodicity
def NearbyLiftComparison : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e))
  (Γ : Subgroup (Sp g)) (b : d → ℂ), IsCov h S Γ → InSiegelHalfSpace S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def NearbyOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → HarnackDiscSiegel → HodgeFormComparison → NearbyLiftComparison
def IntegerRootSeparation : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def LineRestrictionSize : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), Size X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (intPolynomialToComplex h)
def NonvanishingNearHyperplane : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → Size X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (intPolynomialToComplex h) ≠ 0
def ExistsAlgIndependentPointNear : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def BasePointChoice : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → Size X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := ray r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ UpperHalfPlaneSet₃, eval (ray r y u) (intPolynomialToComplex h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → Most (intPolynomialToComplex h) b o') ∧ eval o D ≠ 0 ∧ (zer (intPolynomialToComplex h) b o).Finite ∧
    (zer (intPolynomialToComplex h) b o).Nonempty ∧ ((zer (intPolynomialToComplex h) b o).ncard : ℝ) ≤ X ∧ IsSeparatedBounded (zer (intPolynomialToComplex h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → RatPt (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def BasePointChoiceOfParts : Prop := DiscriminantOnLine → IntegerRootSeparation → LineRestrictionSize → NonvanishingNearHyperplane → BasePointChoice

def DoublingMatrixAlgebra : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → Mat g R) →ₐ[R] Mat (g + g) R, (∀ a, φ a = doublingMatrix a) ∧
    (∀ a : Bool → Mat g R, (doublingMatrix a)ᵀ = doublingMatrix fun j => (a j)ᵀ) ∧ doublingMatrix (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → Mat g R) i j p q, doublingMatrix a (Sum.map (emb i) (emb i) p) (Sum.map (emb j) (emb j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : NN (g + g), ∃ j p, x = Sum.map (emb j) (emb j) p) ∧
  ∃ φ : (Bool → Sp g) →* Sp (g + g), ∀ γ, (φ γ).1 = doublingMatrix fun j => (γ j).1
def DoublingSiegelSpace : Prop := ∀ g, (∀ j, ∃ π : SymmetricCoordinateSpace (g + g) →L[ℂ] SymmetricCoordinateSpace g, ∀ v, π v = prV j v) ∧
  (∃ ι : (Bool → SymmetricCoordinateSpace g) →L[ℂ] SymmetricCoordinateSpace (g + g), ∀ v, ι v = doublingVector v) ∧ (∀ j, Set.MapsTo (prV j) (HS (g + g)) (HS g)) ∧
  ∀ v : Bool → SymmetricCoordinateSpace g, (∀ j, prV j (doublingVector v) = v j) ∧ ((∀ j, v j ∈ HS g) → doublingVector v ∈ HS (g + g) ∧
    SiegelComplexStructureOfCoords (doublingVector v) = doublingMatrix (fun j => SiegelComplexStructureOfCoords (v j)) ∧
    (∀ (γ : Sp (g + g)) (δ : Bool → Sp g), γ.1 = doublingMatrix (fun j => (δ j).1) →
      actV γ (doublingVector v) = doublingVector fun j => actV (δ j) (v j)) ∧
    ∀ κ (v' : Bool → SymmetricCoordinateSpace g), (∀ j, v' j ∈ HS g) → Eqv κ (sym (doublingVector v)) (sym (doublingVector v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def DoublingSiegelSpaceOfParts : Prop := L1 → AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → DoublingMatrixAlgebra → DoublingSiegelSpace
def SectionPairSeparation : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (Tot g d e))
  (Γ : Bool → Subgroup (Sp g)), (∀ j, IsCov h (S j) (Γ j) ∧ InSiegelHalfSpace (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (Sp (g + g))) (ρ : Bool → Γ' →* Sp g),
    IsCov h {p | ∃ v, p.2.1 = doublingVector v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = doublingMatrix fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → Sp g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def DoublingPairOfParts : Prop := AxSchanuelOnArc.J2 → DoublingMatrixAlgebra → DoublingSiegelSpace → SectionPairSeparation
def AVG : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → Frac K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def HodgeRepTensorSquare : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : AxSchanuelOnArc.HRep g p), ∃ R' : AxSchanuelOnArc.HRep g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.dρ a = kroneckerMap (· * ·) (R.dρ a) 1 + kroneckerMap (· * ·) 1 (R.dρ a)
def HodgeRepTensorSquareOfParts : Prop := AxSchanuelOnArc.U1 → AxSchanuelOnArc.J3 → HodgeRepTensorSquare
def TensorSquareKey : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e))
  (Γ : Subgroup (Sp g)), IsCov h S Γ → InSiegelHalfSpace S → IsConnected S → ∀ Λ : Set (MatrixTensorSquare₂ g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, AdjointTensor γ * y * AdjointTensor γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (AdTensorDifference (SiegelComplexStructureOfCoords p.2.1 - SiegelComplexStructureOfCoords q.2.1) (SiegelComplexStructureOfCoords p.2.1 - SiegelComplexStructureOfCoords q.2.1)) Λ
def TensorSquareKeyImplication : Prop := AxSchanuelOnArc.HAd → HodgeRepTensorSquare → AxSchanuelOnArc.K4 → TensorSquareKey
def MonodromySplitting : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e))
  (Γ : Subgroup (Sp g)), IsCov h S Γ → InSiegelHalfSpace S → IsConnected S → ∃ Z : Mat g ℝ, (∀ γ ∈ Γ, AdR ℝ γ Z = Z) ∧
    ∀ p ∈ S, AxSchanuelOnArc.AdComb Γ (SiegelComplexStructureOfCoords p.2.1 - Z)
def MonodromySplittingOfParts : Prop := AxSchanuelOnArc.J3 → AxSchanuelOnArc.MonodromyAlgebraOfCovering → AxSchanuelOnArc.A1c → L5 → MonodromySplitting
def projectionDatum {d e : Type} (S : Set (Tot (g + g) d e)) : Set (Bool → Pt g) := (fun p j => sym (prV j p.2.1)) '' S
def FamilyOfPairsTensor : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot (g + g) d e))
  (Γ : Subgroup (Sp (g + g))) (ρ : Bool → Γ →* Sp g), IsCov h S Γ → InSiegelHalfSpace S → IsConnected S → Blk S Γ ρ →
  (∀ γ ∈ Γ, Cong 4 γ.1 1) → Fam ρ (projectionDatum S)
def FamilyOfParts : Prop := AxSchanuelOnArc.J2 → DoublingMatrixAlgebra → DoublingSiegelSpace → TensorSquareKey → MonodromySplitting → FamilyOfPairsTensor

structure Gd {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* Sp g) (𝒯 : Set (Bool → Pt g)) (A : Set G) (a : El g)
    (τ₀ : Bool → Pt g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  fam : Fam ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.ok ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, Steps Adj k a (a.map (actV (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (act (ρ j γ).1 (τ₀ j))
  est : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), Adm' 𝔥 (τ false) ∧ Den (𝔥 : Set (Mat g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def ShortMonodromy : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (Tot (g + g) (Option d) e)) (Γ : Subgroup (Sp (g + g)))
  (ρ : Bool → Γ →* Sp g), 2 ≤ X → Size X h → MvPolynomial.X none ∣ h → IsCov (intPolynomialToComplex h) S Γ → InSiegelHalfSpace S → IsConnected S →
  Blk S Γ ρ → (∀ γ ∈ Γ, Cong 4 γ.1 1) → FibreOrbitsLe X S Γ → Ari c₀ X S →
  ∃ r y n β per T A a τ₀, PunctureBranches (intPolynomialToComplex h) S Γ ρ X r y n β per T ∧ Gd c₀ ρ (projectionDatum S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : Sp g, Bd (Real.exp (X ^ c)) (cx (act α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (act (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, Lim (fun u => prV j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def ShortMonodromyOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → AxSchanuelOnArc.C2b → ChainOperations → ZariskiLefschetzLine → ShortGenerators → HodgeFormComparison → ChainLengthBound → LocalMonodromyAtPuncture → BranchPeriodicity → NearbyLiftComparison → ExistsAlgIndependentPointNear → BasePointChoice →
  DoublingSiegelSpace → FamilyOfPairsTensor → ShortMonodromy
end SiegelZilberPink.SiegelHeightBound
