import ZilberPink.Siegel.HeightBound.GeometricDefs
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev PathInterval := unitInterval

def LiftUniqueness : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e))
  (Γ : Subgroup (Sp g)), IsCov h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → Fib g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def LiftOverDisc : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e))
  (Γ : Subgroup (Sp g)), IsCov h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → Fib g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def LiftExistenceOfParts : Prop := AxSchanuelOnArc.C2e → LiftOverDisc
def CoveringHomotopyLifting : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  Cv h S → (∀ (f : C(PathInterval, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(PathInterval, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(PathInterval × PathInterval, d → ℂ)) (a c : C(PathInterval, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(PathInterval, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def RetractionOffPunctures : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → IsSeparatedBounded P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ thick P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def LineHomotopyMove : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), Cv h S → (zer h b o).Finite → IsSeparatedBounded (zer h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ thick (zer h b o) ρ, t ∉ zer h b ((1 - s) • o + s • o')) →
  JoinedIn (partOverLine S b o Set.univ) (0, q) (0, q') → JoinedIn (partOverLine S b o' (thick (zer h b o) ρ)) (0, q) (0, q')
def MoveOfParts : Prop := CoveringHomotopyLifting → RetractionOffPunctures → LineHomotopyMove
def DiscriminantOnLine : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (zer h b o).Finite ∧ (zer h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → Most h b o
def RootsInDiscs : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (zer h b o).Finite) → Most h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, IsSeparatedBounded (zer h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ thick (zer h b o) ρ, t ∉ zer h b o'
def ZLa : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), Cv h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → Most h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (partOverLine S b o Set.univ) (0, q) (0, q') → JoinedIn (partOverLine S b o' Set.univ) (0, q) (0, q')
def ZLa_of : Prop := AxSchanuelOnArc.C2o → DiscriminantOnLine → RootsInDiscs → LineHomotopyMove → ZLa
def ZLb : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def ZLc : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), Cv h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (partOverLine S b (x - b) Set.univ) (1, σ x) (0, q)
def ZLc_of : Prop := CoveringHomotopyLifting → DiscriminantOnLine → ZLc
def ZariskiLefschetzLine : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (Tot g d e))
  (Γ : Subgroup (Sp g)) (b o : d → ℂ), IsCov h S Γ → InSiegelHalfSpace S → IsPreconnected S → (∀ o, eval o D ≠ 0 → Most h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (partOverLine S b o Set.univ) (0, q) (0, q')
def ZariskiLefschetzLineOfParts : Prop := AxSchanuelOnArc.J3 → AxSchanuelOnArc.C2d → ZLa → ZLb → ZLc → ZariskiLefschetzLine

def ChainOperations : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → Steps r k a b → Steps r m a b) ∧ (Steps r k a b → Steps r m b c → Steps r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → Steps r k a b → Steps r k b a) ∧ (r a b ↔ Steps r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → Steps r k a b → Steps r' k (f a) (f b)) ∧
  (Steps (Steps r k) m a b → Steps r (m * k) a b)
def SegmentChainBound : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → Steps (IsShortStepOff P) k a (a + x * u)
def ChainAvoidingPunctures : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → IsSeparatedBounded P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ thick P ρ → C * Y ^ 2 ≤ k → Steps (IsShortStepOff P) k t 0
def TwoSegmentChainOfParts : Prop := ChainOperations → SegmentChainBound → ChainAvoidingPunctures
def SvarcMilnorGenerators : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F Th : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ Th, ∃ f ∈ F, Steps r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ Th ∧ y ∈ Th) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | Steps r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, Steps r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def SvarcMilnorGeneratorsOfParts : Prop := ChainOperations → SvarcMilnorGenerators
def LocalLiftsOnDiscs : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e))
  (Γ : Subgroup (Sp g)) (b o : d → ℂ), IsCov h S Γ → InSiegelHalfSpace S → (zer h b o).Finite → (zer h b o).Nonempty →
  ∃ σ : ℂ × Fib g e → ℂ → Fib g e, let P := zer h b o
    let el : ℂ × Fib g e → El g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × Fib g e → ℂ × Fib g e → Prop := fun p q => IsShortStepOff P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ partOverLine S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Adj (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, actF γ p.2) (q.1, actF γ q.2)) ∧
      ∀ γ ∈ Γ, Adj (el (p.1, actF γ p.2)) ((el p).map (actV γ))) ∧
    ∀ A p q, JoinedIn (partOverLine S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ partOverLine S b o A ∧ y ∈ partOverLine S b o A) p q
def LocalLiftsOnDiscsOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → LiftUniqueness → LiftOverDisc → LocalLiftsOnDiscs
def ShortGenerators : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)) (b o : d → ℂ) (ρ Y : ℝ), IsCov h S Γ → InSiegelHalfSpace S → (zer h b o).Finite →
  (zer h b o).Nonempty → IsSeparatedBounded (zer h b o) ρ → 1 ≤ Y → ((zer h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  FibreOrbitsLe Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (partOverLine S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : El g) (k : ℕ), a.ok ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | Steps Adj k a (a.map (actV γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', Steps Adj k a a' ∧ a'.β a'.c = actV γ q.1
def ShortGeneratorsOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.C2d → ChainOperations → LineHomotopyMove → ChainAvoidingPunctures → SvarcMilnorGenerators → LocalLiftsOnDiscs → ShortGenerators
end SiegelZilberPink.SiegelHeightBound
