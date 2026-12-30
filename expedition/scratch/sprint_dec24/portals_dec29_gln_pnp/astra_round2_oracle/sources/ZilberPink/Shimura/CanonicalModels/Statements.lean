import ZilberPink.Shimura.Analysis.Statements
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.CanonicalModels
open Matrix Complex Filter Topology
open SiegelZilberPink (Par)

section
variable (D : LieLatticeDatum)
abbrev DomainFunction := CoordVector D.n ℝ → ℂ
def sl (g : SquareMatrix₁₁ D.n ℝ) (k : ℕ) (f : DomainFunction D) : DomainFunction D := fun y => f (g *ᵥ y) / D.canonicalAutomorphyFactor (g.map ofReal) y ^ k
def lieDerivSlash (k : ℕ) (x : CoordVector D.n ℝ) (f : DomainFunction D) : DomainFunction D := fun y =>
  deriv (fun t : ℝ => sl D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def jet (k : ℕ) (w : List (CoordVector D.n ℂ)) (f : DomainFunction D) : DomainFunction D :=
  w.foldr (fun x f y => lieDerivSlash D k (re ∘ x) f y + I * lieDerivSlash D k (im ∘ x) f y) f
def HolAt (f : DomainFunction D) (y : CoordVector D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure GermConjugation where
  σ : ℂ ≃+* ℂ
  y : CoordVector D.n ℝ
  y' : CoordVector D.n ℝ
  h : SquareMatrix₁₁ D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.Aut D h ∧ s ≠ 0 ∧ D.pl y' * h * (D.pl y).map σ = h * (D.pl y).map σ
def IsIsoFixingDomainCentraliser (g : SquareMatrix₁₁ D.n ℚ) : Prop := D.Iso D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ cq x = 0) → g *ᵥ x = x
def IsFiniteIndexForm (k : ℕ) (f : DomainFunction D) : Prop := f ∈ D.mods ∧ ((fun γ (y : D.X) => Analysis₂.sl D γ k f y) '' D.lev 3).Finite
def IsSpanProjector (e : SquareMatrix₁₁ D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def IsEllipticFixingCMPoint (α : SquareMatrix₁₁ D.n ℚ) (y : CoordVector D.n ℝ) (x : CoordVector D.n ℚ) : Prop := IsIsoFixingDomainCentraliser D α ∧ D.IsComplexMultiplicationPoint₂ y ∧ qr α *ᵥ y = y ∧ x ∈ D.mt y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def G1 : Submonoid (SquareMatrix₁₁ D.n ℚ) := Submonoid.closure {α | ∃ y x, IsEllipticFixingCMPoint D α y x}
variable {D}
def GermConjugation.J (c : GermConjugation D) (k : ℕ) (f f' : DomainFunction D) : Prop := HolAt D f c.y ∧ HolAt D f' c.y' ∧ ∀ w : List (CoordVector D.n ℚ),
  c.σ (jet D k (w.map fun x => cc (cq x)) f c.y) = c.s ^ k * jet D k (w.map fun x => c.h *ᵥ cc (cq x)) f' c.y'
def GermConjugation.ConjugateFormFamilies (c : GermConjugation D) {κ : Type} (k : ℕ) (θ θ' : CoordVector D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def IsEmbeddingFormBasis (M k : ℕ) {r : ℕ} (θ : CoordVector D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.IsAutomorphicFormOfLevel M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.IsAutomorphicFormOfLevel M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def nr : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def ForAllEmbeddingBases (P : ∀ {D : LieLatticeDatum} (_ : ℕ) {r : ℕ}, (CoordVector D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : LieLatticeDatum) k r θ, IsEmbeddingFormBasis (D := D) 3 k θ → @P D k r θ

def ConjugateFormProperties : Prop := ∀ (D : LieLatticeDatum) (c : GermConjugation D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : GermConjugation D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : GermConjugation D, d.y = c.y' → ∃ e : GermConjugation D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, Analysis₂.IsRealDomainAutomorphism D g → ∃ d : GermConjugation D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, HolAt D f d.y' → d.J k (sl D g k f) f
def ExistsFormBasisAtMultiple : Prop := ∀ (D : LieLatticeDatum) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, IsEmbeddingFormBasis (D := D) M (k * j) (r := r) θ
def ExistsSpanProjector : Prop := ∀ D : LieLatticeDatum, ∃ e, IsSpanProjector D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, Analysis₂.IsRealDomainAutomorphism D g → g * e = e * g) ∧
  ∀ U, D.Tight U D.y₀ → D.ws U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ cq x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def CMPointTorus : Prop := ∀ (D : LieLatticeDatum) y, D.IsComplexMultiplicationPoint₂ y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ G1 D, (∀ g ∈ T, g⁻¹ ∈ T ∧ qr g *ᵥ y = y) ∧
  IsPreconnected (closure (qr '' (T : Set (SquareMatrix₁₁ D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (qr '' (T : Set (SquareMatrix₁₁ D.n ℚ)))) ∧
  ∀ V < D.mt y, ∀ O ∈ 𝓝 (1 : SquareMatrix₁₁ D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, IsEllipticFixingCMPoint D α y x ∧ qr α ∈ O
def ConjugatesGenerate : Prop := ∀ D : LieLatticeDatum, ∃ H ≤ G1 D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, IsIsoFixingDomainCentraliser D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (qr '' H)) ∧
  (∀ y, D.IsComplexMultiplicationPoint₂ y → ∀ V < D.mt y, ∀ O ∈ 𝓝 (1 : SquareMatrix₁₁ D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, IsEllipticFixingCMPoint D α y x ∧ qr α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : SquareMatrix₁₁ D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | qr g.1 ∈ O})
def NearbyFixedPoints : Prop := ∀ (D : LieLatticeDatum), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.Aut D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def LevelFinitelyGenerated : Prop := ∀ (D : LieLatticeDatum) M, 0 < M → (D.lev M).FG
def CongruenceElementMemAdjoinPow : Prop := ∀ n (γ : IntegralGL₃ n) d, 0 < d → MatrixCongruentMod₂ 3 γ.1 1 → gq γ ∈ Algebra.adjoin ℚ {gq γ ^ d}
def ConjugationCommensurability : Prop := ∀ (D : LieLatticeDatum) e (c : GermConjugation D) (Γ : Subgroup (IntegralGL₃ D.n)), IsSpanProjector D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.lev 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.lev 3, ∃ β ∈ D.lev 3, e.map ofReal * Analysis₂.zc D γ * c.h = e.map ofReal * c.h * Analysis₂.zc D β) →
  ∃ a, IsIsoFixingDomainCentraliser D a ∧ (e * qr a).map ofReal = e.map ofReal * c.h ∧ qr a *ᵥ c.y = c.y'
def FormRingProperties : Prop := ForAllEmbeddingBases fun {D} k {r} θ => ∀ j f, (IsFiniteIndexForm D (k * j) f → ∀ g, IsIsoFixingDomainCentraliser D g → IsFiniteIndexForm D (k * j) (sl D (qr g) (k * j) f)) ∧
  (IsFiniteIndexForm D (k * j) f ↔ (∀ y ∈ D.X, HolAt D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.lev 3, Γ.relIndex (D.lev 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.mods ∧ ∀ γ ∈ D.lev 3,
    (γ ∈ Γ → ∀ x ∈ D.X, Analysis₂.sl D γ (k * j) f x = f x) ∧ (Analysis₂.sl D γ (k * j) f y = f y → γ ∈ Γ)
def ConjugateGermExists : Prop := ForAllEmbeddingBases fun {D} k {_} θ => ∀ c : GermConjugation D, (∀ j f, IsFiniteIndexForm D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.ConjugateFormFamilies k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : GermConjugation D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.ConjugateFormFamilies k θ θ'
def ConjugationUniqueness : Prop := ForAllEmbeddingBases fun {D} k {_} θ => ∀ e (c d : GermConjugation D) θ', IsSpanProjector D e → (∀ i j, c.σ (e i j) = e i j) → c.ConjugateFormFamilies k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.ConjugateFormFamilies k θ θ' → ∃ β ∈ D.lev 3, d.y = act β c.y ∧
    c.h * e.map ofReal = d.h * Analysis₂.zc D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (Analysis₂.sl D β (k * j) f) f')
def ConjugateGermMonodromy : Prop := ForAllEmbeddingBases fun {D} k {_} θ => ∀ (c : GermConjugation D) θ' (S : Set (CoordVector D.n ℝ)) (ι : Type) [Fintype ι] j (f : CoordVector D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : GermConjugation D, d.σ = c.σ ∧ d.y' = x ∧ d.ConjugateFormFamilies k θ θ') → ContractibleSpace S → c.y' ∈ S → c.ConjugateFormFamilies k θ θ' →
  (∀ i, IsFiniteIndexForm D (k * j) (f · i)) → ∃ f', c.ConjugateFormFamilies (k * j) f f' ∧ ∀ x ∈ S, ∃ d : GermConjugation D, d.σ = c.σ ∧ d.y' = x ∧ d.ConjugateFormFamilies k θ θ' ∧ d.ConjugateFormFamilies (k * j) f f'
def RigidityNearCMPoint : Prop := ForAllEmbeddingBases fun {D} k {_} θ => ∀ p, D.IsComplexMultiplicationPoint₂ p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : CoordVector D.n ℝ → ι → ℂ)
  (𝒢 : Set (SquareMatrix₁₁ D.n ℚ)), (∀ i, IsFiniteIndexForm D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, IsIsoFixingDomainCentraliser D g ∧ qr g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.IsComplexMultiplicationPoint₂ q) →
  ∀ᶠ σ in nr, ∃ (c : GermConjugation D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.ConjugateFormFamilies k θ θ' ∧ c.ConjugateFormFamilies (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : GermConjugation D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.ConjugateFormFamilies k θ θ' ∧ d.ConjugateFormFamilies (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (sl D (qr g) (k * j) (f · i)) (sl D (qr g) (k * j) (f' · i))
def bl (D : LieLatticeDatum) (c : CoordVector D.n ℝ) (r : ℝ) : Set (CoordVector D.n ℝ) := {y ∈ D.X | ((D.maj c)⁻¹ * D.maj y).trace < r}
def DomainBallsContractible : Prop := ∀ (D : LieLatticeDatum), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (bl D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (bl D c r ∩ bl D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ bl D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (SquareMatrix₁₁ D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, IsIsoFixingDomainCentraliser D a ∧ qr a *ᵥ c ∈ bl D c r₀) ∧
      ∀ r ≥ r₀, bl D c (l * r) ⊆ ⋃ a ∈ 𝒜, (qr a).mulVec '' bl D c r
def ConjugationExtension : Prop := ForAllEmbeddingBases fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → IsEmbeddingFormBasis (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (CoordVector D.n ℝ), Q.Finite → (∀ q ∈ Q, D.IsComplexMultiplicationPoint₂ q) → ∀ᶠ σ in nr, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : GermConjugation D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.ConjugateFormFamilies (k * j) η fun y => A *ᵥ η y
def AlgebraicOfEventuallyFixed : Prop := ∀ z : ℂ, (∀ᶠ σ in nr, σ z = z) → IsAlgebraic ℚ z
def Alg {D : LieLatticeDatum} {r : ℕ} (θ : CoordVector D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.IsComplexMultiplicationPoint₂ y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def ExistsAlgebraicFormBasis : Prop := ∀ (D : LieLatticeDatum) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, IsEmbeddingFormBasis (D := D) M (k * j) (r := r) θ ∧ Alg θ
def ExistsConjugateForms : Prop := ForAllEmbeddingBases fun {D} k {_} θ => Alg θ → ∀ N j r' η, 0 < N → 3 ∣ N → IsEmbeddingFormBasis (D := D) N (k * j) (r := r') η → Alg η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : GermConjugation D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.ConjugateFormFamilies k θ θ ∧
    ∀ γ ∈ D.lev 3, ∀ i, c.J (k * j) (Analysis₂.sl D γ (k * j) (η · i)) (t • Analysis₂.sl D γ (k * j) (η · i))
structure IsLevelConjugation (D : LieLatticeDatum) (e : SquareMatrix₁₁ D.n ℝ) (ν : ℕ → SquareMatrix₁₁ D.n ℚ → SquareMatrix₁₁ D.n ℚ) : Prop where
  mem : ∀ N g, IsIsoFixingDomainCentraliser D g → IsIsoFixingDomainCentraliser D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.lev N, ν N' g = gq β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → IsIsoFixingDomainCentraliser D g → IsIsoFixingDomainCentraliser D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.lev N, ν N (g * g') = gq β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.lev 3, (∃ β ∈ D.lev 3, ν N (gq γ) = gq β) ∧
    ∃ β ∈ D.lev 3, ∃ β' ∈ D.lev N, ν N (gq β) = gq (β' * γ)
  ell : ∀ δ, ∀ p ∈ D.X, IsIsoFixingDomainCentraliser D δ → qr δ *ᵥ p = p → ∃ δ' h, IsIsoFixingDomainCentraliser D δ' ∧ N.Aut D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * qr δ').map ofReal * h = h * (e * qr δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.lev 3, ∃ β ∈ D.lev N,
      ν N δ = gq (β * κ) * δ' * gq κ⁻¹
def HeckeConjugation : Prop := ForAllEmbeddingBases fun {D} k {_} θ => ∀ e (c : GermConjugation D), IsSpanProjector D e → (∀ i j, c.σ (e i j) = e i j) → c.ConjugateFormFamilies k θ θ →
  (∀ y ∈ D.X, (∃ d : GermConjugation D, d.σ = c.σ ∧ d.y = y ∧ d.ConjugateFormFamilies k θ θ) ∧ ∃ d : GermConjugation D, d.σ = c.σ ∧ d.y' = y ∧ d.ConjugateFormFamilies k θ θ) →
  ∃ ν, IsLevelConjugation D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → IsIsoFixingDomainCentraliser D g → IsFiniteIndexForm D (k * j) f → D.IsAutomorphicFormOfLevel N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (sl D (qr g) (k * j) f) (sl D (qr (ν N g)) (k * j) f')
def MarkingOfLevelConjugation : Prop := ∀ (D : LieLatticeDatum) e, IsSpanProjector D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → IsLevelConjugation D e ν →
  (∀ γ ∈ D.lev 3, ∃ β ∈ D.lev (N₀ * M), ν (N₀ * M) (gq γ) = gq (β * γ)) → ∃ u : ℕ → SquareMatrix₁₁ D.n ℤ, MatrixCongruentMod₂ M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod₂ N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, MatrixCongruentMod₂ N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ cq (cz a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : SquareMatrix₁₁ D.n ℤ, MatrixCongruentMod₂ N (v * u N) 1) ∧
      ∀ γ ∈ D.lev 3, ∀ β : IntegralGL₃ D.n, 3 ∣ N → ν N (gq γ) = gq β → MatrixCongruentMod₂ N (u N * γ.1) (β.1 * u N)
def CanonicalModelImplication : Prop := F.LevelCharacterisation → F.C2 → SubvarietyGenericStructure → ConjugateFormProperties → ExistsSpanProjector → FormRingProperties → ConjugationUniqueness → ConjugateGermMonodromy → DomainBallsContractible → ExistsAlgebraicFormBasis → ExistsConjugateForms → HeckeConjugation → MarkingOfLevelConjugation →
  ∀ D : LieLatticeDatum, Nonempty D.Canon

end ShimuraZilberPink.CanonicalModels
