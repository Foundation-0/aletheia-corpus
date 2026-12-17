/- Reading edition
Defines coefficient filtrations, weighted monomial windows and chart substitutions, then
specifies the expansion, counting and evaluation conditions needed to construct auxiliary
polynomials.
-/

module
public import P.Arithmetic.F.FilteredChartAuxiliaryPolynomialsPart2
public import Q.SpecialSubvarieties.W.WittVectorFilteredDegreeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def WittCoeffFiltrationBound2 {S : Type} [CommRing S] (Φ : Filtration2 S) (α : ℕ) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def SlopedWittFiltrationProperties : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : Filtration2 S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : Filtration2 (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ WittCoeffFiltrationBound2 p Φ α γ m a) ∧
  (∀ γ a, HasWittDegreeBound Φ γ m a → WittCoeffFiltrationBound2 p Φ α γ m a ∧ (a.coeff 0 = 0 → WittCoeffFiltrationBound2 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, WittCoeffFiltrationBound2 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def FilteredTaylorEstimate : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ] (c : Λ →+* W)
  (Ψ : Filtration2 W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def WittSuccessorCoeffFormula : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ] [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
    (eval₂ c (fun i => EquivariantBasisChanges.translateWitt j (a i)) P).coeff (j + 1)

def WittCoeffFormulaOfTaylorEstimate : Prop := FilteredTaylorEstimate → WittSuccessorCoeffFormula p

def chartRowPenalty {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def coefficientFiltrationLevel {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (chartVariableWeight p) b + ∑ i, (chartRowPenalty g i₀ i : ℤ) * Finsupp.weight (rowPrimePowerWeight p i) b

def HasChartCoefficientBound {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ)
    (Q : ChartPolynomial R s m) : Prop :=
  ∀ b, (coefficientFiltrationLevel p g α i₀ x b < 0 → Q.coeff b = 0) ∧ Q.coeff b ∈ Φ.F (coefficientFiltrationLevel p g α i₀ x b).toNat

def ChartPolynomialFiltrationProperties : Prop := ∀ (s H m g α : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtrationScore K R s H) (i₀ : Fin s),
  ∃ Ψ : Filtration2 (ChartPolynomial R s m), Monotone Ψ.F ∧ (∀ x Q, Q ∈ Ψ.F x ↔ HasChartCoefficientBound p K Φ g α i₀ x Q) ∧
    (∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D) ∧
    ∀ v : Fin s × Fin m, X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))

def WittRootCoefficientRepresentation : Prop := ∀ (s g H m : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtrationScore K R s H) (y : R)
  (ξ : Fin s → R) (E : ImplicitChartRelation p K Φ g y ξ), 0 < g → ∃ η : Fin m → ChartPolynomial R s m,
    (∀ α ≥ 8 * g, ∀ j : Fin m, HasChartCoefficientBound p K Φ g α E.i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (E.M' ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
      (∀ j ≤ m, (evalWittPolynomial2 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j)

def ImplicitExpansionOfFiltrationInputs : Prop := SlopedWittFiltrationProperties p → FilteredTaylorEstimate → WittSuccessorCoeffFormula p → ChartPolynomialFiltrationProperties p K → WittRootCoefficientRepresentation p K

def InChartWeightWindow {s m : ℕ} (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧ w₀ ≤ Finsupp.weight (chartVariableWeight p) b + y * p ^ m

def scaledRowSubstitution {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → ChartPolynomial R s m) (M' : R) (N : ℕ)
    (Q : ChartPolynomial R s m) : ChartPolynomial R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

def ChartSubstitutionBounds : Prop := ∀ (s H m g l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtrationScore K R s H)
  (i₀ : Fin s) (M M' : R) (η : Fin m → ChartPolynomial R s m) (Q : ChartPolynomial R s m), M * M' = 1 → M ∈ Φ.F g → M' ∈ Φ.F g →
  (∀ α ≥ 8 * g, ∀ j : Fin m, HasChartCoefficientBound p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
    (C (M' ^ p ^ ((j : ℕ) + 1)) * η j)) →
  (∀ b ∈ Q.support, InChartWeightWindow p l c w₀ b) → (∀ b, Q.coeff b ∈ Φ.F D) →
  WeightedDegeneration (chartVariableWeight p) w₀ (scaledRowSubstitution i₀ η M' (l * p ^ m) Q) ∧
    ∀ y ≥ c, ∀ b, InChartWeightWindow p l y w₀ b → (scaledRowSubstitution i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.F (D + 25 * g * s * y * p ^ m)

def ChartBoundsOfPolynomialFiltration : Prop := ChartPolynomialFiltrationProperties p K → ChartSubstitutionBounds p K

def normalizeChartVariables {R : Type} [CommRing R] {s m : ℕ} (ξ compositeMap : Fin s → R) (N : ℕ) (Q : ChartPolynomial R s m) : ChartPolynomial R s m :=
  C ((∏ i, compositeMap i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

def ChartNormalizationProperties : Prop := ∀ (s H m l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtrationScore K R s H)
  (ξ compositeMap : Fin s → R) (Q : ChartPolynomial R s m),
  (∀ i, ξ i * compositeMap i = 1 ∧ ξ i ∈ Φ.F 1 ∧ compositeMap i ∈ Φ.F 1) → (∀ b ∈ Q.support, InChartWeightWindow p l c w₀ b) →
  (∀ b, Q.coeff b ∈ Φ.F D) →
  WeightedDegeneration (chartVariableWeight p) w₀ (normalizeChartVariables p ξ compositeMap (l * p ^ m) Q) ∧
    (∀ b, (normalizeChartVariables p ξ compositeMap (l * p ^ m) Q).coeff b ∈ Φ.F (D + s * c * p ^ m)) ∧
    ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
      f (∏ i, ξ i) ^ (l * p ^ m) *
        eval₂ f (fun v => x v * f (compositeMap v.1) ^ p ^ ((v.2 : ℕ) + 1)) (normalizeChartVariables p ξ compositeMap (l * p ^ m) Q)

def PowerSubstitutionPreservesFiltration : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : ChartPolynomial R s m),
  (∀ N, WeightedDegeneration (chartVariableWeight p) N Q → WeightedDegeneration (chartVariableWeight p) N (wittPowerSubstitution p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (wittPowerSubstitution p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A), eval₂ f v' (wittPowerSubstitution p R m e i₀ Q) =
    eval₂ f (fun v => ((zeroPaddedWittVector p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else zeroPaddedWittVector p 1 fun j => v' (v.1, j)) : WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def chartWeightSeries {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (chartVariableWeight p) b else 0

def ChartWeightNormalization : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def ChartWeightUpperTailBound : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * chartWeightSeries p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
      4 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)

def ChartWeightLowerTailBound : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * chartWeightSeries p (m := 2 ^ l) x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)

def ChartWeightSeriesBounds : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * chartWeightSeries p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
      4 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * chartWeightSeries p (m := 2 ^ l) x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)

def ChartWindowCountingBound : Prop := ∀ (s g n₀ l c' : ℕ), 0 < s → 0 < g → 0 < n₀ → 2 * 2 ^ l ≤ p →
  100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | InChartWeightWindow p l y w₀ b ∧ ¬ InChartWeightWindow p l (y - 1) w₀ b}.ncard *
        (52 * g * s ^ 2 * y * p ^ m) ^ s) +
      ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
        (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (rowPrimePowerWeight p i₀) b}.ncard * (52 * g * s ^ 2 * c * p ^ m) ^ s) <
    {b : Fin s × Fin m →₀ ℕ | InChartWeightWindow p l c w₀ b}.ncard * (p ^ m + 1) ^ s

def WindowCountingOfTailBounds : Prop := ChartWeightSeriesBounds p → ChartWindowCountingBound p

def StagedCommonKernelExistence : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R), (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

def iterateChartSubstitution {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ} {Φ : filtrationScore K R s H} {B : Type}
    [DecidableEq B] (𝒯 : FilteredChartTree p K Φ g B) (η : B → Fin m → ChartPolynomial R s m) (N : ℕ) (Q₀ : ChartPolynomial R s m) :
    ℕ → B → ChartPolynomial R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      scaledRowSubstitution (𝒯.pos β) (η β) (𝒯.E β h).M' N (iterateChartSubstitution 𝒯 η N Q₀ n (𝒯.par β))

def ChartTreeEvaluationIdentity : Prop := ∀ (s g H m N : ℕ) (B R : Type) [DecidableEq B] [CommRing R] [Algebra K R]
  (Φ : filtrationScore K R s H) (𝒯 : FilteredChartTree p K Φ g B) (η : B → Fin m → ChartPolynomial R s m),
  (∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
      (x : Fin s → WittVector p A), Y.coeff 0 = f (𝒯.ξ (𝒯.par β) (𝒯.pos β)) → (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (evalWittPolynomial2 p K (fun o : Option (Fin s) => o.elim Y x) (𝒯.E β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j)) →
  ∀ (Q₀ : ChartPolynomial R s m) (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.CoordinateFamily p K m A) (β : B),
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (iterateChartSubstitution p K 𝒯 η N Q₀ (𝒯.rk β) β)

def AuxiliaryPolynomialsReduction : Prop := WittRootCoefficientRepresentation p K → ChartSubstitutionBounds p K → ChartNormalizationProperties p K → PowerSubstitutionPreservesFiltration p K →
  ChartWindowCountingBound p → StagedCommonKernelExistence K → ChartTreeEvaluationIdentity p K → AuxiliaryPolynomials p K

end ArithmeticCore.UniformSelection.AuxVar
