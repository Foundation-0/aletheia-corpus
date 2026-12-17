/- Reading edition
Defines projective coordinate models, canonical heights, and quantitative arithmetic and
geometric statements, then derives an Ackermann bound for a conditional change of
coordinates estimate.
-/

import P.AdditionalResults.C.CanonicalHeightConjugacyBounds
import P.AdditionalResults.U.UniformSmallHeightCountStatements
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2
open Module Filter Matrix
open Fintype (card)
abbrev Q := AlgebraicClosure ℚ
abbrev GroundField := IntermediateField ℚ Q
abbrev AlgebraicAbsoluteValue := AbsoluteValue Q ℝ
def slotDegree (k R : ℕ) : ℕ := (2 ^ ·)^[20 * k] (R + 65536)
section cmFieldPropertiesProof
variable {ι κ T D : Type}
def ht [Finite ι] (x : ι → Q) : ℝ :=
  sSup {r | ∃ (F : GroundField) (_ : NumberField F) (y : ι → F), x = (fun i => (y i : Q)) ∧ r = Height.logHeight y / finrank ℚ F}
def one2 (x : ι → Q) : Option ι → Q := fun o => o.elim 1 x
def NonzeroScalarProportional (x y : ι → Q) : Prop := ∃ c : Q, c ≠ 0 ∧ x = c • y
def Support2 (k : GroundField) (x : ι → Q) : Prop := ∀ i, x i ∈ k
def Corresponds (k : GroundField) (x : ι → Q) : Prop := ∃ y, Support2 k y ∧ NonzeroScalarProportional x y
def localSupNorm (v : AlgebraicAbsoluteValue) (x : ι → Q) : ℝ := ⨆ i, v (x i)
open Classical in
def wt (v : AlgebraicAbsoluteValue) (C : ℕ) : ℝ := if IsNonarchimedean v then 1 else C
def toTensor2 (x : ι → Q) (y : κ → Q) : ι × κ → Q := fun p => x p.1 * y p.2
def tensorPower (e : ℕ) (x : ι → Q) : (Fin e → ι) → Q := fun w => ∏ s, x (w s)
abbrev HomogeneousFormCoeffs (e : ℕ) (ι : Type) := (Fin e → ι) → Q
abbrev BiquadraticMatrix (ι : Type) := Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) Q
variable [Fintype ι] [Fintype κ] [AddCommGroup T] [AddCommGroup D]
def extendedGroupLaw (L : BiquadraticMatrix ι) (x y : ι → Q) : ι × ι → Q := L *ᵥ toTensor2 (tensorPower 2 x) (tensorPower 2 y)
structure ProjectiveAdditionLaw (x : T → ι → Q) (L : BiquadraticMatrix ι) : Prop where
  ne : ∀ a, x a ≠ 0
  add : ∀ a b, NonzeroScalarProportional (extendedGroupLaw L (x a) (x b)) (toTensor2 (x (a + b)) (x (a - b)))
def ExactAdditionLaw (ξ : D → ι → Q) (L : BiquadraticMatrix ι) : Prop := ∀ a b, extendedGroupLaw L (ξ a) (ξ b) = toTensor2 (ξ (a + b)) (ξ (a - b))
omit [AddCommGroup T] in
def valClosure (x : T → ι → Q) (S : Set T) : Set T := {b | ∀ e (p : HomogeneousFormCoeffs e ι), (∀ a ∈ S, p ⬝ᵥ tensorPower e (x a) = 0) → p ⬝ᵥ tensorPower e (x b) = 0}
def boundedSignedSums (S : Set T) (n : ℕ) : Set T := {a | ∃ l : List T, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S ∨ -b ∈ S) ∧ l.sum = a}
def canonicalHeight3 (h : T → ℝ) (a : T) : ℝ := limUnder atTop fun n : ℕ => h (n • a) / n ^ 2
def IsNonnegativeQuadratic (q : T → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b
def HasCanonicalHeight (h : T → ℝ) : Prop := (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (nhds (canonicalHeight3 h a))) ∧ IsNonnegativeQuadratic (canonicalHeight3 h)
omit [AddCommGroup D] in
def HasUniformTupleHeightBound (ξ : D → ι → Q) (H : ℝ) : Prop := ∀ n (a : Fin n → D), ht (fun p : Fin n × ι => ξ (a p.1) p.2) ≤ H
omit [AddCommGroup T] [Fintype ι] in
def VanishesToOrder (x : T → ι → Q) (P : MvPolynomial ι Q) : Prop := ∀ a (c : Q), P.eval (c • x a) = 0
omit [AddCommGroup T] [Fintype ι] in
structure PrimeVanishingIdeal (x : T → ι → Q) : Prop where
  exists_torsion_mul_eval_ne_zero : ∀ P P', VanishesToOrder x (P * P') → VanishesToOrder x P ∨ VanishesToOrder x P'
  lin : ∀ P, VanishesToOrder x P → P.IsHomogeneous 1 → P = 0
  homogDescent : ∀ P P' n (c : Fin n → MvPolynomial ι Q), ¬ VanishesToOrder x P' → (∀ i, (c i).IsHomogeneous (n - i)) →
    VanishesToOrder x (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ VanishesToOrder x (P - L * P')
omit [AddCommGroup T] in
def CutOutByHomogeneousRelations (β : ℕ) (x : T → ι → Q) : Prop :=
  ∀ y ≠ 0, (∀ p : HomogeneousFormCoeffs β ι, (∀ a, p ⬝ᵥ tensorPower β (x a) = 0) → p ⬝ᵥ tensorPower β y = 0) → ∃ a, NonzeroScalarProportional y (x a)
structure ThetaCoordinateProperties (k : GroundField) (R : ℕ) (ξ : D → ι → Q) : Prop where
  exact : ∃ L, ExactAdditionLaw ξ L
  fin : ∀ a, (Set.range fun n : ℕ => ξ (n • a)).Finite
  is_galois_of_algebraic_alg_closed : ∀ (s : Q ≃ₐ[k] Q) (a b : D), ∃ U : D →+ D, ∀ m n : ℤ, s ∘ ξ (m • a + n • b) = ξ (U (m • a + n • b))
  cyclicGenerator : ∃ (o : ι) (n : ℕ) (t : Fin n → D), 0 < n ∧ n ≤ R ∧ (∀ a i, ∃ a' ζ, IsOfFinOrder ζ ∧ ξ a i = ζ * ξ a' o) ∧
    ∀ a, ∃ ζ : Fin n → Q, (∀ j, IsOfFinOrder (ζ j)) ∧ ∑ j, ζ j * ξ (a + t j) o = n * ξ a o ∧
      ∀ i ≠ o, ∑ j, ζ j * ξ (a + t j) i = 0
structure ProjectiveHeightData (k : GroundField) (R β : ℕ) (x : T → ι → Q) (ξ : D → ι → Q) (τ : D →+ T) : Prop where
  fd : FiniteDimensional ℚ k
  le : card ι + β + 5 ≤ R ∧ 0 < β ∧ 2 ≤ card ι
  inj : ∀ a b, NonzeroScalarProportional (x a) (x b) → a = b
  par : ∀ a, NonzeroScalarProportional (ξ a) (x (τ a))
  dense : ∀ b, b ∈ valClosure x (Set.range τ)
  ext : ∀ L, ExactAdditionLaw ξ L → ProjectiveAdditionLaw x L
  cut : CutOutByHomogeneousRelations β x
  right_base_of_compatible_forms : PrimeVanishingIdeal x
  tor : ThetaCoordinateProperties k R ξ
structure DefiningMatrices (k : GroundField) {β : ℕ} (x : T → ι → Q) (ξ : D → ι → Q) (L : BiquadraticMatrix ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q) : Prop where
  hSupported6 : ∀ i, Support2 k (L i)
  supported2 : ∀ i, Support2 k (G i)
  exact : ∃ c ∈ k, ExactAdditionLaw ξ (c • L)
  ResidueVector : ProjectiveAdditionLaw x L
  cut : ∀ y ≠ 0, G *ᵥ tensorPower β y = 0 ↔ ∃ a, NonzeroScalarProportional y (x a)
omit [Fintype ι] [Fintype κ] in
def co {α α' : Type} (F : Matrix ι α Q) (G : Matrix κ α' Q) : Option ((ι × α) ⊕ (κ × α')) → Q :=
  one2 (Sum.elim (fun p => F p.1 p.2) fun p => G p.1 p.2)
def HasBoundedDuplicationModel (β : ℕ) (ξ : D → ι → Q) (H : ℝ) : Prop := ∃ (u : (ι → Q) ≃ₗ[Q] ι → Q) (r : ℕ) (F : Matrix ι (Fin 4 → ι) Q)
  (G : Matrix (Fin r) (Fin β → ι) Q), ht (co F G) ≤ H ∧ (∀ y, G *ᵥ tensorPower β y = 0 → F *ᵥ tensorPower 4 y = 0 → y = 0) ∧
    ∀ a, G *ᵥ tensorPower β (u (ξ a)) = 0 ∧ F *ᵥ tensorPower 4 (u (ξ a)) = u (ξ (2 • a))
omit [AddCommGroup T] in
def Good (v : AlgebraicAbsoluteValue) (x : T → ι → Q) (L : BiquadraticMatrix ι) : Prop :=
  (∀ i j, v (L i j) ≤ 1) ∧ ∀ a, localSupNorm v (x a) ^ 4 ≤ localSupNorm v (extendedGroupLaw L (x a) (x a))
omit [Fintype ι] in
def ProjectivelyCongruent (v : AlgebraicAbsoluteValue) (x y : ι → Q) : Prop := ∀ i j, v (x i * y j - x j * y i) < localSupNorm v x * localSupNorm v y
def OutsideBoundedBadPrimes (H : ℝ) (P : AlgebraicAbsoluteValue → Prop) : Prop := ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : AlgebraicAbsoluteValue, IsNonarchimedean v → v N = 1 → P v
def heightPairingDet {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ := (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det
end cmFieldPropertiesProof
def ForAllProjectiveHeightData (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], GroundField → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) → Prop) :
    Prop := ∀ (ι T D : Type) [Fintype ι] [AddCommGroup T] [AddCommGroup D] k R β (x : T → ι → Q) (ξ : D → ι → Q) τ,
  ProjectiveHeightData k R β x ξ τ → P k R β x ξ

def TowerGrowthBounds : Prop := (∀ k k' R R', k ≤ k' → R ≤ R' → slotDegree k R ≤ slotDegree k' R') ∧ (∀ k R, R + 65536 ≤ slotDegree k R) ∧
  (∀ k R x, x ≤ slotDegree k R → (x ^ x ^ x ^ x ^ x).factorial ≤ slotDegree (k + 1) R) ∧ (∀ k k' R, slotDegree k (slotDegree k' R) ≤ slotDegree (k + k' + 1) R) ∧
  (∀ k ≤ 99, ∀ R, 0 < R → slotDegree k R ≤ ack 5 R) ∧ ∀ j R, 5 ≤ j → 2 ≤ R → ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) ∧
    slotDegree 9 (ack j (slotDegree 9 R)) ≤ ack (j + 1) R
def HeightNormalization : Prop := ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Q) (y : ι → F),
  ht (i ∘ y) = Height.logHeight y / finrank ℚ F
def ProjectiveHeightLaws : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), 0 ≤ ht x ∧ (∀ x', NonzeroScalarProportional x x' → ht x = ht x') ∧
  (∀ s : Q →+* Q, ht (s ∘ x) = ht x) ∧ (x ≠ 0 → y ≠ 0 → ht (toTensor2 x y) = ht x + ht y) ∧ (∀ e, ht (tensorPower e x) = e * ht x) ∧
  ((∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) → ht y ≤ ht x) ∧ ht (one2 (Sum.elim x y)) ≤ ht (one2 x) + ht (one2 y) ∧
  ∀ a : Matrix κ ι Q, ht (a *ᵥ x) ≤ ht (fun p : κ × ι => a p.1 p.2) + ht x + Real.log (card ι)
def LocalToGlobalHeightBound : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (x : ι → Q) (y : κ → Q) (z : μ → Q) (Δ : Q) (a b C : ℕ),
  Δ ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < C → (∀ v : AlgebraicAbsoluteValue, v Δ * localSupNorm v x ^ a ≤ wt v C * localSupNorm v y ^ b * localSupNorm v z) → a * ht x ≤ Real.log C + b * ht y + ht z
def CoordinateDenominatorBound : Prop := ∀ (ι : Type) [Fintype ι] (k : GroundField) (x : ι → Q), FiniteDimensional ℚ k → Support2 k x →
  OutsideBoundedBadPrimes (finrank ℚ k * ht (one2 x)) fun v => ∀ i, v (x i) ≤ 1
def EffectiveHomogeneousNullstellensatz : Prop := ∀ (ι : Type) [Fintype ι] (R : ℕ) (S : Set (MvPolynomial ι Q)), card ι ≤ R →
  (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ slotDegree 1 R, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S
def LocalHomogeneousMapBounds : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (R δ β : ℕ) (F : Matrix κ (Fin δ → ι) Q)
  (G : Matrix μ (Fin β → ι) Q), card ι + δ + β ≤ R → (∀ y, G *ᵥ tensorPower β y = 0 → F *ᵥ tensorPower δ y = 0 → y = 0) → ∃ Δ ≠ 0,
    (∀ k, Support2 k (co F G) → Δ ∈ k) ∧ ∀ v : AlgebraicAbsoluteValue, v Δ ≤ wt v (slotDegree 2 R) * localSupNorm v (co F G) ^ slotDegree 2 R ∧ ∀ y ≠ 0, G *ᵥ tensorPower β y = 0 →
      v Δ * localSupNorm v y ^ δ ≤ wt v (slotDegree 2 R) * localSupNorm v (co F G) ^ slotDegree 2 R * localSupNorm v (F *ᵥ tensorPower δ y)
def GaloisAnnihilatorHeightBound : Prop := ∀ (α ι : Type) [Fintype ι] (k : GroundField) (r : α → ι → Q), (∀ (s : Q ≃ₐ[k] Q) a, ∃ a', NonzeroScalarProportional (s ∘ r a) (r a')) →
  ∃ G : Matrix ι ι Q, (∀ i, Support2 k (G i)) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) ↔ p ∈ Submodule.span Q (Set.range G)) ∧
    ∀ H : ℝ, 0 ≤ H → (∀ a, ht (r a) ≤ H) → ∀ i, ht (one2 (G i)) ≤ card ι * (H + card ι)
def SpanCongruenceBound : Prop := ∀ (α ι : Type) [Fintype ι] (k : GroundField) (R : ℕ) (H : ℝ) (Y : α → ι → Q), FiniteDimensional ℚ k →
  card ι ≤ R → 0 ≤ H → (∀ a, Support2 k (Y a) ∧ ht (one2 (Y a)) ≤ H) → OutsideBoundedBadPrimes (finrank ℚ k * slotDegree 1 R * (H + 1)) fun v => ∀ i j,
    (∀ a, (∀ l, v (Y a l) ≤ 1) → v (Y a i - Y a j) < 1) → ∀ y ∈ Submodule.span Q (Set.range Y), y ≠ 0 → v (y i - y j) < localSupNorm v y
def HomogeneousHeightComparison : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : Q →+* ℂ) (S : Set (MvPolynomial (ι ⊕ κ) ℂ)),
  (∀ P ∈ S, ∃ n, P.IsHomogeneous n) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ Sum.inl = 0 ∨ y ∘ Sum.inr = 0 → y = 0) →
    ∃ C : ℝ, ∀ (a : ι → Q) (b : κ → Q) (s t : ℂ), s • (e ∘ a) ≠ 0 →
      (∀ P ∈ S, P.eval (Sum.elim (s • (e ∘ a)) (t • (e ∘ b))) = 0) → |ht a - ht b| ≤ C

def ApproximateParallelogramLimit : Prop := ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
  (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) → HasCanonicalHeight h ∧ ∀ a, |h a + h (-a) - 2 * canonicalHeight3 h a| ≤ 4 * C
def QuadraticHeightLaws : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ), IsNonnegativeQuadratic q → (∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) ∧
  (∀ a b, IsOfFinAddOrder b → q (a + b) = q a) ∧ ∀ S n (t : ℝ), 0 ≤ t → (∀ a ∈ S, q a ≤ t) → ∀ a ∈ boundedSignedSums S n, q a ≤ n ^ 2 * t
def TranslateZeroSetPropagation : Prop := ∀ (T : Type) [AddCommGroup T] (U : Submodule Q (T → Q)) (Z S : Set T) (n : ℕ), FiniteDimensional Q U →
  finrank Q U ≤ n → (∀ b, ∃ E ⊆ (U : Set (T → Q)), ∀ a, a + b ∈ Z ↔ ∀ f ∈ E, f a = 0) → boundedSignedSums S n ⊆ Z →
    (AddSubgroup.closure S : Set T) ⊆ Z
def BihomogeneousVanishingPropagation : Prop := ∀ (ι κ T : Type) [Fintype ι] [Fintype κ] [AddCommGroup T] (x : T → ι → Q) (y : T → κ → Q) L L' e e' p S,
  ProjectiveAdditionLaw x L → ProjectiveAdditionLaw y L' → (∀ a ∈ boundedSignedSums S ((2 * e + 1) ^ card ι * (2 * e' + 1) ^ card κ), p ⬝ᵥ toTensor2 (tensorPower e (x a)) (tensorPower e' (y a)) = 0) →
    ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ toTensor2 (tensorPower e (x a)) (tensorPower e' (y a)) = 0
def SubgroupClosureAndRationality : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L, ProjectiveAdditionLaw x L →
  (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = valClosure x Γ) ∧
    ∀ k, (∀ i, Support2 k (L i)) → ∀ a b, Corresponds k (x a) → Corresponds k (x b) → Corresponds k (x (a + b)) ∧ Corresponds k (x (a - b))
def TorsionReductionRigidity : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (v : AlgebraicAbsoluteValue) (n : ℕ) a b, ProjectiveAdditionLaw x L →
  IsNonarchimedean v → Good v x L → v n = 1 → n • (a - b) = 0 → ProjectivelyCongruent v (x a) (x b) → NonzeroScalarProportional (x (a - b)) (x 0)
def SmallPointGapAndCounting : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B : ℕ), IsNonnegativeQuadratic q → {a | B * q a ≤ 1}.encard ≤ B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B ^ 3 * q a) ∧ ∀ (r t : ℕ) (Γ : AddSubgroup T), Module.rank ℤ Γ ≤ r →
    {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ)
def IndependentLatticeVectorBound : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ), 0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) → ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det
def GramDeterminantAndGenerationBounds : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T), IsNonnegativeQuadratic q → 0 < B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P → 1 ≤ (B * r) ^ r * heightPairingDet q P ∧
    ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * heightPairingDet q P ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}
def ClosedSubgroupLatticeDecomposition : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ S : AddSubgroup E),
  DiscreteTopology Λ → Submodule.span ℝ (Λ : Set E) = ⊤ → Λ ≤ S → IsClosed (S : Set E) → ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U
def EntireDivisionOfBoundedQuotient : Prop := ∀ (g : ℕ) (p q b : (Fin g → ℂ) → ℂ), Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b →
  (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q

def DefiningMatrixHeightBound : Prop := ForAllProjectiveHeightData fun {ι _ _} _ _ _ k R β x ξ => ∃ (L : BiquadraticMatrix ι) (G : Matrix (Fin β → ι) _ Q), DefiningMatrices k x ξ L G ∧ Corresponds k (x 0) ∧
  ∀ H, HasUniformTupleHeightBound ξ H → ht (co L G) ≤ slotDegree 1 R * (H + 1)
def ForAllDefiningMatrixHeights (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], GroundField → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) →
    BiquadraticMatrix ι → ℝ → Prop) : Prop := ForAllProjectiveHeightData fun {ι _ _} _ _ _ k R β x ξ =>
  ∀ (L : BiquadraticMatrix ι) (G : Matrix (Fin β → ι) _ Q), DefiningMatrices k x ξ L G → P k R β x ξ L (ht (co L G))
def CanonicalHeightComparison : Prop := ForAllDefiningMatrixHeights fun _ R _ x _ _ H => HasCanonicalHeight (ht ∘ x) ∧ ∀ a, ht (x a) ≤ canonicalHeight3 (ht ∘ x) a + slotDegree 3 R * (H + 1)
def GoodReductionBound2 : Prop := ForAllDefiningMatrixHeights fun k R _ x _ L H => OutsideBoundedBadPrimes (finrank ℚ k * slotDegree 3 R * (H + 1)) fun v => Good v x L
def Lw (R d B : ℕ) : Prop := ∀ M β r, 1 ≤ M → M + 4 + β ≤ R → ∀ (K : Type) [Field K] [NumberField K] (f : DerivationHeights.Y.AsympMonotone K M 4 β r),
  finrank ℚ K ≤ d → f.PrimeVanishingIdeal → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : DerivationHeights.Y.AsympMonotone K M 4 β r') (H : MvPolynomial (Fin (M + 1)) K),
    f.IsConjugate u g ∧ (∃ e ≤ B, H.IsHomogeneous e) ∧ ¬ f.VanishesToOrder (H.map (algebraMap K _)) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.On2 x → H.eval x ≠ 0 → ∃ B' ≤ B, 1 + g.size ≤ B' * f.canonicalHeight8 x
def DuplicationModelHeightLowerBound : Prop := ForAllDefiningMatrixHeights fun {ι _ _} _ _ _ k R β x ξ _ _ => ∀ d B, finrank ℚ k ≤ d → Lw R d B → ∃ (H : ℝ) (e : ℕ) (p : HomogeneousFormCoeffs e ι),
  HasBoundedDuplicationModel β ξ H ∧ e ≤ B ∧ (∃ a, p ⬝ᵥ tensorPower e (x a) ≠ 0) ∧ ∀ a, Corresponds k (x a) → p ⬝ᵥ tensorPower e (x a) ≠ 0 → 1 + H ≤ d * B * canonicalHeight3 (ht ∘ x) a
def ConditionalSmallPointCount2 : Prop := ValuationHeights3.Small2 → ForAllProjectiveHeightData fun k R _ x _ =>
  {a | Corresponds k (x a) ∧ (ack 8 (R + finrank ℚ k) : ℕ) * canonicalHeight3 (ht ∘ x) a ≤ 1}.encard ≤ (ack 8 (R + finrank ℚ k) : ℕ)
def TupleHeightOfDuplicationModel : Prop := ForAllProjectiveHeightData fun _ R β _ ξ => ∀ H, HasBoundedDuplicationModel β ξ H → 0 ≤ H ∧ HasUniformTupleHeightBound ξ (slotDegree 3 R * (H + 1))
def DimensionUltraproduct : Prop := ForAllProjectiveHeightData fun {_ T _} _ _ _ k R _ x ξ => (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = valClosure x Γ) ∧
  ∀ d B S (t : ℝ), finrank ℚ k ≤ d → Lw R d B → 0 ≤ t → (∀ a ∈ S, Corresponds k (x a) ∧ canonicalHeight3 (ht ∘ x) a ≤ t) →
    (∀ b, b ∈ valClosure x (AddSubgroup.closure S)) → 1 ≤ (B + 2 * d) ^ slotDegree 4 R * t ∧ HasUniformTupleHeightBound ξ ((B + 2 * d) ^ slotDegree 4 R * t)
def InertiaFixesTorsionInClosure : Prop := ForAllProjectiveHeightData fun {ι T _} _ _ _ k R _ x ξ => ∀ (K : GroundField) (G : Type) [AddCommGroup G] (ρ : (Q ≃ₐ[K] Q) → G ≃+ G) (ψ : G →+ T)
  (S : Set G) (t H : ℝ), Function.Injective ψ → 0 ≤ t → HasUniformTupleHeightBound ξ H → (∀ a ∈ S, (∀ s, ρ s a = a) ∧ Corresponds k (x (ψ a)) ∧ canonicalHeight3 (ht ∘ x) (ψ a) ≤ t) →
    OutsideBoundedBadPrimes (finrank ℚ k ^ 3 * slotDegree 5 R * (H + t + 1)) fun v => ∀ (s : Q ≃ₐ[K] Q) (n : ℕ) b, (∀ z, v z ≤ 1 → v (s z - z) < 1) → v n = 1 → n • b = 0 →
      b ∈ valClosure (fun a => toTensor2 (x (ψ (ρ s a))) (s ∘ x (ψ a))) (AddSubgroup.closure S) → ρ s b = b
theorem lw_of_ackermann_bound (h : AckermannBounds2.BoundedDescent) (R d : ℕ) : Lw R d (ack 7 (R + d)) := fun M β r m l K _ _ f k p =>
  have n := ack_mono_right 7 (Nat.add_le_add l k)
  let ⟨r', u, g, H, a, ⟨e, b, b'⟩, c, c'⟩ := h M 4 β r m (by norm_num) K f p
  ⟨r', u, g, H, a, ⟨e, b.trans n, b'⟩, c, fun x x0 x1 hBound => ⟨_, n, c' x x0 x1 hBound⟩⟩

end CanonicalHeights2
