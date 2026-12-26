/- Reading edition
Defines automorphism matrices, Hodge metrics, bounded domains, minuscule weights, Cartan
matrices, rational sl2 frames and sub-datum reductions for integral Lie lattices, and
states the classification and realization properties used later as hypotheses.
-/

import P.PureShimura.Z.ZilberPinkReductionInputs
import P.AdditionalResults.H.HermitianPeriodRepresentation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lie
open Matrix Complex
variable {n : ℕ} (L : LieLattice2 n)

def monoElt (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, monoElt L R x y ∈ U
def isAutomorphismMatrix {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def extendModuli (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def boundedDomain (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (extendModuli L J * (1 - ad L ℝ b ^ 2)).PosDef}
def constrainedValue (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def residue_partition_sum_mem (J b : Fin n → ℝ) : Fin n → ℂ := permutationTags b + I • permutationTags (monoElt L ℝ J b)
def truncatedExp (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure OrthogonalTripotentDecomposition (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  kernel_iff_of_simple_factors : ∀ a a', a ≠ a' → monoElt L ℝ (c a) (c a') = 0 ∧ monoElt L ℝ (c a) (monoElt L ℝ (c a') J) = 0
  binaryValuation : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def AnalyticFrameCoordinates : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  OrthogonalTripotentDecomposition L J b t c ∧ (b ∈ boundedDomain L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, monoElt L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def Comparison2 : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, Set.BijOn (constrainedValue L J) (boundedDomain L J) (hermitianDomain2 L J) ∧ Convex ℝ (boundedDomain L J) ∧
  Bornology.IsBounded (boundedDomain L J) ∧ IsClosed (hermitianDomain2 L J) ∧ Module.finrank ℝ (pp L J) = 2 * complexDimension2 L J ∧
  (∀ J' ∈ hermitianDomain2 L J, ∃ Y ∈ pp L J, isAutomorphismMatrix L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ boundedDomain L J, isAutomorphismMatrix L (truncatedExp L (residue_partition_sum_mem L J b)) ∧ (∀ B, IsAdaptedFrame2 L J J B → IsAdaptedFrame2 L J (constrainedValue L J b) (truncatedExp L (residue_partition_sum_mem L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, monoElt L ℝ J x ∈ U) → (constrainedValue L J b - J ∈ U ↔ b ∈ U)
def PeriodDomainCompatibility : Prop := ∀ D : Datum2, ∀ y ∈ D.X, hermitianDomain2 D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ boundedDomain D.L y,
  D.co y (constrainedValue D.L y b) = residue_partition_sum_mem D.L y b ∧ D.IsAdjointDomainShift (residue_partition_sum_mem D.L y b) y (constrainedValue D.L y b)
def GaloisEquivThetaRatios : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ b ∈ boundedDomain L J, ∀ s (t : Fin s → ℝ) c, OrthogonalTripotentDecomposition L J b t c → ∀ B, IsAdaptedFrame2 L J J B →
  ((truncatedExp L (residue_partition_sum_mem L J b) * of B)ᴴ * killingMatrix2 L ℂ * (truncatedExp L (residue_partition_sum_mem L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ killingMatrix2 L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * killingMatrix2 L ℂ * of B).det
def ProductEquationBound : Prop := ∀ n (L : LieLattice2 n) (K : Type) [Field K] [CharZero K], (periodPoints2 L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, isAutomorphismMatrix L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive IsInvariantFamily (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : IsInvariantFamily ϖ 0
  | s (m : ι → ℤ) (i : ι) : IsInvariantFamily ϖ m → IsInvariantFamily ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def LocalChartData3 (v : ι → ℤ) : Prop := ∃ i m, IsInvariantFamily A (A i) m ∧ v = Pi.single i 1 - m
def isMinuscule (μ : ι → ℤ) : Prop := ∀ v, LocalChartData3 A v → |v ⬝ᵥ μ| ≤ 1
def isNonzeroMinuscule (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ isMinuscule Aᵀ ϖ
def wronskianDet2 (μ μ' : ι → ℤ) : Prop := ∃ m, IsInvariantFamily Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def ExplicitAbc (ϖ μ : ι → ℤ) : Prop := ∀ m m', IsInvariantFamily A ϖ m → IsInvariantFamily A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure eligible : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, isNonzeroMinuscule A ϖ ∧ ∀ μ ∈ 𝓜, ExplicitAbc A ϖ μ
end
open CartanMatrix in
def CartanClassification : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), eligible M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def MinusculeAbelianDichotomy : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), eligible M → (∀ μ ∈ 𝓜, isMinuscule M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def IsSpecialPoint (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure RationalSlTwoFrame (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  isActiveSlot : eligible A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, monoElt L ℂ (monoElt L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → monoElt L ℂ (e i) (f j) = 0)
  third_joint_of_generation_and_bounds : ∀ (σ : ℂ ≃+* ℂ) i, monoElt L ℂ (permutationTags J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, monoElt L ℂ (σ ∘ monoElt L ℂ (e i) (f i)) (monoElt L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  defectIdeal : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    monoElt L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def RationalSlTwoFrame.IsGaloisCompatible2 {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : RationalSlTwoFrame L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, monoElt L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ monoElt L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def IsIrreducibleRational : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, monoElt L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def CoordinateRankEmbedding {m : ℕ} (L' : LieLattice2 m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def graphPoint {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def boundedFullFrameExists : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, IsIrreducibleRational L → ∃ J' ∈ hermitianDomain2 L J, ∃ E r A, IsSpecialPoint E ∧
  ∃ P : RationalSlTwoFrame L J' E (r := r) A ⊤, ∀ σ, isMinuscule A (P.μ σ)
def ResiduePowerLifting : Prop := ∀ m (L' : LieLattice2 m), ∀ J' ∈ periodPoints2 L', ∀ E' r A (P' : RationalSlTwoFrame L' J' E' (r := r) A ⊤) E, IsSpecialPoint E' → IsSpecialPoint E → E' ≤ E →
  ∃ (n : ℕ) (L : LieLattice2 n) (φ : Matrix (Fin n) (Fin m) ℤ), CoordinateRankEmbedding L L' φ ∧ graphPoint φ *ᵥ J' ∈ periodPoints2 L ∧
    ∃ P : RationalSlTwoFrame L (graphPoint φ *ᵥ J') E A ⊤, P.IsGaloisCompatible2 ∧ P.μ = P'.μ
def boundedWeightRealization : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ E r A (P : RationalSlTwoFrame L J E (r := r) A ⊤), IsSpecialPoint E → P.IsGaloisCompatible2 →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, wronskianDet2 A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ hermitianDomain2 L J, ∃ P' : RationalSlTwoFrame L J' E A ⊤, P'.IsGaloisCompatible2 ∧ P'.μ = μ
def PeriodRepresentationOfChartBounds : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ E r A (P : RationalSlTwoFrame L J E (r := r) A ⊤), IsSpecialPoint E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation L J g m))
structure holdsAfterForwardStep (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  fix_advice : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : RationalSlTwoFrame L J E A U), 3 ≤ r ∧ P.IsGaloisCompatible2 ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, LocalChartData3 A v ∧ LocalChartData3 A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ LocalChartData3 A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, isAutomorphismMatrix L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ hermitianDomain2 L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def positiveRepresentationTraceBounds : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ E r A (P : RationalSlTwoFrame L J E (r := r) A ⊤), IsSpecialPoint E → P.IsGaloisCompatible2 → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ hermitianDomain2 L J, ∃ U₁ U₂, holdsAfterForwardStep L J' E U₁ ∧ holdsAfterForwardStep L J' E U₂ ∧ ∃ y, monoElt L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def SubDatumReduction : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ E r A U (P : RationalSlTwoFrame L J E (r := r) A U), IsSpecialPoint E →
  ∃ (m : ℕ) (L' : LieLattice2 m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ periodPoints2 L', CoordinateRankEmbedding L L' φ ∧ ad L ℝ (J - graphPoint φ *ᵥ J') * graphPoint φ = 0 ∧
    (∀ x, matrixCentralizer x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + graphPoint φ *ᵥ (y - J')) '' hermitianDomain2 L' J' = {x ∈ hermitianDomain2 L J | x - J ∈ project2 U} ∧
    (∃ q : ℚ, 0 < q ∧ (graphPoint φ)ᵀ * killingMatrix2 L ℝ * graphPoint φ = q • killingMatrix2 L' ℝ) ∧ ∃ P' : RationalSlTwoFrame L' J' E A ⊤, P'.μ = P.μ ∧ (P.IsGaloisCompatible2 → P'.IsGaloisCompatible2)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def adIntEigenspaceSum (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def realizedDominantWeights (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | isMinuscule b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def IntegralChangeOfBasis (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | adIntEigenspaceSum x = ⊤}
end
def ForAllSystems (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def NormalizedKillingSubalgebraExists : Prop := ForAllSystems fun {𝔤 _ _ H _} b => ∀ 𝔥, IntegralChangeOfBasis H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ realizedDominantWeights b 𝔥, μ ≠ 0) → ¬ Ab b.A (realizedDominantWeights b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, adIntEigenspaceSum x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ adIntEigenspaceSum x
def DefiningMatrixHeightBound : Prop := ForAllSystems fun {𝔤 _ _ _ r} b => ∀ ϖ, isNonzeroMinuscule b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ IsInvariantFamily b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def DiagonalFrameData : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def uniformThetaSelfBound : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (LieLattice2 n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, DiagonalFrameData L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end PureShimura2.Lie
