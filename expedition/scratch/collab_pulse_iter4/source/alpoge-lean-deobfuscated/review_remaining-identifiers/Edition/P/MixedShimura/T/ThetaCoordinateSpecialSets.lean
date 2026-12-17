/- Reading edition
Defines Hodge-type admissibility, weakly special loci, period dimension and
theta-coordinate models on the mixed Siegel space, and packages statements about Galois
transport, curve degeneracy, point counting and large Galois orbits.
-/

import P.MixedShimura.O.OptimalAndAtypicalSubvarietyFramework
import P.Siegel.A.AbstractAtypicalIntersectionFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def tau2 (T : CoordinateFamily (g + r)) : CoordinateFamily g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def castBlock {R : Type} (A : MatrixFamily (g + r) R) : MatrixFamily g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def periodBasisMatrix (T : CoordinateFamily (g + r)) : MatrixFamily (g + r) ℂ := fromCols (periodGraphInclusion T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (periodGraphInclusion T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def inducedMap (T : CoordinateFamily (g + r)) : MatrixFamily (g + r) ℂ := periodBasisMatrix T * fromBlocks (I • 1) 0 0 (-I • 1) * (periodBasisMatrix T)⁻¹
def toC {G : ℕ} (A : MatrixFamily G ℚ) : MatrixFamily G ℂ := A.map (Rat.cast : ℚ → ℂ)
def degreeBlock {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (MatrixFamily G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (MatrixFamily G ℚ)))
def IsParabolicInfinitesimal (A : MatrixFamily (g + r) ℚ) : Prop := IsInfinitesimallySymplectic A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def TorsionMatrixCompatibility (𝔩 : Lie (g + r)) (T : CoordinateFamily (g + r)) : Prop :=
  T ∈ siegelBlockMatrices g r ∧ (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) ∧ ∀ A ∈ 𝔩, inducedMap T * toC A - toC A * inducedMap T ∈ degreeBlock 𝔩
def IsAdmissibleExtension (𝔥 : Lie (g + r)) (T : CoordinateFamily (g + r)) : Prop := T ∈ siegelBlockMatrices g r ∧ (∀ A ∈ 𝔥, IsParabolicInfinitesimal A) ∧ inducedMap T ∈ degreeBlock 𝔥
def lieLocus (𝔩 : Lie (g + r)) (T₀ : CoordinateFamily (g + r)) : Set (CoordinateFamily (g + r)) := {T ∈ siegelBlockMatrices g r | inducedMap T - inducedMap T₀ ∈ degreeBlock 𝔩}
def hFinMod {G : ℕ} (𝔩 : Lie G) (T : CoordinateFamily G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => periodGraphQuotient T * toC A * periodGraphInclusion T) '' (𝔩 : Set (MatrixFamily G ℚ))))
def partner (T : CoordinateFamily (g + r)) : Lie (g + r) := sInf {𝔥 | inducedMap T ∈ degreeBlock 𝔥}
def modular_uniform_below_budget (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def specialHull (𝔲 : Sub r) (T : CoordinateFamily (g + r)) : Lie (g + r) := partner T ⊔ modular_uniform_below_budget g 𝔲
def castBlockCommutatorPreimage (𝔥 : Lie (g + r)) : Set (MatrixFamily (g + r) ℚ) :=
  {A ∈ 𝔥 | castBlock A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = castBlock (A * B - B * A)}}
def SizeAtMost2 (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : SubFamily (g + r), FixesLowVectors γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : MatrixFamily (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ intToRat B = intToRat γ.1 * A * intToRat γ⁻¹.1}

def rankStructure (T : CoordinateFamily (g + r)) (y : SymplecticIndex (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev PreservesUpper (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × LayeredIndex g M
def co (M : ℕ) (T : CoordinateFamily (g + r)) (k : PreservesUpper g r M) : ℂ := rankStructure T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def degree_closure_realization (g r M : ℕ) : Subgroup (SubFamily (g + r)) :=
  Subgroup.closure {γ | FixesLowVectors γ ∧ ∀ T ∈ siegelBlockMatrices g r, NonzeroScalarProportional (co M T) (co M (act2 γ.1 T))}
def monomialMap {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def pairIndicator (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def IsWeightCompatible {M : ℕ} (𝔲 : Sub r) (β β' : PreservesUpper g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (pairIndicator k.1 ⬝ᵥ S *ᵥ pairIndicator k.1)) = β'.sum fun k e => (e : ℚ) * (pairIndicator k.1 ⬝ᵥ S *ᵥ pairIndicator k.1)
structure AsympMonotone (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → PreservesUpper g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.ImportedModel (siegelBlockMatrices g r) (fun T => monomialMap α (co M T)) 𝒯
  sep : ∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r,
    NonzeroScalarProportional (monomialMap α (co M T)) (monomialMap α (co M T')) ↔ T' ∈ orbitSet (degree_closure_realization g r M) (lieLocus (modular_uniform_below_budget g 𝔲) T)
  perm : ∀ π : LayeredIndex g M ≃ LayeredIndex g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', IsWeightCompatible 𝔲 (α i) (α i')
  gen : ∀ T ∈ siegelBlockMatrices g r, ∀ s : Finset (PreservesUpper g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsWeightCompatible 𝔲 β β') →
    ∃ (γ : PreservesUpper g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace AsympMonotone
variable {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲)
def θ (T : CoordinateFamily (g + r)) : Fin D.n → ℂ := monomialMap D.α (co M T)
abbrev coordForm := F.coordForm D.θ
def SpecialSet2 (_ : AsympMonotone g r M 𝔲) (S : Set (CoordinateFamily (g + r))) : Prop :=
  ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔥 ∧ S = orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)
def toFamily2 (_ : AsympMonotone g r M 𝔲) (T : CoordinateFamily (g + r)) : Set (CoordinateFamily (g + r)) := orbitSet (degree_closure_realization g r M) (lieLocus (specialHull 𝔲 T) T)
def KernelTestBounds (_ : AsympMonotone g r M 𝔲) (S : Set (CoordinateFamily (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ SizeAtMost2 𝔥 N ∧ S = orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)
def pointClosureOver (K : Subfield ℂ) (T : CoordinateFamily (g + r)) := F.pointClosureOver (siegelBlockMatrices g r) D.θ K T
def algebraicCoordinateDimension (T : CoordinateFamily (g + r)) : ℕ := F.dim (siegelBlockMatrices g r) D.coordForm (D.pointClosureOver F.AlgNumbers T)
def specialDefect (W : Set (CoordinateFamily (g + r))) : ℤ := F.sectionMassDefect (siegelBlockMatrices g r) D.coordForm D.SpecialSet2 W
def IsOptimalAt (V : Set (CoordinateFamily (g + r))) (T : CoordinateFamily (g + r)) : Prop := F.IsOptimalAt (siegelBlockMatrices g r) D.θ D.toFamily2 V T
def HasTaggedMatrixLimit (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → CoordinateFamily (g + r)) (q : CoordinateFamily (g + r)) : Prop :=
  q ∈ siegelBlockMatrices g r ∧ ∀ f ∈ F.formsOver D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end AsympMonotone
structure GaloisThetaTransport2 (σ : ℂ ≃+* ℂ) (T T' : CoordinateFamily (g + r)) (u : ℕ → MatrixFamily (g + r) ℤ) : Prop where
  src : T ∈ siegelBlockMatrices g r
  tgt : T' ∈ siegelBlockMatrices g r
  pure : GaloisCompatibleData σ (tau2 T) (tau2 T') fun N => castBlock (u N)
  action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    CongruentMod N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : SymplecticIndex (g + r) → ℤ,
    σ (rankStructure T fun i => (y i : ℚ) / N) = κ * rankStructure T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure AdmissibleLieDecomposition (𝔮 𝔟 ambientLie : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ ambientLie ≤ 𝔮 ∧ modular_uniform_below_budget g 𝔲 ≤ ambientLie ⊓ 𝔟
  ex : ∀ T, IsAdmissibleExtension 𝔮 T → ∃ T' ∈ lieLocus 𝔟 T, IsAdmissibleExtension ambientLie T' ∧ hFinMod (ambientLie ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def blockIndexEquiv (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def reindexedBlockDiagonal {g₁ r₁ : ℕ} (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) : CoordinateFamily ((g₁ + g) + (r₁ + r)) :=
  reindex (blockIndexEquiv g₁ r₁ g r) (blockIndexEquiv g₁ r₁ g r) (fromBlocks s 0 0 T)
def IsAdmissibleDisc2 (T : ℂ → CoordinateFamily (g + r)) : Prop := IsHolomorphicAtIdentity (partitionEntropy T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ siegelBlockMatrices g r
def IsDiagonalUnipotentClass (g r M : ℕ) (𝔲 : Sub r) (V : Set (CoordinateFamily (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ orbitSet (degree_closure_realization g r M) {T ∈ siegelBlockMatrices g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev SchemeClass := ∀ g r _M : ℕ, Sub r → Set (CoordinateFamily (g + r)) → Prop
def everyAtom : SchemeClass := fun _ _ _ _ _ => True
def consistentBlockSum (P : ∀ (g r M : ℕ) (𝔲 : Sub r), AsympMonotone g r M 𝔲 → Prop) : Prop :=
  ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def ThetaModelExistence : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (AsympMonotone g r M 𝔲)
def GaloisTransportExistence : Prop := ∀ g r σ (T : CoordinateFamily (g + r)) τ' u₀, T ∈ siegelBlockMatrices g r → GaloisCompatibleData σ (tau2 T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, GaloisThetaTransport2 σ T T' u ∧ tau2 T' = τ' ∧ (∀ N, castBlock (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def TransportPreservesDimension : Prop := ∀ g r σ (T T' : CoordinateFamily (g + r)) u (𝔲 : Sub r), GaloisThetaTransport2 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  hFinMod (specialHull 𝔲 T') T' = hFinMod (specialHull 𝔲 T) T ∧ IsModularlyIntertwined u (castBlockCommutatorPreimage (specialHull 𝔲 T)) (castBlockCommutatorPreimage (specialHull 𝔲 T'))
def ThetaModelSpecStatement : Prop := consistentBlockSum fun g r M 𝔲 D => F.Spec (siegelBlockMatrices g r) D.θ D.SpecialSet2 D.toFamily2 D.KernelTestBounds (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, IsAdmissibleExtension 𝔥 T → modular_uniform_below_budget g 𝔲 ≤ 𝔥 →
    F.dim (siegelBlockMatrices g r) D.coordForm (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) + Module.finrank ℚ 𝔲 = hFinMod 𝔥 T
def DiscTranscendenceStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r (T : ℂ → CoordinateFamily (g + r)) (c₀ : PreservesUpper g r M), IsAdmissibleDisc2 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, TorsionMatrixCompatibility 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ lieLocus 𝔩 (T 0)) ∧
    ∀ a b, HasTranscendenceDegreeAtMost a (partitionEntropy T) → HasTranscendenceDegreeAtMost b (fun t => F.embed2 (co M) c₀ (T t)) → hFinMod 𝔩 (T 0) + 1 ≤ a + b
def CurveInvarianceStatement : Prop := consistentBlockSum fun g r _ 𝔲 D => ∀ V (T : ℂ → CoordinateFamily (g + r)), F.Closed2 (siegelBlockMatrices g r) D.coordForm V → IsAdmissibleDisc2 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → HasTranscendenceDegreeAtMost 1 (partitionEntropy T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ lieLocus (modular_uniform_below_budget g 𝔲) (T 0)) → D.IsOptimalAt V (T 0)
def ExceptionalLocusStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r (W : Set (CoordinateFamily (g + r))), F.Subvariety2 (siegelBlockMatrices g r) (F.coordForm (co M)) W →
  ∃ (B : Set (CoordinateFamily (g + r))) (h : CoordinateFamily (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.coordForm (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ orbitSet (degree_closure_realization g r M) B) ∧
    (∀ T ∈ B, TorsionMatrixCompatibility 𝔩 T ∧ B ⊆ lieLocus 𝔩 T ∧ ∀ liePrime, B ⊆ lieLocus liePrime T → 𝔩 ≤ liePrime) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → SubFamily (g + r)),
      (∀ i, γ i ∈ degree_closure_realization g r M ∧ ∀ T ∈ B, act2 (γ i).1 T ∈ B) ∧ ∀ Y, IsParabolicInfinitesimal Y →
        A * Y - Y * A = ∑ i, c i • (intToRat (γ i).1 * Y * intToRat (γ i)⁻¹.1 - Y)
def PointCountingStatement : Prop := consistentBlockSum fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.Closed2 (siegelBlockMatrices g r) D.coordForm V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ (k N : ℕ) (S : Finset (CoordinateFamily (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (siegelBlockMatrices g r) D.coordForm (D.toFamily2 p) = k ∧ ∃ 𝔥, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s p) ∧ SizeAtMost2 𝔥 N ∧
      ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T) → T ∈ D.toFamily2 p) →
    (∀ p ∈ S, ∀ q ∈ S, NonzeroScalarProportional (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.IsOptimalAt V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, IsAdmissibleExtension 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → modular_uniform_below_budget g 𝔲 ≤ 𝔟 →
  ∃ ambientLie uPrime2, 𝔲 ≤ uPrime2 ∧ AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → castBlock A = 0 →
    castBlock B = 0 → A * B - B * A ∈ modular_uniform_below_budget g 𝔲) → uPrime2 = 𝔲)
def boundedThetaComparisonData : Prop := consistentBlockSum fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → CoordinateFamily (g + r)) (z : ℕ),
  modular_uniform_below_budget g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, IsAdmissibleExtension 𝔮 (p m) ∧ D.algebraicCoordinateDimension (p m) = z) → ∃ 𝔟 q, modular_uniform_below_budget g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    IsAdmissibleExtension (𝔮 ⊓ 𝔟.normalizer) q ∧ D.HasTaggedMatrixLimit F.AlgNumbers 𝒰 p q ∧ Module.finrank ℚ 𝔲 < hFinMod 𝔟 q ∧
    ∀ ambientLie uPrime2 (D₁ : AsympMonotone g r M uPrime2), AdmissibleLieDecomposition (𝔮 ⊓ 𝔟.normalizer) 𝔟 ambientLie uPrime2 → ∃ (a a' : ℕ → CoordinateFamily (g + r)), ∃ q' ∈ lieLocus 𝔟 q,
      IsAdmissibleExtension ambientLie q' ∧ D₁.HasTaggedMatrixLimit F.AlgNumbers 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.pointClosureOver F.AlgNumbers (a m) = D.pointClosureOver F.AlgNumbers (p m) ∧
        a' m ∈ lieLocus 𝔟 (a m) ∧ TorsionMatrixCompatibility 𝔟 (a m) ∧ IsAdmissibleExtension ambientLie (a' m) ∧ D₁.algebraicCoordinateDimension (a' m) = 0 ∧
        hFinMod 𝔟 q + D₁.algebraicCoordinateDimension q' + z ≤ hFinMod (𝔟 ⊓ specialHull 𝔲 (a m)) (a m) + D.algebraicCoordinateDimension q
def uniformLevelBound (cls : SchemeClass) : Prop := consistentBlockSum fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → CoordinateFamily (g + r)) q,
  (∀ m, p m ∈ siegelBlockMatrices g r) → D.HasTaggedMatrixLimit F.AlgNumbers 𝒰 p q → cls g r M 𝔲 (D.pointClosureOver F.AlgNumbers q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.specialDefect (D.pointClosureOver F.AlgNumbers q) ≤ D.specialDefect (D.pointClosureOver F.AlgNumbers (p m))
def ThetaWellDefinednessAndFiniteness (cls : SchemeClass) : Prop := consistentBlockSum fun g r M 𝔲 D => ∀ V, F.Subvariety2 (siegelBlockMatrices g r) D.coordForm V → cls g r M 𝔲 V →
  {W | F.Optimal2 (siegelBlockMatrices g r) D.coordForm D.SpecialSet2 V W}.Finite

def LargeGaloisOrbitStatement (cls : SchemeClass) : Prop := consistentBlockSum fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.BoundedAlgebraicDegree E d (D.θ p) → ¬ D.IsOptimalAt V p → D.KernelTestBounds (D.toFamily2 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : CoordinateFamily (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.GaloisRelated (siegelBlockMatrices g r) D.θ σ p p' ∧
        TorsionMatrixCompatibility 𝔫 p' ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔫 ∧ lieLocus 𝔫 p' ⊆ lieLocus (specialHull 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < hFinMod 𝔫 p' ∧ SizeAtMost2 𝔫 c
def frameExistence2 : Prop := (LargeGaloisOrbitStatement IsDiagonalUnipotentClass → JacobiOptimalityStatement) ∧ (LargeGaloisOrbitStatement everyAtom → MixedOptimalityStatement ∧ JacobiOptimalityStatement)

theorem closed_siegel_eq {A : Type} : @MixedShimura2.Closed2 A = @F.Closed2 A := rfl
theorem optFinite_siegel_eq {A : Type} : @MixedShimura2.OptFinite2 A = @F.OptFinite2 A := rfl
theorem atypFinite_siegel_eq {A : Type} : @MixedShimura2.AtypFinite2 A = @F.AtypFinite2 A := rfl
end MixedShimura2
