/- Reading edition
Defines polarized algebraic dynamical systems given by a prime ideal and degree d
polynomial maps, together with orbit ideals, valuation centers, backward orbits, local
fibre counts, and density conditions on orbits.
-/

import P.AdditionalResults.R.ReturnTimesProgressionStatement
import P.AdditionalResults.D.DiscreteValuationPlacesAndOrders
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter
noncomputable section

def translateWitt (κ : Type) {Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (s : Set Ω) : Cardinal := Algebra.trdeg κ (adjoin κ s)

def embed2 {ι Ω : Type} [Field Ω] (y : ι → Ω) : Set Ω := {a | ∃ i j, a = y i / y j}

def defectIdeal (k : Type) {ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (y : ι → Ω) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)

def Over (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) : Prop :=
  ∀ c : k, algebraMap k Ω c ∈ O

def IsValuationCenter {k ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : Prop :=
  Over k O ∧ (∀ i, y i ∈ O) ∧ ∀ P, P ∈ D ↔ O.valuation (aeval y P) < 1

def valuesCoveredBy {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (E' E : Set Ω) : Prop :=
  ∀ a ∈ E', ∃ b ∈ E, O.valuation a = O.valuation b

def maxValuation2 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (y i)

def IsNegligible (s : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((s ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 0)

structure PolarizedDynamicalSystem (k : Type) [Field k] where
  n : ℕ
  M : ℕ
  d : ℕ
  two_le : 2 ≤ d
  I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k)
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ I)
  indep : ∀ P : MvPolynomial (Fin n) k, rename Sum.inl P ∈ I → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ I
  F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  pole : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
    I ≤ defectIdeal k y → max 1 (maxValuation2 O fun i => aeval y (F (.inl i))) = max 1 (maxValuation2 O fun i => y (.inl i)) ^ d

namespace PolarizedDynamicalSystem
variable {k : Type} [Field k] (S : PolarizedDynamicalSystem k) {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev ι : Type := Fin S.n ⊕ Fin S.M
abbrev R : Type := MvPolynomial S.ι k
def On2 (y : S.ι → Ω) : Prop := S.I ≤ defectIdeal k y
def GeneralPosition2 (y : S.ι → Ω) : Prop := defectIdeal k y = S.I
def map_mem2 (y : S.ι → Ω) : S.ι → Ω := fun i => aeval y (S.F i)
def kerFixedField (y : S.ι → Ω) : IntermediateField k Ω := adjoin k (Set.range y)
def push (D : Ideal S.R) : Ideal S.R := D.comap (bind₁ S.F)
def IsPrimeDivisor (D : Ideal S.R) : Prop := D.IsPrime ∧ S.I ≤ D ∧ Algebra.trdeg k (S.R ⧸ D) + 1 = S.n
def GridBoundary (C : Set (Ideal S.R)) (D : Ideal S.R) : Prop := ∀ j, ∀ c ∈ C, S.push^[j] c ≠ D
def IsExceptional (D : Ideal S.R) : Prop := {D' | S.IsPrimeDivisor D' ∧ ∃ j, S.push^[j] D' = D}.Finite
def ShiftChainCondition : Prop := ∀ (p : ℕ), p.Prime → (p : k) = 0 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω), S.GeneralPosition2 y →
  (adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.kerFixedField y) * S.d ^ S.n < p
def localIterateFiber (O : ValuationSubring Ω) (l : ℕ) (y : S.ι → Ω) : Set (S.ι → Ω) :=
  {y' | S.On2 y' ∧ S.map_mem2^[l] y' = S.map_mem2^[l] y ∧ ∀ i, O.valuation (y' i - y i) < 1}
def Loc (l : ℕ) (D : Ideal S.R) (e : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPosition2 y → IsValuationCenter O y D → (S.localIterateFiber O l y).ncard = e
def IsRamified2 (D : Ideal S.R) : Prop := ¬ S.Loc 1 D 1
def isGenericBackwardOrbit (y : ℤ → S.ι → Ω) : Prop := (∀ b, S.GeneralPosition2 (y b)) ∧ ∀ b, S.map_mem2 (y (b + 1)) = y b
def valuesMatchAwayFrom (C : Set (Ideal S.R)) (y y' : ℤ → S.ι → Ω) : Prop := ∀ b (O : ValuationSubring Ω) D D', S.IsPrimeDivisor D →
  IsValuationCenter O (y b) D → IsValuationCenter O (y' b) D' → S.GridBoundary C D → S.GridBoundary C D' →
    valuesCoveredBy O (S.kerFixedField (y' b)) (S.kerFixedField (y b)) ∧ valuesCoveredBy O (S.kerFixedField (y b)) (S.kerFixedField (y' b))
def VectorFiltrationSystem (y y' : ℤ → S.ι → Ω) : Prop := ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ b (O : ValuationSubring Ω) D D', S.IsPrimeDivisor D →
  IsValuationCenter O (y b) D → IsValuationCenter O (y' b) D' → S.GridBoundary C D → S.GridBoundary C D' → valuesCoveredBy O (S.kerFixedField (y' b)) (S.kerFixedField (y b))
structure IsAdmissibleZeta (y y' : ℤ → S.ι → Ω) : Prop where
  hShift10 : S.isGenericBackwardOrbit y
  targetCondition : S.isGenericBackwardOrbit y'
  meet : ∃ a, y a = y' a
  exact : ∃ C : Set (Ideal S.R), C.Finite ∧ S.valuesMatchAwayFrom C y y'
def hasDenseBackwardOrbits (z : S.ι → k) : Prop := ∀ P ∉ S.I, ∃ (j : ℕ) (z' : S.ι → k), S.On2 z' ∧ S.map_mem2^[j] z' = z ∧ eval z' P ≠ 0
end PolarizedDynamicalSystem

def Hom {k ι : Type} [Field k] (I : Ideal (MvPolynomial ι k)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I

structure Scheme2 (k : Type) [Field k] extends PolarizedDynamicalSystem k where
  pos : 0 < n
  hom : Hom I
  mapFilt : ∀ i, (F i).IsHomogeneous d

namespace Scheme2
variable {k : Type} [Field k] (S : Scheme2 k)
def HasDenseRange (x : S.ι → k) : Prop := S.On2 x ∧ ∀ (a b m : ℕ) (P : S.R), 0 < b → P.IsHomogeneous m → P ∉ S.I →
  ∃ j, eval (S.map_mem2^[a + b * j] x) P ≠ 0
def HasFiniteHypersurfaceReturns : Prop := ∀ x, S.HasDenseRange x → ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I →
  {n | eval (S.map_mem2^[n] x) P = 0}.Finite
end Scheme2

structure Quot {k : Type} [Field k] (S : Scheme2 k) where
  T : Scheme2 k
  b : ℕ
  m : ℕ
  b_pos : 0 < b
  deg : T.d = S.d ^ b
  dim : T.n + m = S.n
  D : Ideal (MvPolynomial (S.ι ⊕ T.ι) k)
  prime : D.IsPrime
  left : D.comap (rename Sum.inl) = S.I
  right : D.comap (rename Sum.inr) = T.I
  scale : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω) (c c' : Ω),
    D ≤ defectIdeal k (Sum.elim y q) → D ≤ defectIdeal k (Sum.elim (c • y) (c' • q))
  trdeg : Algebra.trdeg k (MvPolynomial (S.ι ⊕ T.ι) k ⧸ D) = S.n + 1
  step : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), defectIdeal k (Sum.elim y q) = D →
    defectIdeal k (Sum.elim (S.map_mem2^[b] y) (T.map_mem2 q)) = D ∧ embed2 q ⊆ adjoin k (embed2 y ∪ embed2 (T.map_mem2 q))
  jet_block_map_eq_top : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (q : T.ι → Ω), S.On2 y →
    D ≤ defectIdeal k (Sum.elim (S.map_mem2^[b] y) q) → ∃ q', D ≤ defectIdeal k (Sum.elim y q') ∧ T.map_mem2 q' = q
  fibre : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), D ≤ defectIdeal k (Sum.elim y q) → q ≠ 0 →
    translateWitt (adjoin k (embed2 q)) (embed2 y) ≤ m

end
end BoundContext
