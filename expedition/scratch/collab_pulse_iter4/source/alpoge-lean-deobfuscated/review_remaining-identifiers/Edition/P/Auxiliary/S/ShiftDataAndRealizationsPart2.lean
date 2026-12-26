/- Reading edition
Defines shift data on a preorder with a matrix-indexed cost, then describes shift chains,
tails, equivariant equivalences and realizations in measured systems.
-/

module

public import P.Auxiliary.G.GroupActionsOnClosedTheories

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

structure ShiftData (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  shift_monotone : ∀ ϑ, Monotone (sh ϑ)
  shift_shift_equiv_shift_add : ∀ ϑ outerShift l, sh outerShift (sh ϑ l) ≤ sh (ϑ + outerShift) l ∧ sh (ϑ + outerShift) l ≤ sh outerShift (sh ϑ l)
  shift_zero_le : ∀ l, sh 0 l ≤ l
  le_shift_of_nonneg : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  rank_empty_columns : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  rank_append_shifted_identity : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  rank_sub_shift : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  rank_blockDiagonal : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  rank_mul_right_le : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  rank_mul_left_le : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  add_rank_le_blockTriangular : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  tendsto_unit_rank_atBot : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def MeasuredLattice.shiftedBase {R : Type} [CommRing R] (N : MeasuredLattice.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toSubmoduleModel.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.base_mem_closed ι⟩).1
structure MeasuredLattice.ShiftChainCondition {R : Type} [CommRing R] (N : MeasuredLattice.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.shiftedBase (-φ) ι) + N.rel (N.shiftedBase φ ι) A) atTop (𝓝 0)

structure MeasuredLattice.EquivariantBasisChanges {R : Type} [CommRing R] (N N' : MeasuredLattice.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.base_mem_closed ι⟩ = ⟨_, N'.base_mem_closed ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), IsRightInvertible t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  inf_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.inf_comap_int_mem t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.comap2 t
  blockSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.isClosed2 A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.blockSum (e κ B).1

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

structure Realization2 where
  N : StrictMeasuredSystem.{0} ℤ
  U : T → N.toSubmoduleModel.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (SubmoduleModel.Sub.columnImageSpan v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure ModelRealization where
  N : MeasuredLattice.{0} ℤ
  pairModel_property : N.ShiftChainCondition
  U : T → N.toSubmoduleModel.Sub Unit
  mono : Monotone U
  origin2 : ∀ φ, U (τ.sh (-φ) τ.o) = N.shiftedBase φ Unit
  gen : N.GeneralPosition2 fun p : T × ℝ => U p.1 ⊔ N.shiftedBase p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.shiftedBase (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.volume3 (SubmoduleModel.Sub.columnImageSpan v (fun i => U (l i)) ⊔ N.shiftedBase φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : Closed2
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  origin2 : U τ.o = C.o
  shift4 : ∀ ϑ l, U (τ.sh ϑ l) = C.scale2 (-ϑ) (U l)
  gen : C.toMeasuredLattice.GeneralPosition2 fun p : T × ℝ => C.joinShiftedUnit p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toMeasuredLattice.volume3 (C.joinShiftedUnit φ (SubmoduleModel.Sub.columnImageSpan v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end ShiftData

end AuxiliaryTheory
