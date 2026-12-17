/- Reading edition
Defines ordered matrix rank functions with column, row and block axioms, tagged versions
with shifts and negation, a transpose dual, eigen conditions, and realizations by
submodule systems matching relative dimensions.
-/

module

public import P.Analytic.L.LibraryRootAggregator

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

structure OrderedMatrixRank (C R : Type) [Preorder C] [Preorder R] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0
  col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C)
    (t : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) →
      N b a' (t * q) ≤ N b a t
  row : ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (t : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') →
      N b' a (p * t) ≤ N b a t
  block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R)
    (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ),
    N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t + N b' a' t' ∧
    N b a t + N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')

@[ext] structure Tag (C : Type) where
  c : C
  h : ℝ

instance (C : Type) : Preorder (Tag C) where
  le a b := a.c = b.c ∧ a.h ≤ b.h
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C := ⟨a.c, a.h + c⟩
def Tag.neg2 {C : Type} (a : Tag C) : Tag C := ⟨a.c, -a.h⟩
def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C' := ⟨f a.c, a.h⟩
def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C') := ⟨(a.c, a'.c), a.h + a'.h⟩

abbrev TaggedMatrixRank (C R : Type) : Type 1 := OrderedMatrixRank (Tag C) (Tag R)

namespace OrderedMatrixRank
variable {C R C' R' : Type}

def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : OrderedMatrixRank C R)
    (f : C' →o C) (g : R' →o R) :
    OrderedMatrixRank C' R' where
  N b a := r.N (g ∘ b) (f ∘ a)
  zero _ _ := r.zero _ _
  col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
  row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
  block b b' a a' t t' w := by
    rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w

def one2 [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) (b : R) (a : C) : ℝ :=
  r.N (fun _ : Unit => b) (fun _ : Unit => a) 1

def onesRank [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → R) (a : ι → C) : ℝ := r.N b a fun _ _ => 1

private theorem swapped_upper_block_le_lower [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ' ι ℚ) :
    r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤
      r.N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 w t') := by
  classical
  have e : Matrix.fromBlocks t' w 0 t =
      (Matrix.fromBlocks 0 1 1 0 : Matrix (κ' ⊕ κ) (κ ⊕ κ') ℚ) *
        (Matrix.fromBlocks t 0 w t' *
          (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι') (ι' ⊕ ι) ℚ)) := by
    simp [Matrix.fromBlocks_multiply]
  rw [e]
  refine (r.row _ _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (i | i) (i' | i') h <;> simp_all [Matrix.one_apply]

private theorem tag_neg_le_neg {a b : Tag C} (h : a ≤ b) : b.neg2 ≤ a.neg2 :=
  ⟨h.1.symm, _root_.neg_le_neg h.2⟩

theorem exists_dual_rank (r : TaggedMatrixRank C R) : ∃ r' : TaggedMatrixRank R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag C) (a : ι → Tag R) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose :=
  ⟨{ N b a m := r.N (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose
     zero b a := by simp [r.zero]
     col b a a' t q h := by
       rw [Matrix.transpose_mul]
       exact r.row _ _ _ _ _ fun k k' e => tag_neg_le_neg (h k' k e)
     row b b' a t p h := by
       rw [Matrix.transpose_mul]
       exact r.col _ _ _ _ _ fun i i' e => tag_neg_le_neg (h i' i e)
     block b b' a a' t t' w := by
       simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
       refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
       rw [add_comm]
       exact (r.block _ _ _ _ _ _ w.transpose).2.trans (swapped_upper_block_le_lower r _ _ _ _ _ _ _) },
    fun _ _ _ => rfl⟩

def reflect2 (r : TaggedMatrixRank C R) : TaggedMatrixRank R C := r.exists_dual_rank.choose

theorem dual_rank_apply (r : TaggedMatrixRank C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R)
    (m : Matrix κ ι ℚ) : r.reflect2.N b a m = r.N (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose :=
  r.exists_dual_rank.choose_spec b a m

structure IsEigen (r : TaggedMatrixRank C R) : Prop where
  col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m
  row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N (Tag.up c ∘ b) a m : ℝ) = Real.exp (-c) * r.N b a m

def ColumnDominatedBy (r : TaggedMatrixRank C R) (u u₀ : C) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ (Option ι) ℚ) (h : ℝ),
    r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m

def RowDominatedBy (r : TaggedMatrixRank C R) (τ t₀ : R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix (Option κ) ι ℚ) (h : ℝ),
    r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m

end OrderedMatrixRank

section Comparison3
variable {M : SubmoduleModel.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
def span2 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ :=
  univ.sup fun i => SubmoduleModel.Sub.mapVector (fun m => q m i) (U i)
def matrixComapInf (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ :=
  univ.inf fun k => (K k).comap2 fun _ m => p k m
end Comparison3

structure RankRealization {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) where
  M : StrictMeasuredSystem.{0} ℚ
  U : C → M.toSubmoduleModel.Sub Unit
  K : R → M.toSubmoduleModel.Sub Unit
  monoLeft : Monotone U
  monoRight : Monotone K
  rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
    (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), M.rel (span2 q (U ∘ a)) (matrixComapInf p (K ∘ b)) = r.N b a (p * q)

namespace RankRealization
variable {C R C' R' : Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R']
  {r r' : OrderedMatrixRank C R}

abbrev Sub (ρ : RankRealization r) (ι : Type) := ρ.M.toSubmoduleModel.Sub ι

def pull (ρ : RankRealization r) (f : C' →o C) (g : R' →o R) : RankRealization (r.pull f g) where
  M := ρ.M
  U := ρ.U ∘ f
  K := ρ.K ∘ g
  monoLeft := ρ.monoLeft.comp f.mono
  monoRight := ρ.monoRight.comp g.mono
  rel_eq a b p q := ρ.rel_eq (f ∘ a) (g ∘ b) p q

def low (ρ : RankRealization r) {κ : Type} [Fintype κ] (b : κ → R) : ρ.Sub Unit := univ.inf (ρ.K ∘ b)
def high (ρ : RankRealization r) {ι : Type} [Fintype ι] (a : ι → C) : ρ.Sub Unit := univ.sup (ρ.U ∘ a)

inductive CorrespondingSubmodules (ρ : RankRealization r) (ρ' : RankRealization r') {integerShift : Type} [Fintype integerShift] (b₀ : integerShift → R) :
    ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
  | basic {ι κ ν μ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] (a : ι → C) (b : κ → R)
      (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (m : Matrix μ ν ℚ) :
      CorrespondingSubmodules ρ ρ' b₀ μ ((span2 q (ρ.U ∘ a) ⊓ matrixComapInf p (ρ.K ∘ b)).map m ⊔ (ρ.low b₀).pow μ)
        ((span2 q (ρ'.U ∘ a) ⊓ matrixComapInf p (ρ'.K ∘ b)).map m ⊔ (ρ'.low b₀).pow μ)
  | sup {ι : Type} [Fintype ι] {A B A' B'} : CorrespondingSubmodules ρ ρ' b₀ ι A A' → CorrespondingSubmodules ρ ρ' b₀ ι B B' →
      CorrespondingSubmodules ρ ρ' b₀ ι (A ⊔ B) (A' ⊔ B')
  | inf {ι : Type} [Fintype ι] {A B A' B'} : CorrespondingSubmodules ρ ρ' b₀ ι A A' → CorrespondingSubmodules ρ ρ' b₀ ι B B' →
      CorrespondingSubmodules ρ ρ' b₀ ι (A ⊓ B) (A' ⊓ B')
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A'} : CorrespondingSubmodules ρ ρ' b₀ ι A A' →
      CorrespondingSubmodules ρ ρ' b₀ κ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ)
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A' B B'} :
      CorrespondingSubmodules ρ ρ' b₀ ι A A' →
      CorrespondingSubmodules ρ ρ' b₀ κ B B' → CorrespondingSubmodules ρ ρ' b₀ ι (A ⊓ B.comap2 t) (A' ⊓ B'.comap2 t)
  | lim {ι : Type} [Fintype ι] {A : ℕ → ρ.Sub ι} {A' : ℕ → ρ'.Sub ι} {B B'} :
      (∀ n, CorrespondingSubmodules ρ ρ' b₀ ι (A n) (A' n)) →
      Tendsto (fun n => ρ.M.rel (A n) B + ρ.M.rel B (A n)) atTop (𝓝 0) →
      Tendsto (fun n => ρ'.M.rel (A' n) B' + ρ'.M.rel B' (A' n)) atTop (𝓝 0) → CorrespondingSubmodules ρ ρ' b₀ ι B B'

open Classical in
def cut2 {C R : Type} {r : TaggedMatrixRank C R} (ρ : RankRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.Sub Unit :=
  if h : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G then h.choose else ⊤

end RankRealization
end AuxiliaryTheory.PlanarValuation
