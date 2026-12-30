module

public import AbcConjecture.Foundations.Places.ClosedAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

structure TagSys (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  sh_mono : ∀ ϑ, Monotone (sh ϑ)
  sh_add : ∀ ϑ ϑ' l, sh ϑ' (sh ϑ l) ≤ sh (ϑ + ϑ') l ∧ sh (ϑ + ϑ') l ≤ sh ϑ' (sh ϑ l)
  sh_zero : ∀ l, sh 0 l ≤ l
  le_sh : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  r_empty : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  r_window : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  r_shift : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  r_fromBlocks : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  r_mul_right : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  r_mul_left : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  r_triangular : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  r_tendsto_zero : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def NormSys.shiftedStandardLattice {R : Type} [CommRing R] (N : NormSys.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toPP.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.o_mem ι⟩).1
structure NormSys.Tame {R : Type} [CommRing R] (N : NormSys.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.shiftedStandardLattice (-φ) ι) + N.rel (N.shiftedStandardLattice φ ι) A) atTop (𝓝 0)

structure NormSys.Iso {R : Type} [CommRing R] (N N' : NormSys.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.o_mem ι⟩ = ⟨_, N'.o_mem ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), Onto t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  inf_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.comap t
  oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.oplus_mem' A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.oplus (e κ B).1

namespace TagSys
variable {T : Type} [Preorder T] (τ : TagSys T)

structure LenReal where
  N : Len.{0} ℤ
  U : T → N.toPP.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (PP.Sub.span v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure PreReal where
  N : NormSys.{0} ℤ
  tame : N.Tame
  U : T → N.toPP.Sub Unit
  mono : Monotone U
  U_o : ∀ φ, U (τ.sh (-φ) τ.o) = N.shiftedStandardLattice φ Unit
  gen : N.Gen fun p : T × ℝ => U p.1 ⊔ N.shiftedStandardLattice p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.shiftedStandardLattice (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.vol (PP.Sub.span v (fun i => U (l i)) ⊔ N.shiftedStandardLattice φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : Closed
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  U_o : U τ.o = C.o
  U_sh : ∀ ϑ l, U (τ.sh ϑ l) = C.pw (-ϑ) (U l)
  gen : C.toNormSys.Gen fun p : T × ℝ => C.win p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toNormSys.vol (C.win φ (PP.Sub.span v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end TagSys

end AbcFoundations
