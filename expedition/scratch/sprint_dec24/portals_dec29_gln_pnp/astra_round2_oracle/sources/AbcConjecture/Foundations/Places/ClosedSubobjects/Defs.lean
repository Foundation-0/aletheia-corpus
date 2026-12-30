module

public import AbcConjecture.Foundations.Places.FormalWords

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

structure Closed extends NormSys.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toPP.Sub ι)
  L_le : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  map_mem'' : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  inf_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.comap t ∈ C ι
  oplus_mem'' : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.oplus T ∈ C (ι ⊕ κ)
  pw : ℝ → ∀ {ι : Type} [Fintype ι], toPP.Sub ι → toPP.Sub ι
  power_mem_aux : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, pw t S ∈ C ι
  power_eq_shift : ∀ t {ι} [Fintype ι] (A : L ι), pw t A.1 = (shift (-t) ι A).1
  powUniformizerLe : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, pw t S ≤ S
  power_sup_power : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, pw t S ⊔ pw φ (o.pow ι) = pw t (S ⊔ pw (φ - t) (o.pow ι))
  window_mem : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ pw φ (o.pow ι) ∈ L ι
  rel_window : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ pw φ (o.pow ι)) (T ⊔ pw φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toPP.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ pw n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ pw n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (pw (-φ) (o.pow ι)) + rel (pw φ (o.pow ι)) A) atTop (𝓝 0)

namespace Closed
variable (T : Closed) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.toPP.Sub ι
abbrev X := T.toNormSys.X
def Pure (S : T.toPP.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.pw t (T.o.pow ι) = T.pw t S
def rk (S : T.toPP.Sub ι) : ℝ := (T.rel S (T.pw 1 (T.o.pow ι))).toReal
def idx (S S' : T.toPP.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def win (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.pw φ (T.o.pow ι)
def ell (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.pw φ (T.o.pow ι))).toReal
def IsCInf (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def IsCSup (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def closedInf (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.IsCInf s S then h.choose else ⊥
open Classical in
def csup (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.IsCSup s S then h.choose else ⊥
def sat (S : T.Sub ι) : T.Sub ι := T.csup (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.pw (-t) S)
def AtPrime (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  PP.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.pw (padicValInt ℓ q) S
def AtZero : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  PP.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end Closed

end AbcFoundations
