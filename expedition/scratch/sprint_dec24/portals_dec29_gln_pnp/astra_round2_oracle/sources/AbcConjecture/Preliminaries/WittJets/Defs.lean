module
public import AbcConjecture.Preliminaries.WittJets.Coefficients

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

def WeightedDegreeLe {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (N : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, Finsupp.weight w a ≤ N

def WeightGe {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (s : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, s ≤ Finsupp.weight w a

structure Fil (S : Type*) [CommRing S] where
  F : ℤ → AddSubgroup S
  one : (1 : S) ∈ F 0
  mul : ∀ {x y : ℤ} {a b : S}, a ∈ F x → b ∈ F y → a * b ∈ F (x + y)

abbrev V (n : ℕ) := Fin n × ℕ

def variableWeight (p : ℕ) {n : ℕ} (v : V n) : ℕ := p ^ v.2
def jetTowerWeight (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i then p ^ v.2 else 0
def wy (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
def w0 {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v = (i, 0) then 1 else 0
def jetSigmaWeight (p : ℕ) {n : ℕ} (v : V n) : ℕ := (v.2 + 1) * p ^ v.2
def jetVariableWeight (p : ℕ) {n : ℕ} (v : V n) : ℕ := if v.2 = 0 then 1 else v.2 * p ^ v.2
def jetVariableRank {n : ℕ} (v : V n) : ℕ := v.2 * n + v.1

section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def ComponentsInFiltration {p : ℕ} {S : Type*} [CommRing S] (Φ : Fil S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)

def InR {p : ℕ} {S : Type*} [CommRing S] (Φ : Fil S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + j) * (p : ℤ) ^ j)

def uni (R : Type*) [CommRing R] (i : Fin n) : WittVector p (MvPolynomial (V n) R) :=
  WittVector.mk p fun j => X (i, j)

def ev {p : ℕ} (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (z : Fin n → WittVector p S) : MvPolynomial (V n) k →ₐ[k] S :=
  aeval fun v => (z v.1).coeff v.2

def cst (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S] :
    WittVector p k →+* WittVector p S := WittVector.map (algebraMap k S)

def act {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    Fin n → WittVector p S := (B.map (cst p k S)).mulVec z

def wittOneCons {S : Type*} [CommRing S] (y : ℕ → S) : WittVector p S :=
  WittVector.mk p fun j => if j = 0 then 1 else y j

def chart {S : Type*} [CommRing S] (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * wittOneCons p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else wittOneCons p fun j => y (i, j))

def trans {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] (z : Fin n → WittVector p k) :
    MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k :=
  ev k fun i => cst p k _ (z i) + uni p k i

def shift (k : Type*) [CommRing k] (i : Fin n) :
    MvPolynomial (V n) k →ₐ[k] (MvPolynomial (V n) k)[X] :=
  ev k fun i' => WittVector.map Polynomial.C (uni p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0

structure Aux {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (V n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : V n | v.2 ≤ m}
  deg : WeightedDegreeLe (variableWeight p) (n * μ₂) P
  up : ∀ b i, WeightedDegreeLe (jetTowerWeight p i) μ₂ (ev k (act (B' b) (uni p k)) P)
  lo : ∀ b e i0 i, WeightGe (w0 i) μ₁
    (ev k (act (B' b) (chart p e i0 (X : V n → MvPolynomial (V n) k))) P)
  pole : ∀ b e i0, WeightedDegreeLe (wy p i0) (μ₂ + 2 * T * ∑ i, e i)
    (ev k (act (B' b) (chart p e i0 (X : V n → MvPolynomial (V n) k))) P)
end Witt

section Abstract
variable {σ α k : Type*} [CommRing k]

def Tri (rk : σ → ℕ) (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ v, τ (X v) - X v ∈ supported k {u | rk u < rk v}

structure Shifts (w rk : σ → ℕ) (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) : Prop where
  w_pos : ∀ v, 0 < w v
  rk_inj : Function.Injective rk
  zero : ∀ i P, (T i P).coeff 0 = P
  hom : ∀ i v a, ∀ c ∈ ((T i (X v)).coeff a).support, Finsupp.weight w c + a = w v
  supp : ∀ i v a, (T i (X v)).coeff a ∈ supported k {u | rk u ≤ rk v}
  ker : ∀ F, Irreducible F → ∃ i, (T i F).coeff 1 ≠ 0

def Comm (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X])
    (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ i P a, τ ((T i P).coeff a) = (T i (τ P)).coeff a
end Abstract

section Count
abbrev Mon (n m : ℕ) := Fin n × Fin (m + 1) → ℕ

def Mon.wt {n m : ℕ} (w : V n → ℕ) (a : Mon n m) : ℕ := ∑ v, a v * w (v.1, v.2.val)

open Classical in
def mass {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) (A : Mon n m → Prop) : ℝ≥0∞ :=
  ∑' a : Mon n m, if A a then x ^ a.wt w else 0
end Count

end WittJetsTheory
