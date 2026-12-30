import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

noncomputable section
namespace PCurvatureTheory.Diag
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {σ : Type}

structure Machine (σ : Type) where
  I : Type
  ψ : (σ → Fin p) → I → I → ℂ_[p]
  bound : I → ℝ
  tendsto_bound : Tendsto bound cofinite (𝓝 0)
  norm_le (d i j) : ‖ψ d i j‖ ≤ bound j

variable {p}

open scoped Classical in
def Machine.word (M : Machine p σ) : List (σ → Fin p) → M.I → M.I → ℂ_[p]
  | [], i, j => if i = j then 1 else 0
  | d :: w, i, j => ∑' m, M.ψ d i m * M.word w m j

def val (w : List (σ → Fin p)) (s : σ) : ℕ := Nat.ofDigits p (w.map fun d => d s)

def IsSum [Fintype σ] (n B : ℕ) (F : List (σ → Fin p) → ℂ_[p]) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (ζ : J → ℂ_[p]) (x y : J → σ → ℂ_[p]), Fintype.card J ≤ B ∧
    (∀ i, ζ i ^ (2 * p) = 1) ∧ (∀ i s, x i s ^ p ^ n = x i s ∧ y i s ^ p ^ n = y i s) ∧
    ∀ w, w.length = n → F w = ∑ i, ζ i * ∏ s, x i s ^ val w s * y i s ^ (p ^ n - 1 - val w s)

def Machine.Integral [Fintype σ] (M : Machine p σ) : Prop :=
  ∃ C C' : ℕ, ∀ n > 0, IsSum n ((p ^ n) ^ C') fun w => ((p : ℂ_[p]) ^ n * ((p : ℂ_[p]) ^ n - 1)) ^ C * ∑' i, M.word w i i

def Automatic [Fintype σ] (f : (σ → ℕ) → ℂ_[p]) : Prop :=
  ∃ (M : Machine p σ) (v ℓ : M.I → ℂ_[p]), M.Integral ∧ Tendsto v cofinite (𝓝 0) ∧ (∃ C, ∀ j, ‖ℓ j‖ ≤ C) ∧
    ∀ w, f (val w) = ∑' i, v i * ∑' j, M.word w i j * ℓ j

class Index (X : Type) where
  σ : Type
  [fintype : Fintype σ]
  e : X ≃ (σ → ℕ)

attribute [instance_reducible, instance] Index.fintype
variable {X Y ι : Type} [Index X] [Index Y] [Fintype ι]

instance : Index ℕ := ⟨Unit, (Equiv.funUnique Unit ℕ).symm⟩
instance : Index (X × Y) := ⟨Index.σ X ⊕ Index.σ Y, (Index.e.prodCongr Index.e).trans (Equiv.sumArrowEquivProdArrow _ _ ℕ).symm⟩
instance : Index (ι → X) := ⟨ι × Index.σ X, (Equiv.piCongrRight fun _ => Index.e).trans (Equiv.curry _ _ _).symm⟩
instance : Index (ι →₀ ℕ) := ⟨ι, Finsupp.equivFunOnFinite⟩

@[fun_prop] def Lin (φ : X → Y) : Prop :=
  ∀ t, ∃ (c : ℕ) (a : Index.σ X → ℕ), ∀ x, Index.e (φ x) t = c + ∑ s, a s * Index.e x s

@[fun_prop] def Geo (f : X → ℂ_[p]) : Prop := Automatic (f ∘ (Index.e (X := X)).symm)

def GeoSeries (f : PowerSeries ℂ_[p]) : Prop := Geo fun n : ℕ => PowerSeries.coeff n f

def GeoOp (F : X → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])) : Prop :=
  Geo fun z : X × (ι →₀ ℕ) × (ι →₀ ℕ) => (F z.1 (MvPolynomial.monomial z.2.1 1)).coeff z.2.2

def Tame (f : MvPowerSeries ι ℂ_[p]) : Prop := Geo fun z : ℕ × (ι →₀ ℕ) => MvPowerSeries.coeff z.2 (f ^ z.1)

variable (p) in
def dworkPi : ℂ_[p] := (IsAlgClosed.exists_pow_nat_eq (-p : ℂ_[p]) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)).choose

variable (p) in
theorem dworkPi_pow : dworkPi p ^ (p - 1) = -p :=
  (IsAlgClosed.exists_pow_nat_eq (-p : ℂ_[p]) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)).choose_spec

variable (p) in
theorem dworkPi_ne_zero : dworkPi p ≠ 0 := fun h => by
  have hp : p.Prime := Fact.out
  simpa [h, Nat.sub_ne_zero_of_lt hp.one_lt, hp.ne_zero] using dworkPi_pow p

end PCurvatureTheory.Diag
