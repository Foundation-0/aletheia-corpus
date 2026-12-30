import GaussianModel.Foundations.Existence.RationalFamilies.Values
import GaussianModel.Foundations.Existence.RationalFamilies.Polynomials

noncomputable section
namespace GaussianFoundations.Existence
open Filter
variable {N X ι : Type} {V W U α : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {𝓕 : Set (X → ℂ)}

variable (𝓕) in
class Functions : Prop where
  uncountable : Uncountable X
  const (c : ℂ) : (fun _ => c) ∈ 𝓕
  add {φ ψ} : φ ∈ 𝓕 → ψ ∈ 𝓕 → φ + ψ ∈ 𝓕
  mul {φ ψ} : φ ∈ 𝓕 → ψ ∈ 𝓕 → φ * ψ ∈ 𝓕
  zero_or {φ} : φ ∈ 𝓕 → (∀ᵍ x, φ x = 0) ∨ ∀ᵍ x, φ x ≠ 0

instance : Functions polynomials where
  uncountable := inferInstance
  const c := ⟨.C c, by simp⟩
  add := fun ⟨p, e⟩ ⟨q, e'⟩ => ⟨p + q, by simp [e, e']⟩
  mul := fun ⟨p, e⟩ ⟨q, e'⟩ => ⟨p * q, by simp [e, e']⟩
  zero_or := fun ⟨p, e⟩ => (eq_or_ne p 0).imp (by simp +contextual [e]) fun h => by simpa only [e] using generic_eval h

variable (𝓕) in
inductive HasCoeffs : (X → V) → Prop
  | zero : HasCoeffs fun _ => 0
  | single {φ} : φ ∈ 𝓕 → ∀ v : V, HasCoeffs fun x => φ x • v
  | add {f g} : HasCoeffs f → HasCoeffs g → HasCoeffs fun x => f x + g x

namespace HasCoeffs
variable {f g : X → V}

theorem congr (h : HasCoeffs 𝓕 f) (e : ∀ x, f x = g x) : HasCoeffs 𝓕 g := funext e ▸ h

theorem sum {s : Finset α} {f : α → X → V} (h : ∀ a ∈ s, HasCoeffs 𝓕 (f a)) : HasCoeffs 𝓕 fun x => ∑ a ∈ s, f a x :=
  (Finset.sum_induction f (HasCoeffs 𝓕) (fun _ _ => add) zero h).congr fun _ => Finset.sum_apply ..

theorem map {F : Type*} [FunLike F V W] [LinearMapClass F ℂ V W] (h : HasCoeffs 𝓕 f) (L : F) : HasCoeffs 𝓕 fun x => L (f x) := by
  induction h <;> simp [zero, single, add, *]

theorem exists_sum (h : HasCoeffs 𝓕 f) : ∃ (n : ℕ) (φ : Fin n → X → ℂ) (a : Fin n → V), (∀ j, φ j ∈ 𝓕) ∧ ∀ x, f x = ∑ j, φ j x • a j := by
  induction h with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | @single φ m v => exact ⟨1, fun _ => φ, fun _ => v, by simpa⟩
  | add _ _ h k =>
    obtain ⟨m, φ, a, p, e⟩ := h; obtain ⟨n, ψ, b, q, e'⟩ := k
    exact ⟨m + n, Fin.append φ ψ, Fin.append a b, Fin.addCases (by simpa) (by simpa), by simp [Fin.sum_univ_add, e, e']⟩

variable [Functions 𝓕]

theorem const (v : V) : HasCoeffs 𝓕 fun _ => v := by simpa using single (Functions.const (𝓕 := 𝓕) 1) v

theorem smul {φ} (m : φ ∈ 𝓕) (h : HasCoeffs 𝓕 f) : HasCoeffs 𝓕 fun x => φ x • f x := by
  induction h with
  | single n v => simpa [smul_smul] using single (Functions.mul m n) v
  | _ => simp [zero, add, *]

theorem bilin (h : HasCoeffs 𝓕 f) {g : X → W} (k : HasCoeffs 𝓕 g) (B : V →ₗ[ℂ] W →ₗ[ℂ] U) : HasCoeffs 𝓕 fun x => B (f x) (g x) := by
  induction h with
  | single m v => simpa using (k.map (B v)).smul m
  | _ => simp [zero, add, *]

variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem mul {f g : X → R} (h : HasCoeffs 𝓕 f) (k : HasCoeffs 𝓕 g) : HasCoeffs 𝓕 fun x => f x * g x := h.bilin k (.mul ℂ R)

theorem matrix_mul {ι κ μ : Type*} [Fintype κ] {f : X → Matrix ι κ R} {g : X → Matrix κ μ R} (h : HasCoeffs 𝓕 f) (k : HasCoeffs 𝓕 g) :
    HasCoeffs 𝓕 fun x => f x * g x := h.bilin k (mulLinearMap ℂ)

end HasCoeffs

theorem hasCoeffs_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] {f : X → Matrix ι κ V} : HasCoeffs 𝓕 f ↔ ∀ i j, HasCoeffs 𝓕 fun x => f x i j := by
  classical
  exact ⟨fun h i j => h.map (Matrix.entryLinearMap ℂ V i j), fun h =>
    .congr (.sum fun i _ => .sum fun j _ => (h i j).map (Matrix.singleLinearMap ℂ i j)) fun x => (f x).matrix_eq_sum_single.symm⟩

theorem hasCoeffs_polynomials {f : ℂ → V} : HasCoeffs polynomials f ↔ ∃ D, IsPoly D f := by
  refine ⟨fun h => ?_, fun ⟨D, h⟩ => h.induction (fun i _ => .single ⟨.X ^ i, by simp⟩) fun _ _ => .add⟩
  induction h with
  | zero => simp
  | single m v => obtain ⟨p, e⟩ := m; exact ⟨_, ((IsPoly.eval p).smul (.const (D := 0) v)).congr (by simp [e])⟩
  | add _ _ h k => obtain ⟨D, h⟩ := h; obtain ⟨E, k⟩ := k; exact ⟨D + E, (h.mono (by omega)).add (k.mono (by omega))⟩

theorem IsPoly.hasCoeffs {D} {f : ℂ → V} (h : IsPoly D f) : HasCoeffs polynomials f := hasCoeffs_polynomials.2 ⟨D, h⟩

namespace FunctionField
variable [Hermitian N] [Constants N] (K : FunctionField N 𝓕)

def ofVal [Finite ι] (a : X → (k N).Sub ι) : K.Sub ι := Classical.epsilon (K.HasVal · a)

theorem val_ofVal [Finite ι] {a : X → (k N).Sub ι} (h : ∃ A, K.HasVal A a) : K.HasVal (K.ofVal a) a := Classical.epsilon_spec h

def span (f : X → N) : K.Sub Unit := K.ofVal fun x => im (f x)

def act (f : X → N) (A : K.Sub Unit) : K.Sub Unit := K.ofVal fun x => f x • K.val A x

def graph (φ : X → ℂ) : K.Sub (Unit ⊕ Unit) := K.ofVal fun x => image (Matrix.fromRows (1 : Matrix Unit Unit N) (φ x • 1))

end FunctionField
end GaussianFoundations.Existence
