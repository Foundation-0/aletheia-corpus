module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.TripodContact
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def Lowers (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toPP.defEnd) : Prop := ∀ j, (P j).mapEnd f ≤ P (j - n)

namespace Lowers
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toPP.defEnd}

theorem mono (anti : Antitone P) (h : Lowers P m f) (hmn : m ≤ n) : Lowers P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one : Lowers P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem zero : Lowers P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem add (hf : Lowers P n f) (hg : Lowers P n g) : Lowers P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : Lowers P n f) : Lowers P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : Lowers P m f) (hg : Lowers P n g) : Lowers P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end Lowers

variable (G : IntGrading M) {P : ℤ → M.Sub Unit}

theorem lowers_fn_sum {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, Lowers P n (G.fn (f a))) :
    Lowers P n (G.fn (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => Lowers P n (G.fn g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.fn_add]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.fn_smul, zero_smul]; exact Lowers.zero

theorem binomFn_zero (a b : ℤ) : binomFn K a b 0 = 1 := by
  funext i; simp [binomFn]

theorem binomFn_succ (n : ℕ) : binomFn K (-1) 0 (n + 1) = binomFn K (-1) (-1) n + binomFn K (-1) (-1) (n + 1) := by
  funext i
  simp only [binomFn, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem binomFn_inv (n : ℕ) : binomFn K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), binomFn K 1 1 a * binomFn K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [binomFn, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

theorem lowers_pascal (anti : Antitone P) (h : ∀ n, Lowers P n (G.fn (binomFn K (-1) (-1) n))) (n : ℕ) :
    Lowers P n (G.fn (binomFn K (-1) 0 n)) := by
  cases n with
  | zero => rw [binomFn_zero, G.fn_one]; exact Lowers.one
  | succ n => rw [binomFn_succ, G.fn_add]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem lowers_inv (h : ∀ n, Lowers P n (G.fn (binomFn K (-1) (-1) n))) (n : ℕ) :
    Lowers P n (G.fn (binomFn K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [binomFn_zero, G.fn_one]; exact Lowers.one
    | succ n =>
      rw [binomFn_inv, G.fn_smul]
      refine (lowers_fn_sum G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.fn_mul] at this

end AbcFoundations.JetTheory.TripodContact
