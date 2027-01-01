import Erdos1183.FastNew

/-! One infinite prefix sequence, finite observations at every stage. -/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

variable {a b c p q r n t u v i j k : ℕ} {S T : Finset ℕ}


def sizeBase (p r : ℕ) := r+p.primeFactors.card+65

def nextBatch (p r : ℕ) : Channel :=
  (fresh (S := p.primeFactors) (r := r) (u := sizeBase p r) le_rfl).choose

theorem next_spec (p r : ℕ) :
    Fresh p.primeFactors r (sizeBase p r) (nextBatch p r) :=
  (fresh (S := p.primeFactors) (r := r) (u := sizeBase p r) le_rfl).choose_spec

def chain (r : ℕ → ℕ) : ℕ → Channel
  | 0 => nextBatch 1 (r 0)
  | j+1 => let C := chain r j
           C.prod (nextBatch C.period (r (j+1)))

namespace Fresh
variable {C : Channel}

theorem coprime (h : Fresh p.primeFactors r u C) (hp : 0 < p) : p.Coprime C.period :=
  (Nat.disjoint_primeFactors hp.ne' h.valid.positive.ne').mp h.avoid.symm

theorem sparse (h : Fresh S r u C) (hs : Sparse S) (hu : r + S.card + 65 ≤ u) :
    Sparse (S ∪ C.period.primeFactors) := by
  apply hs.append
  intro p hp
  exact (Nat.pow_le_pow_left (by have := h.small; omega) 2).trans (h.low p hp)

theorem odd (h : Fresh S r u C) (hu : 65 ≤ u) : Nat.Coprime 2 C.period := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hd
  have hv := h.low 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,h.valid.positive.ne'⟩)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) u
  omega

end Fresh

namespace chain

variable (r : ℕ → ℕ)

theorem valid (i : ℕ) : (chain r i).Valid := by
  induction i with
  | zero => exact (next_spec 1 _).valid
  | succ i ih =>
    rw [chain]
    exact ih.prod (next_spec _ _).valid ((next_spec _ _).coprime ih.positive)

theorem batches (i : ℕ) : (chain r i).batches = i+1 := by
  induction i with
  | zero => exact (next_spec 1 _).batches
  | succ i ih =>
    rw [chain]
    change (chain r i).batches + (nextBatch _ _).batches = _
    rw [ih,(next_spec _ _).batches]

theorem primes (i : ℕ) : (chain r i).primes = ∑ h ∈ range (i+1), r h := by
  induction i with
  | zero => rw [chain,zero_add,sum_range_one]; exact (next_spec 1 (r 0)).primes
  | succ i ih =>
    rw [chain,sum_range_succ]
    change (chain r i).primes + (nextBatch _ _).primes = _
    rw [ih,(next_spec _ _).primes]

theorem divides {i j : ℕ} (h : i ≤ j) : (chain r i).period ∣ (chain r j).period := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [chain]
    exact dvd_mul_of_dvd_left ih _

theorem symbols {i j n m : ℕ} (h : i ≤ j)
    (he : (chain r j).symbol n = (chain r j).symbol m) :
    (chain r i).symbol n = (chain r i).symbol m := by
  induction j, h using Nat.le_induction with
  | base => exact he
  | succ j _ ih =>
    rw [chain] at he
    exact ih (congrArg Prod.fst he)

end chain

end
end Erdos1183.Fast
