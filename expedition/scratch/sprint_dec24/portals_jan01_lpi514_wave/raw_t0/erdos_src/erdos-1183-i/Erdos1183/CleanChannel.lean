import Erdos1183.CleanFive

/-!
A channel can consist of arbitrarily many arithmetic batches. The
class-dependent anchor factor and the reciprocal mass scale are kept
separate from row-length costs. All hypotheses below are proved for
the explicit batch and closed under products of coprime periods.
-/
namespace Erdos1183.Fast
open Finset
noncomputable section

structure Channel where
  Alphabet : Type
  Class : Type
  [alphabetDec : DecidableEq Alphabet]
  [classDec : DecidableEq Class]
  [alphabetFin : Fintype Alphabet]
  [classFin : Fintype Class]
  batches : ℕ
  primes : ℕ
  period : ℕ
  symbol : ℕ → Alphabet
  index : ℕ → Class
  U : Class → ℕ
  ratio : Class → ℝ

attribute [instance] Channel.alphabetDec Channel.classDec Channel.alphabetFin Channel.classFin

namespace Channel

def A (C : Channel) (k : C.Class) : ℝ := C.U k * C.ratio k

def word (C : Channel) (s n d : ℕ) (i : Fin s) : C.Alphabet :=
  C.symbol (n + i.val*d)

def literal (C : Channel) (s : ℕ) (x : ℕ × ℕ) : Fin s → C.Alphabet :=
  C.word s x.1 x.2

def withIndex (C : Channel) (s : ℕ) (x : ℕ × ℕ) :=
  (C.literal s x, C.index x.2)

def anchorLoss (C : Channel) (s : ℕ) := (anchorBudget s)^C.batches

def massLoss (C : Channel) (s : ℕ) := (106*frequencyBudget s)^C.batches

def fiveLoss (C : Channel) (s : ℕ) := (fiveBudget s)^C.batches

def gain (C : Channel) : ℝ := 6^C.batches * ((4:ℝ)/5)^C.primes

def Anchored (C : Channel) {s : ℕ} (i : Fin s) (T : Finset (ℕ × ℕ)) :=
  ∀ x ∈ T, ∀ y ∈ T, C.literal s x i = C.literal s y i

def Matches (C : Channel) {s : ℕ} (t : Fin 4 → Fin s) (d : ℕ) (N : Finset ℕ) :=
  ∀ n ∈ N, ∀ m ∈ N, ∀ i, C.word s n d (t i) = C.word s m d (t i)

def AnchorCount (C : Channel) : Prop :=
  ∀ {s : ℕ} (k : C.Class) (i : Fin s) (T : Finset (ℕ × ℕ)),
  (∀ x ∈ T, C.index x.2 = k) → C.Anchored i T →
    ((T.image (C.literal s)).card : ℝ) ≤ C.anchorLoss s * C.A k

def MassCount (C : Channel) : Prop :=
  ∀ {s : ℕ} (t : Fin 4 → Fin s), StrictMono t →
  ∀ (d : ℕ) (N : Finset ℕ), (∀ n ∈ N, n < C.period) → C.Matches t d N →
    C.U (C.index d) * N.card ≤ C.massLoss s * C.period

def FiveCount (C : Channel) : Prop :=
  ∀ {s : ℕ} (t : Fin 5 → Fin s), StrictMono t →
  ∀ (T : Finset (ℕ × ℕ)), (∀ j, C.Anchored (t j) T) →
    (T.image (C.withIndex s)).card ≤ C.fiveLoss s

structure Valid (C : Channel) : Prop where
  positive : 0 < C.period
  cyclic : ∀ {a b : ℕ}, a ≡ b [MOD C.period] → C.symbol a = C.symbol b
  alphabet : Fintype.card C.Alphabet ≤ C.period
  classes : Fintype.card C.Class ≤ 3^C.batches * 2^C.primes
  u_pos : ∀ k, 0 < C.U k
  u_le : ∀ k, C.U k ≤ C.period
  ratio_nn : ∀ k, 0 ≤ C.ratio k
  sum_ratio : (∑ k, C.ratio k) ≤ C.gain
  anchored : C.AnchorCount
  mass : C.MassCount
  five : C.FiveCount

section Consequences
variable {C : Channel} {s n m a d L : ℕ} {t : Fin 4 → Fin s}

theorem Valid.A_nn (h : C.Valid) (k : C.Class) : 0 ≤ C.A k :=
  mul_nonneg (Nat.cast_nonneg _) (h.ratio_nn k)

theorem Valid.A_div_U (h : C.Valid) (k : C.Class) :
    C.A k / C.U k = C.ratio k := by
  have hp : 0 < (C.U k : ℝ) := by exact_mod_cast h.u_pos k
  rw [A, mul_div_cancel_left₀ _ hp.ne']

theorem Valid.sum_A_div_U (h : C.Valid) :
    ∑ k, C.A k / C.U k ≤ C.gain := by
  simp only [h.A_div_U]
  exact h.sum_ratio

theorem Valid.move (h : C.Valid) (he : n ≡ m [MOD C.period]) :
    C.word s n d = C.word s m d := by
  funext i
  exact h.cyclic (he.add_right _)

theorem Valid.residue_count (h : C.Valid) (ht : StrictMono t)
    (N : Finset ℕ) (hw : C.Matches t d N) :
    C.U (C.index d) * (N.image (· % C.period)).card ≤ C.massLoss s * C.period := by
  apply h.mass t ht
  · intro x hx
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    exact Nat.mod_lt _ h.positive
  · intro x hx y hy j
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    rw [h.move (Nat.mod_modEq n _), h.move (Nat.mod_modEq m _)]
    exact hw n hn m hm j

theorem Valid.interval (h : C.Valid) (ht : StrictMono t) (hL : C.period ≤ L)
    (N : Finset ℕ) (hr : ∀ n ∈ N, a ≤ n ∧ n < a+L) (hw : C.Matches t d N) :
    C.U (C.index d) * N.card ≤ 2 * C.massLoss s * L :=
  interval_transfer hL N hr (h.residue_count ht N hw)

theorem Valid.wrap (h : C.Valid) (ht : StrictMono t) (hL : C.period ≤ L)
    (N : Finset ℕ) (hr : ∀ n ∈ N, n < L)
    (hw : ∀ n ∈ N, ∀ m ∈ N, ∀ i,
      C.word s ((a+n)%C.period) d (t i) = C.word s ((a+m)%C.period) d (t i)) :
    C.U (C.index d) * N.card ≤ 2 * C.massLoss s * L := by
  have hcard : (N.image (fun x => a+x)).card = N.card :=
    card_image_of_injOn (fun _ _ _ _ he => Nat.add_left_cancel he)
  rw [← hcard]
  apply h.interval (a := a) ht hL
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (hr n hn) _⟩
  · intro x hx y hy j
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    have he := hw n hn m hm j
    rwa [h.move (Nat.mod_modEq (a+n) _), h.move (Nat.mod_modEq (a+m) _)] at he

end Consequences
end Channel
end
end Erdos1183.Fast
