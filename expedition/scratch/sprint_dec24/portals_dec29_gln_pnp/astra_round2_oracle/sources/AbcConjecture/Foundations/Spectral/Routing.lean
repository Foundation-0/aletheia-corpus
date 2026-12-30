module

public import AbcConjecture.Foundations.Spectral.RingIdentity
import AbcConjecture.Foundations.Spectral.Routing.CayleyExpander
import AbcConjecture.Foundations.Spectral.Routing.TreeMetricCuts
import AbcConjecture.Foundations.Spectral.Routing.Permutation

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace Spectral
open Diagonal

theorem exists_cayley (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → F2, Submodule.span F2 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → F2) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → F2) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  ExpanderRouting.exists_cayley a

theorem isSignTensorNetworkContractionWire_sum {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {Leg : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (hJ : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, Leg v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, IsSignTensorNetworkContractionWire en (fun _ => l) (t j)) :
    IsSignTensorNetworkContractionWire en (fun _ => l + w) (∑ j ∈ s, t j) :=
  ExpanderRouting.isSignTensorNetworkContractionWire_sum hc hJ t s ht

private theorem exp_neg_le {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open ExpanderRouting in
private theorem normalForm_along
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (hJ : J ≤ 2 ^ n)
    (h : ApproxMod1 (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (pw n (along π (Fin (2 ^ β))))
      (pw n (edges en (Fin (2 ^ l))))) :
    NormalForm (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (IsSignTensorNetworkContractionWire en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => exists_image_signImage (A j) fun _ => r
  have hgood : ∀ j, IsSignTensorNetworkContractionWire en (fun _ => l * n) (t j) := fun j =>
    isSignTensorNetworkContractionWire_iff.2 ((ht j).of_card_eq (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have hzero : IsSignTensorNetworkContractionWire (Leg := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    isSignTensorNetworkContractionWire_iff.2 image_zero
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine NormalForm.collect (J := 2 ^ n) (fun t s ht => isSignTensorNetworkContractionWire_sum en hc le_rfl t s ht) ?_
  refine normalForm_of_approx (b := l * n * Fintype.card P + n) hzero (by positivity) t hgood e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) hJ fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (isSignTensorNetworkContractionWire_iff.1 (hgood j)).abs_le x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast hJ
  · have := h fun v => r (x v)
    simp only [hA, r, tensorPow_along] at this
    simpa [along, apply_ite] using this

open ExpanderRouting in
private theorem normalForm_of_tLe
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : TensorLeModOne cubicOnset (along π (Fin (2 ^ β))) (edges en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      NormalForm (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (IsSignTensorNetworkContractionWire en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have honset : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, hJ, A, e, Z, hA⟩ := h _ hs n honset (1 / 2 ^ (C' * n))
  refine normalForm_along hc π hC' hn0 (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at hJ
    exact_mod_cast hJ
  · refine le_trans (le_of_eq ?_) (exp_neg_le (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem ratedCayleyRouting_of_tree (h : ¬ NonTree cubicOnset) : RatedCayleyRouting := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, hspan, hexp⟩ := exists_cayley a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → F2) × Fin (4 ^ a) → Bool → Fin (a * a) → F2 := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → F2) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => ExpanderRouting.connected_of_expansion hD hexp S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => normalForm_of_tLe hc π (ExpanderRouting.along_tLe_edges h en hexp π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hspan, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end Spectral

end AbcFoundations
