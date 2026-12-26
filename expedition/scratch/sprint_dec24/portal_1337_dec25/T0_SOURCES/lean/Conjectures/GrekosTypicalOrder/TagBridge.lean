import Conjectures.GrekosTypicalOrder.RichInf

/-!
# From tagged richness to plain richness

If `T` is rich for the tagged specifications modulo `m * k0` (residues modulo `m` in a set `A`
with more than half of the classes), then it is rich modulo `k0` for every pair of classes,
whenever `k0` is coprime to `m`.  This lets the output of the change of modulus feed the next
stage.
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem richI_tag_to_plain {T : Set ℕ} {Ks : Finset ℕ} {m q c lo : ℕ} {A Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} (hm : 0 < m) (hAl : ∀ a ∈ A, a < m) (hAc : m < 2 * A.card)
    (hcop : ∀ k0 ∈ Ks, 0 < k0 ∧ Nat.Coprime m k0)
    (hT : RichI T (okTag Ks m A q c) lo Ex f) :
    RichI T (okC Ks q c) lo Ex (fun k s => f (m * k) s) := by
  intro k0 i hi j hj s h1 h3 hok h5
  obtain ⟨hk0, hs⟩ := hok
  obtain ⟨hk0p, hco⟩ := hcop k0 hk0
  obtain ⟨a, ha, b', hb', hab⟩ := exists_add_mod_of_card_gt_half hm A hAl hAc s
  let I' := Nat.chineseRemainder hco a i
  let J' := Nat.chineseRemainder hco b' j
  have hI1 : (I' : ℕ) ≡ a [MOD m] := I'.2.1
  have hI2 : (I' : ℕ) ≡ i [MOD k0] := I'.2.2
  have hJ1 : (J' : ℕ) ≡ b' [MOD m] := J'.2.1
  have hJ2 : (J' : ℕ) ≡ j [MOD k0] := J'.2.2
  have hIl : (I' : ℕ) < m * k0 := Nat.chineseRemainder_lt_mul hco a i (by omega) (by omega)
  have hJl : (J' : ℕ) < m * k0 := Nat.chineseRemainder_lt_mul hco b' j (by omega) (by omega)
  have hsum : s ≡ (I' : ℕ) + J' [MOD m * k0] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨?_, ?_⟩
    · exact hab.symm.trans (hI1.add hJ1).symm
    · exact h5.trans (hI2.add hJ2).symm
  have hIA : (I' : ℕ) % m ∈ A := by
    rw [hI1, Nat.mod_eq_of_lt (hAl a ha)]; exact ha
  have hJA : (J' : ℕ) % m ∈ A := by
    rw [hJ1, Nat.mod_eq_of_lt (hAl b' hb')]; exact hb'
  have h := hT (m * k0) I' hIl J' hJl s h1 h3 ⟨⟨k0, hk0, rfl⟩, hIA, hJA, hs⟩ hsum
  refine h.trans ?_
  unfold PairCntS PairCnt
  refine card_le_card ?_
  intro u hu
  simp only [mem_filter] at hu ⊢
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := hu
  exact ⟨hu0, (Nat.ModEq.of_mul_left m hu1).trans hI2, hu2,
    (Nat.ModEq.of_mul_left m hu3).trans hJ2, hu4⟩

end GrekosTypicalOrder
