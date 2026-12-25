import Conjectures.GrekosTypicalOrder.ChangeModulusInfK
import Conjectures.GrekosTypicalOrder.Superlog

/-!
# From tagged richness to plain richness (all coprime moduli)
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem richI_tag_to_plainK {T : Set ℕ} {D m q c lo : ℕ} {A Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} (hm : 0 < m) (hmD : m ∣ D) (hAl : ∀ a ∈ A, a < m) (hAc : m < 2 * A.card)
    (hT : RichI T (okTagK D m A q c) lo Ex f) :
    RichI T (Architecture.okK (D * q) q c) lo Ex
      (fun k s => if 4 * (m * k) ^ 4 + 2 ≤ s then f (m * k) s else 0) := by
  intro k0 i hi j hj s h1 h3 hok h5
  obtain ⟨hk0, hco, hs, _⟩ := hok
  by_cases hthr : 4 * (m * k0) ^ 4 + 2 ≤ s
  swap
  · simp [hthr]
  simp only [hthr, ite_true]
  have hco' : Nat.Coprime k0 D := Nat.Coprime.coprime_mul_right_right hco
  have hcom : Nat.Coprime m k0 := (Nat.Coprime.coprime_dvd_right hmD hco').symm
  obtain ⟨a, ha, b', hb', hab⟩ := exists_add_mod_of_card_gt_half hm A hAl hAc s
  let I' := Nat.chineseRemainder hcom a i
  let J' := Nat.chineseRemainder hcom b' j
  have hI1 : (I' : ℕ) ≡ a [MOD m] := I'.2.1
  have hI2 : (I' : ℕ) ≡ i [MOD k0] := I'.2.2
  have hJ1 : (J' : ℕ) ≡ b' [MOD m] := J'.2.1
  have hJ2 : (J' : ℕ) ≡ j [MOD k0] := J'.2.2
  have hIl : (I' : ℕ) < m * k0 := Nat.chineseRemainder_lt_mul hcom a i (by omega) (by omega)
  have hJl : (J' : ℕ) < m * k0 := Nat.chineseRemainder_lt_mul hcom b' j (by omega) (by omega)
  have hsum : s ≡ (I' : ℕ) + J' [MOD m * k0] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcom).1 ⟨?_, ?_⟩
    · exact hab.symm.trans (hI1.add hJ1).symm
    · exact h5.trans (hI2.add hJ2).symm
  have hIA : (I' : ℕ) % m ∈ A := by
    rw [hI1, Nat.mod_eq_of_lt (hAl a ha)]; exact ha
  have hJA : (J' : ℕ) % m ∈ A := by
    rw [hJ1, Nat.mod_eq_of_lt (hAl b' hb')]; exact hb'
  have h := hT (m * k0) I' hIl J' hJl s h1 h3 ⟨⟨k0, hk0, hco, rfl⟩, hIA, hJA, hs, hthr⟩ hsum
  refine h.trans ?_
  unfold PairCntS PairCnt
  refine card_le_card ?_
  intro u hu
  simp only [mem_filter] at hu ⊢
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := hu
  exact ⟨hu0, (Nat.ModEq.of_mul_left m hu1).trans hI2, hu2,
    (Nat.ModEq.of_mul_left m hu3).trans hJ2, hu4⟩

theorem superlog_ite {g : ℕ → ℕ} (hg : Superlog g) (t : ℕ) :
    Superlog (fun s => if t ≤ s then g s else 0) := by
  intro u
  obtain ⟨L, hL⟩ := hg u
  refine ⟨max L t, fun s hs => ?_⟩
  have h1 : t ≤ s := (le_max_right _ _).trans hs
  simp only [h1, ite_true]
  exact hL s ((le_max_left _ _).trans hs)

end GrekosTypicalOrder
