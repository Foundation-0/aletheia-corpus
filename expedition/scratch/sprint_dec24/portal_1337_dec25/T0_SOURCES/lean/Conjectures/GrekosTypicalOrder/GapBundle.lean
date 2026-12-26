import Conjectures.GrekosTypicalOrder.GapRealizeVar
import Conjectures.GrekosTypicalOrder.GapTable
import Conjectures.GrekosTypicalOrder.GapClass

/-!
# The label bundle of `gap.md`: classes and the finite index sets
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

/-- A representative of `r = (b + c) / 2` modulo the odd modulus `q`. -/
def rres (q b c : ℕ) : ℕ := ((b + c) * ((q + 1) / 2)) % q

theorem rres_spec {q : ℕ} (hq : Odd q) (b c : ℕ) : 2 * rres q b c ≡ b + c [MOD q] := by
  obtain ⟨k, rfl⟩ := hq
  unfold rres
  have h2 : 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 1 + 1 := by omega
  calc 2 * ((b + c) * ((2 * k + 1 + 1) / 2) % (2 * k + 1))
      ≡ 2 * ((b + c) * ((2 * k + 1 + 1) / 2)) [MOD 2 * k + 1] :=
        Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    _ = (b + c) * (2 * ((2 * k + 1 + 1) / 2)) := by ring
    _ = (b + c) * (2 * k + 1 + 1) := by rw [h2]
    _ ≡ (b + c) * 1 [MOD 2 * k + 1] := by
        refine Nat.ModEq.mul_left _ ?_
        exact Nat.add_modEq_left
    _ = b + c := by ring

theorem mem_of_modEq {q ρ : ℕ} (_hq : 0 < q) (hρ : ρ < q) {e : ℤ} (h : (ρ : ℤ) ≡ e [ZMOD (q : ℤ)]) :
    ρ = (e % (q : ℤ)).toNat := by
  have h1 : (ρ : ℤ) % (q : ℤ) = e % (q : ℤ) := h
  have h2 : (ρ : ℤ) % (q : ℤ) = ρ := Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- Classes `ρ` for `u_y` such that `u_y` and `v_y` avoid `b, c, r`. -/
theorem rho_exists {q : ℕ} (hq : 7 ≤ q) (b c r y : ℕ) :
    ∃ ρ : ℕ, ¬ ρ ≡ b [MOD q] ∧ ¬ ρ ≡ c [MOD q] ∧ ¬ ρ ≡ r [MOD q] ∧
      ¬ ρ + y + b ≡ 3 * c [MOD q] ∧ ¬ ρ + y + c ≡ 3 * c [MOD q] ∧
      ¬ ρ + y + r ≡ 3 * c [MOD q] := by
  let L : Finset ℤ := {(b : ℤ), (c : ℤ), (r : ℤ), 3 * (c : ℤ) - y - b, 3 * (c : ℤ) - y - c,
    3 * (c : ℤ) - y - r}
  let B : Finset ℕ := L.image (fun e : ℤ => (e % (q : ℤ)).toNat)
  have hcard : B.card < (Finset.range q).card := by
    have : B.card ≤ 6 := le_trans Finset.card_image_le Finset.card_le_six
    simp only [Finset.card_range]; omega
  obtain ⟨ρ, hρ, hρB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hρq : ρ < q := Finset.mem_range.1 hρ
  have hq0 : 0 < q := by omega
  have key : ∀ e ∈ L, ¬ ((ρ : ℤ) ≡ e [ZMOD (q : ℤ)]) := by
    intro e he h
    exact hρB (Finset.mem_image.2 ⟨e, he, (mem_of_modEq hq0 hρq h).symm⟩)
  have shift : ∀ (y' x : ℕ) (e : ℤ), ρ + y' + x ≡ 3 * c [MOD q] → e = 3 * (c : ℤ) - y' - x →
      (ρ : ℤ) ≡ e [ZMOD (q : ℤ)] := by
    intro y' x e h he
    have h1 := (Int.natCast_modEq_iff.2 h)
    rw [Int.modEq_iff_dvd] at h1 ⊢
    convert h1 using 1
    push_cast
    rw [he]; ring
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact key b (by simp [L]) (Int.natCast_modEq_iff.2 h)
  · intro h; exact key c (by simp [L]) (Int.natCast_modEq_iff.2 h)
  · intro h; exact key r (by simp [L]) (Int.natCast_modEq_iff.2 h)
  · intro h; exact key _ (by simp [L]) (shift y b _ h rfl)
  · intro h; exact key _ (by simp [L]) (shift y c _ h rfl)
  · intro h; exact key _ (by simp [L]) (shift y r _ h rfl)

end

end GapForms

end GrekosTypicalOrder
