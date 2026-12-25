import Conjectures.GrekosTypicalOrder.Cover
import Conjectures.GrekosTypicalOrder.Classes

/-!
# Richness of windows with allowed residue classes

* `exists_add_mod_of_card_gt_half`: if more than half of the residues modulo `m` lie in `A`,
  every `s` is `a + b` modulo `m` with `a, b ∈ A`.
* `rich_window_gen`: the window `{x ∈ [J, Y] : x ≡ c (q), x mod m ∈ A}` is rich.
* `rich_filter`: restricting a rich set to elements whose residue modulo `p` is allowed keeps
  richness for the admissible specifications (`pairs.md`, the set `V₀`).
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem exists_add_mod_of_card_gt_half {m : ℕ} (hm : 0 < m) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < m) (hcard : m < 2 * A.card) (s : ℕ) :
    ∃ a ∈ A, ∃ b ∈ A, a + b ≡ s [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod m)) (A : Set ℕ) := by
    intro a ha b hb h
    have := (ZMod.natCast_eq_natCast_iff' a b m).1 h
    rwa [Nat.mod_eq_of_lt (hA a ha), Nat.mod_eq_of_lt (hA b hb)] at this
  have hc : m < 2 * (A.image (fun a : ℕ => (a : ZMod m))).card := by
    rw [card_image_of_injOn hinj]; exact hcard
  have := exists_add_of_card_gt_half (p := m) (A.image (fun a : ℕ => (a : ZMod m)))
    (by simpa [ZMod.card] using hc) (s : ZMod m)
  obtain ⟨_, ha', _, hb', hab⟩ := this
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
  refine ⟨a, ha, b, hb, ?_⟩
  have : ((a + b : ℕ) : ZMod m) = (s : ZMod m) := by push_cast; exact hab
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this

theorem rich_window_gen {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hmq : Nat.Coprime m q)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a < m) (hcard : m < 2 * A.card)
    (c J Y : ℕ) (Ks : Finset ℕ) (B : ℕ)
    (hKs : ∀ k ∈ Ks, 0 < k ∧ Nat.Coprime (m * q) k ∧ m * q * k ≤ B) :
    Rich ((Ico J (Y + 1)).filter (fun x => x ≡ c [MOD q] ∧ x % m ∈ A)) (okC Ks q c)
      (2 * J) (Y + J) ∅ (fun _ s => ((s + 1) / 2 - J) / B) := by
  intro k i hi j hj s h1 h2 _ ⟨hk, hs1⟩ hs2
  obtain ⟨hk0, hcop, hB⟩ := hKs k hk
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_mod_of_card_gt_half hm A hA hcard s
  obtain ⟨w, hw1, hw2⟩ := Nat.chineseRemainder hmq a c
  set L := ((s + 1) / 2 - J) / (m * q * k) with hL
  have hfB : ((s + 1) / 2 - J) / B ≤ L :=
    Nat.div_le_div_left hB (Nat.mul_pos (Nat.mul_pos hm hq) hk0)
  refine hfB.trans ?_
  have hc := le_card_pairs_class (Nat.mul_pos hm hq) hk0 hcop w i J L
  refine hc.trans (card_le_card ?_)
  intro u hu
  simp only [mem_filter, mem_Ico] at hu ⊢
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  have hlm : L * (m * q * k) ≤ (s + 1) / 2 - J := Nat.div_mul_le_self _ _
  have hu5 : 2 * u < s := by omega
  have hum : u ≡ a [MOD m] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hmq).2 hu3
    exact this.1.trans hw1
  have huq : u ≡ c [MOD q] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hmq).2 hu3
    exact this.2.trans hw2
  have hsum : s - u + u ≡ a + b [MOD m] := by
    rw [show s - u + u = s by omega]; exact hab.symm
  have hsm : s - u ≡ b [MOD m] := by
    have e3 : s - u + u ≡ b + a [MOD m] := by
      have := hsum
      rwa [add_comm a b] at this
    exact Nat.ModEq.add_right_cancel hum e3
  have hsq : s - u ≡ c [MOD q] := by
    have e1 : s - u + u ≡ 2 * c [MOD q] := by rw [show s - u + u = s by omega]; exact hs1
    have e2 : s - u + u ≡ c + c [MOD q] := by rw [← two_mul]; exact e1
    exact Nat.ModEq.add_right_cancel huq e2
  have hsk : s - u ≡ j [MOD k] := by
    have e1 : s - u + u ≡ i + j [MOD k] := by rw [show s - u + u = s by omega]; exact hs2
    have e2 : s - u + u ≡ j + i [MOD k] := by rw [add_comm j i]; exact e1
    exact Nat.ModEq.add_right_cancel hu4 e2
  have hua : u % m ∈ A := by
    have : u % m = a := by
      rw [hum]; exact Nat.mod_eq_of_lt (hA a ha)
    rw [this]; exact ha
  have hsb : (s - u) % m ∈ A := by
    have : (s - u) % m = b := by rw [hsm]; exact Nat.mod_eq_of_lt (hA b hb)
    rw [this]; exact hb
  exact ⟨⟨⟨hu1, by omega⟩, huq, hua⟩, hu4, ⟨⟨by omega, by omega⟩, hsq, hsb⟩, hsk, by omega⟩

/-- Restricting to allowed residues modulo `p`: the pairs with both residues allowed survive. -/
theorem rich_filter {V : Finset ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {lo hi : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} (hV : Rich V ok lo hi Ex f) (p : ℕ) (Ap : Finset ℕ) :
    Rich (V.filter (fun v => v % p ∈ Ap))
      (fun k i j s => k = p ∧ i ∈ Ap ∧ j ∈ Ap ∧ ok k i j s) lo hi Ex f := by
  intro k i hi j hj s h1 h2 h3 ⟨hkp, hiA, hjA, hok⟩ h5
  subst hkp
  refine (hV k i hi j hj s h1 h2 h3 hok h5).trans (card_le_card ?_)
  intro u hu
  simp only [mem_filter] at hu ⊢
  obtain ⟨huV, hu1, hsu, hu2, hu3⟩ := hu
  have e1 : u % k = i := by rw [hu1]; exact Nat.mod_eq_of_lt hi
  have e2 : (s - u) % k = j := by rw [hu2]; exact Nat.mod_eq_of_lt hj
  exact ⟨⟨huV, by rw [e1]; exact hiA⟩, hu1, ⟨hsu, by rw [e2]; exact hjA⟩, hu2, hu3⟩

end GrekosTypicalOrder
