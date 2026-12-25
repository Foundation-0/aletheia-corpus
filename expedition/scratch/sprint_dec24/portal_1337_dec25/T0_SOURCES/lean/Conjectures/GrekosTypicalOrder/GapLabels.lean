import Conjectures.GrekosTypicalOrder.FinalThin
import Conjectures.GrekosTypicalOrder.GapCMK

/-!
# The labels of the gap construction (interface) and the coverage argument

`GapLabelsExist` is the exact statement that the finite labels of `gap.md` and `finite.md` exist.
`final_cover` is the coverage argument of "Restoring coverage" on top of `final_thin`.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

/-- Hypotheses available for the labels (from `gap_cmK`). -/
structure GapInput (O C : Finset ℕ) (T : Set ℕ) (M b q c : ℕ) : Prop where
  hCO : C ⊆ O
  hbC : b ∈ C
  hq6 : Nat.Coprime q 6
  hq0 : 0 < q
  hq24 : 24 < q
  hOcl : ∀ r, ∃ o ∈ O, o ≡ r [MOD q]
  hOb : ∀ o ∈ O, o ≡ b [MOD q] → o = b
  hTc : ∀ t ∈ T, t ≡ c [MOD q]
  hTM : ∀ t ∈ T, M < t
  hTO : ∀ t ∈ T, t ∉ O
  hmarks : ∀ x ∈ C, ¬ x ≡ c [MOD q] ∧ ¬ c + b ≡ 2 * x [MOD q]
  hun : ∀ x ∈ C, UniqueAt ((O : Set ℕ) ∪ T) x

/-- Existence of the finite labels `F`, `n` of `gap.md`: all cutoffs `J, Lc` and the lower bound
`Λ` are chosen first, and the bound `Kc` on `|F|` does not depend on them. -/
def GapLabelsExist (O C : Finset ℕ) (T : Set ℕ) (b q c : ℕ) : Prop :=
  ∃ Kc : ℕ, ∀ J Lc Λ : ℕ, ∃ (F : Finset ℕ) (n : ℕ),
    O ⊆ F ∧ F.card ≤ Kc ∧ (∀ f ∈ F, f ∈ O ∨ J < f) ∧ Λ ≤ n ∧ n ≡ b + 3 * c [MOD q] ∧
    (∀ f ∈ F, f ≡ b [MOD q] → f = b) ∧ (∀ f ∈ F, f ∈ T → J < f) ∧
    (∀ x ∈ C, UniqueAt ((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) x) ∧
    n ∉ 4 • (((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) \ {b}) ∧
    (∀ p ∈ O, ∀ f ∈ F, ∀ f' ∈ F, f ≠ b → f' ≠ b → f + f' ≤ n → f + f' ≡ b + c [MOD q] →
      (p + n - f - f' ∈ 3 • (F : Set ℕ) ∨
       ∃ p' ∈ F, p' ≡ p [MOD q] ∧ p' ≤ p + n - f - f' ∧ Lc ≤ p + n - f - f' - p' ∧
        ∀ h ∈ F, ∀ h' ∈ F, h ≠ b → h' ≠ b → p + n - f - f' - p' + h + h' = n →
          p + n - f - f' ∈ 3 • (F : Set ℕ)))


theorem final_cover {F O C : Finset ℕ} {T I : Set ℕ} {Ex : Finset ℕ} {q c b n L Lh N : ℕ}
    (hq0 : 0 < q) (hCO : C ⊆ O) (hOF : O ⊆ F)
    (hOcl : ∀ r, ∃ o ∈ O, o ≡ r [MOD q])
    (hOL : ∀ o ∈ O, o + Lh ≤ L) (hncl : n ≡ b + 3 * c [MOD q]) (hLh6 : 6 ≤ Lh)
    (hExlt : ∀ z ∈ Ex, z < Lh)
    (hcovOT : ∀ g, N ≤ g → g ∈ 3 • ((O : Set ℕ) ∪ T))
    (hpair : ∀ s, Lh ≤ s → s ≡ 2 * c [MOD q] → s ∉ Ex → s ∉ finalZs F C b n →
      ∃ u ∈ I, ∃ v ∈ I, u < v ∧ u + v = s)
    (hook : ∀ p ∈ O, ∀ f ∈ F, ∀ f' ∈ F, f ≠ b → f' ≠ b → f + f' ≤ n →
      f + f' ≡ b + c [MOD q] →
      (p + n - f - f' ∈ 3 • (F : Set ℕ) ∨
       ∃ p' ∈ F, p' ≡ p [MOD q] ∧ p' ≤ p + n - f - f' ∧ Lh ≤ p + n - f - f' - p' ∧
        ∀ h ∈ F, ∀ h' ∈ F, h ≠ b → h' ≠ b → p + n - f - f' - p' + h + h' = n →
          p + n - f - f' ∈ 3 • (F : Set ℕ))) :
    ∀ g, N ≤ g → g ∈ 3 • ((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) := by
  intro g hg
  have hmono : g ∈ 3 • (F : Set ℕ) → g ∈ 3 • ((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) :=
    fun h => three_of_small h (fun x hx _ => Or.inl hx)
  by_cases hgL : g ≤ L
  · refine three_of_small (hcovOT g hg) ?_
    intro x hx hxg
    rcases hx with hx | hx
    · exact Or.inl (Finset.mem_coe.2 (hOF (Finset.mem_coe.1 hx)))
    · exact Or.inr (Or.inl ⟨hx, by omega⟩)
  · push Not at hgL
    have hZcases : ∀ s, s ∈ finalZs F C b n → Lh ≤ s →
        (∃ x ∈ C, ∃ f ∈ F, s = x + f) ∨
        (∃ h ∈ F, ∃ h' ∈ F, h ≠ b ∧ h' ≠ b ∧ s + h + h' = n) := by
      intro s hs hsL
      simp only [finalZs, mem_union, mem_image, mem_product, Prod.exists] at hs
      rcases hs with ⟨x, f, ⟨hx, hf⟩, he⟩ | ⟨h, h', ⟨hh, hh'⟩, he⟩
      · exact Or.inl ⟨x, hx, f, hf, he.symm⟩
      · rw [mem_erase] at hh hh'
        exact Or.inr ⟨h, hh.2, h', hh'.2, hh.1, hh'.1, by omega⟩
    have hviaPair : ∀ p' ∈ F, p' ≤ g → Lh ≤ g - p' → g - p' ≡ 2 * c [MOD q] →
        g - p' ∉ finalZs F C b n → g ∈ 3 • ((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) := by
      intro p' hp' hp'g hL hcl hZ
      obtain ⟨u, hu, v, hv, huv, hsum⟩ := hpair (g - p') hL hcl
        (fun h => absurd (hExlt _ h) (by omega)) hZ
      exact mem_three.2 ⟨p', Or.inl (Finset.mem_coe.2 hp'), u, Or.inr (Or.inr hu), v,
        Or.inr (Or.inr hv), by omega⟩
    obtain ⟨p, hp, hpcl⟩ := hOcl (g + (q - 1) * (2 * c))
    have hpL := hOL p hp
    have hpg : p ≤ g := by omega
    have hs0 : g - p ≡ 2 * c [MOD q] := sub_class hq0 hpg hpcl
    by_cases hZ0 : g - p ∈ finalZs F C b n
    · rcases hZcases _ hZ0 (by omega) with ⟨x, hx, f, hf, he⟩ | ⟨h, hh, h', hh', hb, hb', he⟩
      · exact mem_three.2 ⟨p, Or.inl (Finset.mem_coe.2 (hOF hp)), x,
          Or.inl (Finset.mem_coe.2 (hOF (hCO hx))), f, Or.inl (Finset.mem_coe.2 hf), by omega⟩
      · have hsum : h + h' ≡ b + c [MOD q] := by
          have e1 : (h + h') + (g - p) ≡ n [MOD q] := by
            rw [show (h + h') + (g - p) = n by omega]
          have e2 : (h + h') + 2 * c ≡ b + 3 * c [MOD q] :=
            ((Nat.ModEq.refl _).add hs0.symm).trans (e1.trans hncl)
          have e3 : (h + h') + 2 * c ≡ (b + c) + 2 * c [MOD q] := by
            refine e2.trans ?_
            rw [show b + 3 * c = (b + c) + 2 * c by ring]
          exact Nat.ModEq.add_right_cancel' _ e3
        have hgeq : p + n - h - h' = g := by omega
        rcases hook p hp h hh h' hh' hb hb' (by omega) hsum with h1 | ⟨p', hp', hp'p, hp'g, hLc, hall⟩
        · rw [hgeq] at h1; exact hmono h1
        · rw [hgeq] at hp'g hLc hall
          have e1 : g - p' + p' = g := by omega
          have e2 : g - p + p = g := by omega
          have h3 : (g - p) + p ≡ (g - p) + p' [MOD q] := Nat.ModEq.add_left _ hp'p.symm
          have h4 : g - p' + p' ≡ g - p + p' [MOD q] := by rw [e1]; rw [e2] at h3; exact h3
          have hcl' : g - p' ≡ 2 * c [MOD q] :=
            (Nat.ModEq.add_right_cancel' p' h4).trans hs0
          by_cases hZ1 : g - p' ∈ finalZs F C b n
          · rcases hZcases _ hZ1 hLc with ⟨x, hx, f, hf, he1⟩ | ⟨k, hk, k', hk', hkb, hkb', he1⟩
            · exact mem_three.2 ⟨p', Or.inl (Finset.mem_coe.2 hp'), x,
                Or.inl (Finset.mem_coe.2 (hOF (hCO hx))), f, Or.inl (Finset.mem_coe.2 hf),
                by omega⟩
            · exact hmono (hall k hk k' hk' hkb hkb' he1)
          · exact hviaPair p' hp' hp'g hLc hcl' hZ1
    · exact hviaPair p (hOF hp) hpg (by omega) hs0 hZ0

end GrekosTypicalOrder
