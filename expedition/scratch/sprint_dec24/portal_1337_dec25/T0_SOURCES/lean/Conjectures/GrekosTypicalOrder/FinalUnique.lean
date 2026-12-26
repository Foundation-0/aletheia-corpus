import Conjectures.GrekosTypicalOrder.UniqueThin
import Conjectures.GrekosTypicalOrder.Architecture

/-!
# Uniqueness and four-term omission after the final thinning (abstract form)

`T2 = (T ∩ [0, L]) ∪ I`, where `I ⊆ T` avoids the finite lists `Zs`, `Ds`, `Del`.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset

/-- Hypotheses on the finite part `F` and the lists `Zs, Ds, Del`. -/
structure FinalData (T : Set ℕ) (F C Zs Ds Del : Finset ℕ) (q c b n L J : ℕ) : Prop where
  hTc : ∀ t ∈ T, t ≡ c [MOD q]
  hCF : C ⊆ F
  hCc : ∀ x ∈ C, ¬ x ≡ c [MOD q]
  hbc : ¬ b ≡ c [MOD q]
  hbalone : ∀ f ∈ F, f ≡ b [MOD q] → f = b
  hncl : n ≡ b + 3 * c [MOD q]
  hFT : ∀ f ∈ F, f ∈ T → J < f
  hZ1 : ∀ x ∈ C, ∀ f ∈ F, x + f ∈ Zs
  hZ2 : ∀ f ∈ F, ∀ f' ∈ F, f ≠ b → f' ≠ b → ∀ s, s + f + f' = n → s ∈ Zs
  hD1 : ∀ x ∈ C, ∀ f ∈ F, ∀ d, 0 < d → (d + x = f ∨ d + f = x) → d ∈ Ds
  hDel1 : ∀ x ∈ C, ∀ f ∈ F, ∀ g ∈ F, ∀ w ∈ T, w + g = x + f → w ∈ Del
  hDel2 : ∀ x ∈ C, ∀ f ∈ F, ∀ g ∈ F, ∀ w ∈ T, w + x = f + g → w ∈ Del
  hDel3 : ∀ t ∈ T, t ≤ L → ∀ x ∈ C, ∀ f ∈ F, f ≠ x → ∀ w ∈ T,
    (w + x = t + f ∨ t + x = w + f) → w ∈ Del
  hDel4 : ∀ t ∈ T, t ≤ L → ∀ x ∈ C, ∀ f ∈ F, ∀ w ∈ T, x + f = t + w → w ∈ Del
  hDel5 : ∀ f ∈ F, ∀ f' ∈ F, ∀ f'' ∈ F, f ≠ b → f' ≠ b → f'' ≠ b → ∀ w ∈ T,
    w + f + f' + f'' = n → w ∈ Del
  hDel6 : ∀ t ∈ T, t ≤ L → ∀ f ∈ F, ∀ f' ∈ F, f ≠ b → f' ≠ b → ∀ w ∈ T,
    w + t + f + f' = n → w ∈ Del

theorem final_unique {T I : Set ℕ} {F C Zs Ds Del : Finset ℕ} {q c b n L J : ℕ}
    (hd : FinalData T F C Zs Ds Del q c b n L J) (hLJ : L ≤ J)
    (hUn : ∀ x ∈ C, UniqueAt ((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) x)
    (hIT : I ⊆ T) (hind : ∀ u ∈ I, ∀ v ∈ I, u + v ∉ Zs ∧ v - u ∉ Ds)
    (hID : ∀ w ∈ I, w ∉ Del) :
    ∀ x ∈ C, UniqueAt ((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) x := by
  intro x hx
  have hFU : UniqueAt (F : Set ℕ) x :=
    (hUn x hx).mono Set.subset_union_left
  have hWc : ∀ w ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ), w ≡ c [MOD q] := by
    intro w hw
    rcases hw with hw | hw
    · exact hd.hTc w hw.1
    · exact hd.hTc w (hIT hw)
  have hJ : ∀ w, w ∈ T → w ≤ L → w ∈ ({t | t ∈ T ∧ t ≤ J} : Set ℕ) :=
    fun w h1 h2 => ⟨h1, h2.trans hLJ⟩
  have hxT : x ∉ T := fun h => hd.hCc x hx (hd.hTc x h)
  have hxF : x ∈ F := hd.hCF hx
  have hxw : ∀ w, w ∈ T → x ≠ w := fun w hw h => hxT (by rw [h]; exact hw)
  refine uniqueAt_thin hFU (hd.hCc x hx) hWc ?_ ?_ ?_ ?_
  · intro w hw f hf g hg h
    rcases hw with hw | hw
    · have := hUn x hx f (Or.inl hf) w (Or.inr (hJ w hw.1 hw.2)) g (Or.inl hg) (by omega)
      rcases this with h1 | h1
      · exact hxw w hw.1 h1
      · have : f = w := by omega
        exact absurd (hd.hFT f hf (by rw [this]; exact hw.1)) (by have := hw.2; omega)
    · exact hID w hw (hd.hDel1 x hx f hf g hg w (hIT hw) (by omega))
  · intro w hw f hf g hg h
    rcases hw with hw | hw
    · have := hUn x hx w (Or.inr (hJ w hw.1 hw.2)) f (Or.inl hf) g (Or.inl hg) (by omega)
      rcases this with h1 | h1
      · have : w = g := by omega
        exact absurd (hd.hFT g hg (by rw [← this]; exact hw.1)) (by have := hw.2; omega)
      · have : w = f := by omega
        exact absurd (hd.hFT f hf (by rw [← this]; exact hw.1)) (by have := hw.2; omega)
    · exact hID w hw (hd.hDel2 x hx f hf g hg w (hIT hw) h)
  · intro w hw w' hw' f hf hfx h
    rcases hw with hw | hw <;> rcases hw' with hw' | hw'
    · have := hUn x hx w (Or.inr (hJ w hw.1 hw.2)) w' (Or.inr (hJ w' hw'.1 hw'.2)) f (Or.inl hf)
        (by omega)
      rcases this with h1 | h1
      · exact hxw w' hw'.1 h1
      · exact hfx h1.symm
    · exact hID w' hw' (hd.hDel3 w hw.1 hw.2 x hx f hf hfx w' (hIT hw') (Or.inr (by omega)))
    · exact hID w hw (hd.hDel3 w' hw'.1 hw'.2 x hx f hf hfx w (hIT hw) (Or.inl (by omega)))
    · rcases lt_trichotomy f x with hlt | heq | hgt
      · have hdm : (x - f) ∈ Ds := hd.hD1 x hx f hf (x - f) (by omega) (Or.inr (by omega))
        exact (hind w hw w' hw').2 (by
          have : w' - w = x - f := by omega
          rw [this]; exact hdm)
      · exact hfx heq
      · have hdm : (f - x) ∈ Ds := hd.hD1 x hx f hf (f - x) (by omega) (Or.inl (by omega))
        exact (hind w' hw' w hw).2 (by
          have : w - w' = f - x := by omega
          rw [this]; exact hdm)
  · intro w hw w' hw' f hf h
    rcases hw with hw | hw <;> rcases hw' with hw' | hw'
    · have := hUn x hx f (Or.inl hf) w (Or.inr (hJ w hw.1 hw.2)) w' (Or.inr (hJ w' hw'.1 hw'.2))
        (by omega)
      rcases this with h1 | h1
      · exact hxw w hw.1 h1
      · exact hxw w' hw'.1 h1
    · exact hID w' hw' (hd.hDel4 w hw.1 hw.2 x hx f hf w' (hIT hw') (by omega))
    · exact hID w hw (hd.hDel4 w' hw'.1 hw'.2 x hx f hf w (hIT hw) (by omega))
    · exact (hind w hw w' hw').1 (by
        have : w + w' = x + f := by omega
        rw [this]; exact hd.hZ1 x hx f hf)

theorem final_omit {T I : Set ℕ} {F C Zs Ds Del : Finset ℕ} {q c b n L J : ℕ}
    (hd : FinalData T F C Zs Ds Del q c b n L J) (hLJ : L ≤ J)
    (hOm : n ∉ 4 • (((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) \ {b}))
    (hIT : I ⊆ T) (hind : ∀ u ∈ I, ∀ v ∈ I, u + v ∉ Zs ∧ v - u ∉ Ds)
    (hID : ∀ w ∈ I, w ∉ Del) :
    n ∉ 4 • (((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) \ {b}) := by
  intro hmem
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, hsum⟩ := mem_four.1 hmem
  have hJ : ∀ w, w ∈ T → w ≤ L → w ∈ ({t | t ∈ T ∧ t ≤ J} : Set ℕ) :=
    fun w h1 h2 => ⟨h1, h2.trans hLJ⟩
  have hWc : ∀ w ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ), w ≡ c [MOD q] := by
    intro w hw
    rcases hw with hw | hw
    · exact hd.hTc w hw.1
    · exact hd.hTc w (hIT hw)
  have hO0 : ∀ a, a ∈ F ∧ a ≠ b → ∀ a2, a2 ∈ F ∧ a2 ≠ b → ∀ a3, a3 ∈ F ∧ a3 ≠ b →
      ∀ a4, a4 ∈ F ∧ a4 ≠ b → a + a2 + a3 + a4 = n → False := by
    intro a ha a2 ha2 a3 ha3 a4 ha4 hs
    refine hOm (mem_four.2 ⟨a, ⟨Or.inl ha.1, ha.2⟩, a2, ⟨Or.inl ha2.1, ha2.2⟩, a3,
      ⟨Or.inl ha3.1, ha3.2⟩, a4, ⟨Or.inl ha4.1, ha4.2⟩, hs⟩)
  have hO1 : ∀ t, t ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) → ∀ a2, a2 ∈ F ∧ a2 ≠ b →
      ∀ a3, a3 ∈ F ∧ a3 ≠ b → ∀ a4, a4 ∈ F ∧ a4 ≠ b → t + a2 + a3 + a4 = n → False := by
    intro t ht a2 ha2 a3 ha3 a4 ha4 hs
    rcases ht with ht | ht
    · refine hOm (mem_four.2 ⟨t, ⟨Or.inr (hJ t ht.1 ht.2), ?_⟩, a2, ⟨Or.inl ha2.1, ha2.2⟩, a3,
        ⟨Or.inl ha3.1, ha3.2⟩, a4, ⟨Or.inl ha4.1, ha4.2⟩, hs⟩)
      intro htb
      exact hd.hbc (by rw [Set.mem_singleton_iff] at htb; rw [← htb]; exact hd.hTc t ht.1)
    · exact hID t ht (hd.hDel5 a2 ha2.1 a3 ha3.1 a4 ha4.1 ha2.2 ha3.2 ha4.2 t (hIT ht) (by omega))
  have hO2 : ∀ t, t ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) → ∀ t', t' ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) →
      ∀ a3, a3 ∈ F ∧ a3 ≠ b → ∀ a4, a4 ∈ F ∧ a4 ≠ b → t + t' + a3 + a4 = n → False := by
    intro t ht t' ht' a3 ha3 a4 ha4 hs
    have hnb : ∀ w, w ∈ T → w ≠ b := fun w hw hwb =>
      hd.hbc (by rw [← hwb]; exact hd.hTc w hw)
    rcases ht with ht | ht <;> rcases ht' with ht' | ht'
    · refine hOm (mem_four.2 ⟨t, ⟨Or.inr (hJ t ht.1 ht.2), hnb t ht.1⟩, t',
        ⟨Or.inr (hJ t' ht'.1 ht'.2), hnb t' ht'.1⟩, a3, ⟨Or.inl ha3.1, ha3.2⟩, a4,
        ⟨Or.inl ha4.1, ha4.2⟩, hs⟩)
    · exact hID t' ht' (hd.hDel6 t ht.1 ht.2 a3 ha3.1 a4 ha4.1 ha3.2 ha4.2 t' (hIT ht')
        (by omega))
    · exact hID t ht (hd.hDel6 t' ht'.1 ht'.2 a3 ha3.1 a4 ha4.1 ha3.2 ha4.2 t (hIT ht)
        (by omega))
    · exact (hind t ht t' ht').1 (hd.hZ2 a3 ha3.1 a4 ha4.1 ha3.2 ha4.2 (t + t') (by omega))
  have hO3 : ∀ t, t ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) → ∀ t', t' ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) →
      ∀ t'', t'' ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) → ∀ a4, a4 ∈ F ∧ a4 ≠ b →
      t + t' + t'' + a4 = n → False := by
    intro t ht t' ht' t'' ht'' a4 ha4 hs
    have e1 := hWc t ht
    have e2 := hWc t' ht'
    have e3 := hWc t'' ht''
    have e4 : t + t' + t'' + a4 ≡ b + 3 * c [MOD q] := by rw [hs]; exact hd.hncl
    have e5 : t + t' + t'' + a4 ≡ (c + c + c) + a4 [MOD q] := ((e1.add e2).add e3).add_right a4
    have e6 : a4 + (c + c + c) ≡ b + (c + c + c) [MOD q] := by
      have := e5.symm.trans e4
      rw [show 3 * c = c + c + c by ring] at this
      rw [add_comm a4 (c + c + c)]; exact this
    exact ha4.2 (hd.hbalone a4 ha4.1 (Nat.ModEq.add_right_cancel' _ e6))
  have hO4 : ∀ t, t ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) → ∀ t', t' ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) →
      ∀ t'', t'' ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) → ∀ t3, t3 ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) →
      t + t' + t'' + t3 = n → False := by
    intro t ht t' ht' t'' ht'' t3 ht3 hs
    have e1 := hWc t ht
    have e2 := hWc t' ht'
    have e3 := hWc t'' ht''
    have e3' := hWc t3 ht3
    have e4 : t + t' + t'' + t3 ≡ b + 3 * c [MOD q] := by rw [hs]; exact hd.hncl
    have e5 : t + t' + t'' + t3 ≡ c + c + c + c [MOD q] := (((e1.add e2).add e3).add e3')
    have e6 : c + (c + c + c) ≡ b + (c + c + c) [MOD q] := by
      have := e5.symm.trans e4
      rw [show 3 * c = c + c + c by ring] at this
      rw [show c + (c + c + c) = c + c + c + c by ring]
      exact this
    exact hd.hbc (Nat.ModEq.add_right_cancel' _ e6).symm
  have hsplit : ∀ e, e ∈ ((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) \ {b} →
      (e ∈ F ∧ e ≠ b) ∨ e ∈ ({t | t ∈ T ∧ t ≤ L} ∪ I : Set ℕ) := by
    intro e he
    rcases he.1 with h | h
    · exact Or.inl ⟨h, he.2⟩
    · exact Or.inr h
  rcases hsplit e1 h1 with a1 | a1 <;> rcases hsplit e2 h2 with a2 | a2 <;>
    rcases hsplit e3 h3 with a3 | a3 <;> rcases hsplit e4 h4 with a4 | a4
  · exact ( hO0 e1 a1 e2 a2 e3 a3 e4 a4 (by omega))
  · exact ( hO1 e4 a4 e1 a1 e2 a2 e3 a3 (by omega))
  · exact ( hO1 e3 a3 e1 a1 e2 a2 e4 a4 (by omega))
  · exact ( hO2 e3 a3 e4 a4 e1 a1 e2 a2 (by omega))
  · exact ( hO1 e2 a2 e1 a1 e3 a3 e4 a4 (by omega))
  · exact ( hO2 e2 a2 e4 a4 e1 a1 e3 a3 (by omega))
  · exact ( hO2 e2 a2 e3 a3 e1 a1 e4 a4 (by omega))
  · exact ( hO3 e2 a2 e3 a3 e4 a4 e1 a1 (by omega))
  · exact ( hO1 e1 a1 e2 a2 e3 a3 e4 a4 (by omega))
  · exact ( hO2 e1 a1 e4 a4 e2 a2 e3 a3 (by omega))
  · exact ( hO2 e1 a1 e3 a3 e2 a2 e4 a4 (by omega))
  · exact ( hO3 e1 a1 e3 a3 e4 a4 e2 a2 (by omega))
  · exact ( hO2 e1 a1 e2 a2 e3 a3 e4 a4 (by omega))
  · exact ( hO3 e1 a1 e2 a2 e4 a4 e3 a3 (by omega))
  · exact ( hO3 e1 a1 e2 a2 e3 a3 e4 a4 (by omega))
  · exact ( hO4 e1 a1 e2 a2 e3 a3 e4 a4 (by omega))

end GrekosTypicalOrder
