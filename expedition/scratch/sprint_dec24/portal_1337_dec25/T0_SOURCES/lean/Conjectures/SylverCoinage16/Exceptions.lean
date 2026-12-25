import Conjectures.SylverCoinage16.Basic

/-!
# The two affirmative positions `⟨4, 6⟩` and `⟨8, 12⟩`

One fixed pairing answers every safe move, so these are P-positions with a fixed reply
function for any number of rounds. The pairing at `⟨8, 12⟩` is due to Thomas Blok.
-/

namespace SylverCoinage16

/-- The pairing `(2,3)`, `(4,6)`, `(4j+1, 4j+3)`, `(8j+2, 8j+6)`. -/
def blok (x : ℕ) : ℕ :=
  if x = 2 then 3 else if x = 3 then 2 else if x % 4 = 1 then x + 2
  else if x % 4 = 3 then x - 2 else if x = 4 then 6 else if x = 6 then 4
  else if x % 8 = 2 then x + 4 else x - 4

/-- The integers which are members of a pair. -/
def PairElt (x : ℕ) : Prop := 2 ≤ x ∧ (x % 4 = 0 → x = 4)

theorem blok_cases {x : ℕ} (h : PairElt x) :
    (x = 2 ∧ blok x = 3) ∨ (x = 3 ∧ blok x = 2) ∨ (x % 4 = 1 ∧ 5 ≤ x ∧ blok x = x + 2) ∨
    (x % 4 = 3 ∧ 7 ≤ x ∧ blok x + 2 = x) ∨ (x = 4 ∧ blok x = 6) ∨ (x = 6 ∧ blok x = 4) ∨
    (x % 8 = 2 ∧ 10 ≤ x ∧ blok x = x + 4) ∨ (x % 8 = 6 ∧ 14 ≤ x ∧ blok x + 4 = x) := by
  obtain ⟨h2, h4⟩ := h
  by_cases e2 : x = 2
  · exact Or.inl ⟨e2, by simp [blok, e2]⟩
  refine Or.inr ?_
  by_cases e3 : x = 3
  · exact Or.inl ⟨e3, by simp [blok, e3]⟩
  refine Or.inr ?_
  by_cases c1 : x % 4 = 1
  · exact Or.inl ⟨c1, by omega, by unfold blok; rw [ite_eq_right e2, ite_eq_right e3, ite_eq_left c1]⟩
  refine Or.inr ?_
  by_cases c3 : x % 4 = 3
  · refine Or.inl ⟨c3, by omega, ?_⟩
    unfold blok; rw [ite_eq_right e2, ite_eq_right e3, ite_eq_right c1, ite_eq_left c3]; omega
  refine Or.inr ?_
  by_cases e4 : x = 4
  · exact Or.inl ⟨e4, by simp [blok, e4]⟩
  refine Or.inr ?_
  by_cases e6 : x = 6
  · exact Or.inl ⟨e6, by simp [blok, e6]⟩
  refine Or.inr ?_
  by_cases c8 : x % 8 = 2
  · refine Or.inl ⟨c8, by omega, ?_⟩
    unfold blok; rw [ite_eq_right e2, ite_eq_right e3, ite_eq_right c1, ite_eq_right c3, ite_eq_right e4, ite_eq_right e6, ite_eq_left c8]
  · have h6 : x % 8 = 6 := by omega
    refine Or.inr ⟨h6, by omega, ?_⟩
    unfold blok; rw [ite_eq_right e2, ite_eq_right e3, ite_eq_right c1, ite_eq_right c3, ite_eq_right e4, ite_eq_right e6, ite_eq_right c8]
    omega

theorem blok_eight_two {x : ℕ} (h : x % 8 = 2) (h2 : x ≠ 2) : blok x = x + 4 := by
  unfold blok; split_ifs <;> omega

theorem blok_eight_six {x : ℕ} (h : x % 8 = 6) (h6 : x ≠ 6) : blok x + 4 = x := by
  unfold blok; split_ifs <;> omega

theorem pairElt_blok {x : ℕ} (h : PairElt x) : PairElt (blok x) := by
  have := blok_cases h
  unfold PairElt at *
  omega

theorem blok_blok {x : ℕ} (h : PairElt x) : blok (blok x) = x := by
  have h1 := blok_cases h
  have h2 := blok_cases (pairElt_blok h)
  omega

/-- The base monoids. -/
def Base (B : AddSubmonoid ℕ) : Prop :=
  B = AddSubmonoid.closure {4, 6} ∨ B = AddSubmonoid.closure {8, 12}

/-- Positions obtained from the base by completing whole pairs. -/
def Completed (B M : AddSubmonoid ℕ) : Prop :=
  ∃ C : Set ℕ, (∀ c ∈ C, PairElt c ∧ blok c ∈ C) ∧ M = B ⊔ AddSubmonoid.closure C

theorem base_mem {B : AddSubmonoid ℕ} (hB : Base B) :
    8 ∈ B ∧ 12 ∈ B ∧ ∀ n ∈ B, n % 2 = 0 ∧ n ≠ 2 := by
  rcases hB with rfl | rfl
  · refine ⟨mem_pair.2 ⟨2, 0, by norm_num⟩, mem_pair.2 ⟨0, 2, by norm_num⟩, fun n hn => ?_⟩
    obtain ⟨p, q, rfl⟩ := mem_pair.1 hn
    omega
  · refine ⟨mem_pair.2 ⟨1, 0, by norm_num⟩, mem_pair.2 ⟨0, 1, by norm_num⟩, fun n hn => ?_⟩
    obtain ⟨p, q, rfl⟩ := mem_pair.1 hn
    omega

theorem four_mul_mem {M : AddSubmonoid ℕ} (h8 : 8 ∈ M) (h12 : 12 ∈ M) {n : ℕ} (hn : n % 4 = 0)
    (hn8 : n ≠ 4) : n ∈ M := by
  have key : n = 0 ∨ ∃ p q : ℕ, n = p * 8 + q * 12 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl h
    · right
      rcases Nat.even_or_odd (n / 4) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, 0, by omega⟩
      · exact ⟨k - 1, 1, by omega⟩
  rcases key with h | ⟨p, q, h⟩
  · rw [h]; exact M.zero_mem
  · rw [h]
    exact M.add_mem (by simpa using M.nsmul_mem h8 p) (by simpa using M.nsmul_mem h12 q)

/-- Elements of a completed position are sums of base elements and members of `C`. -/
theorem completed_induction {B : AddSubmonoid ℕ} {C : Set ℕ} {P : ℕ → Prop}
    (hbase : ∀ b ∈ B, P b) (hC : ∀ c ∈ C, P c) (hadd : ∀ a b, P a → P b → P (a + b))
    {n : ℕ} (hn : n ∈ B ⊔ AddSubmonoid.closure C) : P n := by
  obtain ⟨b, hb, c, hc, rfl⟩ := AddSubmonoid.mem_sup.1 hn
  refine hadd _ _ (hbase b hb) ?_
  exact AddSubmonoid.closure_induction (fun x hx => hC x hx) (hbase 0 B.zero_mem)
    (fun x y _ _ hx hy => hadd _ _ hx hy) hc

/-- Completed positions are closed under the pairing. -/
theorem blok_mem {B M : AddSubmonoid ℕ} (hB : Base B) (hM : Completed B M) {x : ℕ}
    (hx : PairElt x) (hxM : x ∈ M) : blok x ∈ M := by
  obtain ⟨C, hC, rfl⟩ := hM
  set M := B ⊔ AddSubmonoid.closure C with hMdef
  have hBM : B ≤ M := le_sup_left
  have hCM : ∀ c ∈ C, c ∈ M := fun c hc =>
    (le_sup_right : AddSubmonoid.closure C ≤ M) (AddSubmonoid.subset_closure hc)
  obtain ⟨h8, h12, hBev⟩ := base_mem hB
  have hb8 : 8 ∈ M := hBM h8
  have hb12 : 12 ∈ M := hBM h12
  have hbx := pairElt_blok hx
  have hcases := blok_cases hx
  by_cases h2 : 2 ∈ C
  · have h3 : 3 ∈ C := by simpa [blok] using (hC 2 h2).2
    have hall : ∀ n, 2 ≤ n → n ∈ M := by
      intro n hn
      have : n = (n % 2) * 3 + (n / 2 - n % 2) * 2 := by omega
      rw [this]
      exact M.add_mem (by simpa using M.nsmul_mem (hCM 3 h3) (n % 2))
        (by simpa using M.nsmul_mem (hCM 2 h2) (n / 2 - n % 2))
    exact hall _ hbx.1
  have h3 : 3 ∉ C := fun c => h2 (by simpa [blok] using (hC 3 c).2)
  have hC5 : ∀ c ∈ C, c % 2 = 1 → 5 ≤ c := by
    intro c hc hodd
    have h1 := (hC c hc).1.1
    have : c ≠ 3 := fun e => h3 (e ▸ hc)
    omega
  have hC4 : ∀ c ∈ C, 4 ≤ c := by
    intro c hc
    have h1 := (hC c hc).1.1
    have : c ≠ 2 := fun e => h2 (e ▸ hc)
    have : c ≠ 3 := fun e => h3 (e ▸ hc)
    omega
  -- odd elements contain exactly one odd generator, up to an even element
  have hodd : ∀ n ∈ M, n % 2 = 1 → ∃ c ∈ C, c % 2 = 1 ∧ ∃ e ∈ M, e % 2 = 0 ∧ n = c + e := by
    intro n hn
    have : n ∈ M ∧ (n % 2 = 1 → ∃ c ∈ C, c % 2 = 1 ∧ ∃ e ∈ M, e % 2 = 0 ∧ n = c + e) := by
      refine completed_induction
        (P := fun n => n ∈ M ∧ (n % 2 = 1 → ∃ c ∈ C, c % 2 = 1 ∧ ∃ e ∈ M, e % 2 = 0 ∧ n = c + e))
        ?_ ?_ ?_ hn
      · intro b hb
        refine ⟨hBM hb, fun h => ?_⟩
        have := (hBev b hb).1
        omega
      · intro c hc
        exact ⟨hCM c hc, fun h => ⟨c, hc, h, 0, M.zero_mem, rfl, by simp⟩⟩
      · rintro a b ⟨ha, iha⟩ ⟨hb, ihb⟩
        refine ⟨M.add_mem ha hb, fun h => ?_⟩
        rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
        · obtain ⟨c, hc, hco, e, he, hee, rfl⟩ := ihb (by omega)
          exact ⟨c, hc, hco, a + e, M.add_mem ha he, by omega, by omega⟩
        · obtain ⟨c, hc, hco, e, he, hee, rfl⟩ := iha h1
          exact ⟨c, hc, hco, e + b, M.add_mem he hb, by omega, by omega⟩
    exact this.2
  have h2M : 2 ∉ M := by
    intro h
    have : ∀ n ∈ M, n = 0 ∨ 4 ≤ n := by
      intro n hn
      refine completed_induction (P := fun n => n = 0 ∨ 4 ≤ n) ?_ ?_ ?_ hn
      · intro b hb
        have := hBev b hb
        omega
      · intro c hc; exact Or.inr (hC4 c hc)
      · intro a b ha hb; omega
    have := this 2 h
    omega
  have h3M : 3 ∉ M := by
    intro h
    obtain ⟨c, hc, hco, e, _, _, h'⟩ := hodd 3 h rfl
    have := hC5 c hc hco
    omega
  -- `x` is odd
  have oddcase : x % 2 = 1 → (∀ e ∈ M, e % 4 = 2 → e - 2 ∈ M ∧ e + 2 ∈ M) → blok x ∈ M := by
    intro hxo hE
    obtain ⟨c, hc, hco, e, he, hee, hxe⟩ := hodd x hxM hxo
    have hc5 := hC5 c hc hco
    have hcc := blok_cases (hC c hc).1
    have hbc := hCM _ (hC c hc).2
    have hx3 : x ≠ 3 := fun e' => h3M (e' ▸ hxM)
    have hx5 : 5 ≤ x := by omega
    have h4 : e % 4 = 0 ∨ e % 4 = 2 := by omega
    rcases h4 with h4 | h4
    · have : blok x = blok c + e := by omega
      rw [this]; exact M.add_mem hbc he
    · obtain ⟨hm, hp⟩ := hE e he h4
      rcases (show c % 4 = 1 ∨ c % 4 = 3 by omega) with hc1 | hc1
      · have : blok x = c + (e - 2) := by omega
        rw [this]; exact M.add_mem (hCM c hc) hm
      · have : blok x = c + (e + 2) := by omega
        rw [this]; exact M.add_mem (hCM c hc) hp
  by_cases h4 : 4 ∈ M
  · have h6 : 6 ∈ M := by
      rcases hB with rfl | rfl
      · exact hBM (mem_pair.2 ⟨0, 1, by norm_num⟩)
      · have : ∀ n ∈ M, n = 4 → 4 ∈ C := by
          intro n hn
          have : n % 2 = 0 → True := fun _ => trivial
          have key : n ∈ M ∧ (n = 0 ∨ 4 ≤ n) ∧ (n = 4 → 4 ∈ C) := by
            refine completed_induction
              (P := fun n => n ∈ M ∧ (n = 0 ∨ 4 ≤ n) ∧ (n = 4 → 4 ∈ C)) ?_ ?_ ?_ hn
            · intro b hb
              obtain ⟨p, q, rfl⟩ := mem_pair.1 hb
              exact ⟨hBM hb, by omega, by omega⟩
            · intro c hc
              exact ⟨hCM c hc, Or.inr (hC4 c hc), fun e => e ▸ hc⟩
            · rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
              refine ⟨M.add_mem ha hb, by omega, fun e => ?_⟩
              rcases ha1 with ha1 | ha1
              · exact hb2 (by omega)
              · exact ha2 (by omega)
          exact key.2.2
        have h4C := this 4 h4 rfl
        exact hCM 6 (by simpa [blok] using (hC 4 h4C).2)
    have hev : ∀ n, n % 2 = 0 → n ≠ 2 → n ∈ M := by
      intro n hn hn2
      have : n = 0 ∨ n = (n / 2 % 2) * 6 + (n / 4 - n / 2 % 2) * 4 := by omega
      rcases this with h | h
      · rw [h]; exact M.zero_mem
      · rw [h]
        exact M.add_mem (by simpa using M.nsmul_mem h6 _) (by simpa using M.nsmul_mem h4 _)
    rcases Nat.mod_two_eq_zero_or_one x with hxe | hxo
    · have hx2 : x ≠ 2 := fun e => h2M (e ▸ hxM)
      exact hev _ (by omega) (by omega)
    · refine oddcase hxo fun e he he4 => ?_
      have : e ≠ 2 := fun c => h2M (c ▸ he)
      exact ⟨hev _ (by omega) (by omega), hev _ (by omega) (by omega)⟩
  · have hB8 : B = AddSubmonoid.closure {8, 12} := by
      rcases hB with rfl | rfl
      · exact absurd (hBM (mem_pair.2 ⟨1, 0, by norm_num⟩)) h4
      · rfl
    have h4C : 4 ∉ C := fun c => h4 (hCM 4 c)
    have h6C : 6 ∉ C := fun c => h4C (by simpa [blok] using (hC 6 c).2)
    -- every even element which is `2 mod 4` lies above a completed pair `(s, s+4)`
    have hstart : ∀ n ∈ M, n % 4 = 2 → ∃ s ∈ M, s % 8 = 2 ∧ s + 4 ∈ M ∧ s ≤ n := by
      intro n hn
      have key : n ∈ M ∧ (n % 4 = 2 → ∃ s ∈ M, s % 8 = 2 ∧ s + 4 ∈ M ∧ s ≤ n) ∧
          (n % 2 = 1 → ∃ s ∈ M, s % 8 = 2 ∧ s + 4 ∈ M ∧ s ≤ 2 * n) ∧
          (n % 2 = 1 → ∃ c ∈ C, c % 2 = 1 ∧ c ≤ n) := by
        refine completed_induction (P := fun n => n ∈ M ∧
          (n % 4 = 2 → ∃ s ∈ M, s % 8 = 2 ∧ s + 4 ∈ M ∧ s ≤ n) ∧
          (n % 2 = 1 → ∃ s ∈ M, s % 8 = 2 ∧ s + 4 ∈ M ∧ s ≤ 2 * n) ∧
          (n % 2 = 1 → ∃ c ∈ C, c % 2 = 1 ∧ c ≤ n)) ?_ ?_ ?_ hn
        · intro b hb
          have hb' : b % 4 = 0 := by
            rw [hB8] at hb
            obtain ⟨p, q, rfl⟩ := mem_pair.1 hb
            omega
          exact ⟨hBM hb, by omega, by omega, by omega⟩
        · intro c hc
          have hcc := blok_cases (hC c hc).1
          have hbc := hCM _ (hC c hc).2
          have hcM := hCM c hc
          have pairstart : c % 2 = 1 → ∃ s ∈ M, s % 8 = 2 ∧ s + 4 ∈ M ∧ s ≤ 2 * c := by
            intro hco
            have hc5 := hC5 c hc hco
            rcases (show c % 4 = 1 ∨ c % 4 = 3 by omega) with h1 | h1
            · have hb : blok c = c + 2 := by omega
              rw [hb] at hbc
              refine ⟨c + c, M.add_mem hcM hcM, by omega, ?_, by omega⟩
              have : c + c + 4 = (c + 2) + (c + 2) := by omega
              rw [this]; exact M.add_mem hbc hbc
            · have hb : blok c + 2 = c := by omega
              refine ⟨blok c + blok c, M.add_mem hbc hbc, by omega, ?_, by omega⟩
              have : blok c + blok c + 4 = c + c := by omega
              rw [this]; exact M.add_mem hcM hcM
          refine ⟨hcM, fun h => ?_, pairstart, fun h => ⟨c, hc, h, le_rfl⟩⟩
          have : c ≠ 2 := fun e => h2 (e ▸ hc)
          have : c ≠ 6 := fun e => h6C (e ▸ hc)
          rcases (show c % 8 = 2 ∨ c % 8 = 6 by omega) with h1 | h1
          · have hb : blok c = c + 4 := blok_eight_two h1 (by assumption)
            rw [hb] at hbc
            exact ⟨c, hcM, h1, hbc, le_rfl⟩
          · have hb : blok c + 4 = c := blok_eight_six h1 (by assumption)
            have hcM' : blok c + 4 ∈ M := by rw [hb]; exact hcM
            exact ⟨blok c, hbc, by clear hcc; omega, hcM', by clear hcc; omega⟩
        · rintro a b ⟨ha, iha, iha', iha''⟩ ⟨hb, ihb, ihb', ihb''⟩
          refine ⟨M.add_mem ha hb, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · rcases (show a % 4 = 2 ∨ b % 4 = 2 ∨ (a % 2 = 1 ∧ b % 2 = 1) by omega) with
              h' | h' | ⟨h1, h2'⟩
            · obtain ⟨s, hs, h3, h4', h5⟩ := iha h'
              exact ⟨s, hs, h3, h4', by omega⟩
            · obtain ⟨s, hs, h3, h4', h5⟩ := ihb h'
              exact ⟨s, hs, h3, h4', by omega⟩
            · rcases le_total a b with hab | hab
              · obtain ⟨s, hs, h3, h4', h5⟩ := iha' h1
                exact ⟨s, hs, h3, h4', by omega⟩
              · obtain ⟨s, hs, h3, h4', h5⟩ := ihb' h2'
                exact ⟨s, hs, h3, h4', by omega⟩
          · rcases (show a % 2 = 1 ∨ b % 2 = 1 by omega) with h' | h'
            · obtain ⟨s, hs, h3, h4', h5⟩ := iha' h'
              exact ⟨s, hs, h3, h4', by omega⟩
            · obtain ⟨s, hs, h3, h4', h5⟩ := ihb' h'
              exact ⟨s, hs, h3, h4', by omega⟩
          · rcases (show a % 2 = 1 ∨ b % 2 = 1 by omega) with h' | h'
            · obtain ⟨c, hc, h3, h4'⟩ := iha'' h'
              exact ⟨c, hc, h3, by omega⟩
            · obtain ⟨c, hc, h3, h4'⟩ := ihb'' h'
              exact ⟨c, hc, h3, by omega⟩
      exact key.2.1
    have hray : ∀ s ∈ M, s + 4 ∈ M → ∀ n, n % 4 = 2 → s % 8 = 2 → s ≤ n → n ∈ M := by
      intro s hs hs4 n hn hs8 hsn
      rcases (show (n - s) % 8 = 0 ∨ (n - s) % 8 = 4 by omega) with h | h
      · have : n = s + ((n - s) / 8) * 8 := by omega
        rw [this]; exact M.add_mem hs (by simpa using M.nsmul_mem hb8 _)
      · have : n = (s + 4) + ((n - s) / 8) * 8 := by omega
        rw [this]; exact M.add_mem hs4 (by simpa using M.nsmul_mem hb8 _)
    have h6M : 6 ∉ M := by
      intro h
      obtain ⟨s, hs, h3, _, h5⟩ := hstart 6 h rfl
      have : s = 2 := by omega
      exact h2M (this ▸ hs)
    rcases Nat.mod_two_eq_zero_or_one x with hxe | hxo
    · have hx2 : x ≠ 2 := fun e => h2M (e ▸ hxM)
      have hx4 : x ≠ 4 := fun e => h4 (e ▸ hxM)
      have hx6 : x ≠ 6 := fun e => h6M (e ▸ hxM)
      have hx04 : x % 4 = 2 := by have := hx.2; omega
      obtain ⟨s, hs, h3, h4', h5⟩ := hstart x hxM hx04
      exact hray s hs h4' _ (by omega) h3 (by omega)
    · refine oddcase hxo fun e he he4 => ?_
      have : e ≠ 2 := fun c => h2M (c ▸ he)
      have : e ≠ 6 := fun c => h6M (c ▸ he)
      exact ⟨four_mul_mem hb8 hb12 (by omega) (by omega),
        four_mul_mem hb8 hb12 (by omega) (by omega)⟩

theorem pairElt_of_safe {B M : AddSubmonoid ℕ} (hB : Base B) (hM : Completed B M) {x : ℕ}
    (hx : Safe M x) : PairElt x := by
  obtain ⟨C, hC, rfl⟩ := hM
  obtain ⟨h8, h12, _⟩ := base_mem hB
  refine ⟨hx.1, fun h => ?_⟩
  by_contra h4
  exact hx.2 (four_mul_mem (le_sup_left (α := AddSubmonoid ℕ) h8) (le_sup_left (α := AddSubmonoid ℕ) h12)
    h h4)

/-- The paired reply is legal and completes a pair. -/
theorem blok_reply {B M : AddSubmonoid ℕ} (hB : Base B) (hM : Completed B M) {x : ℕ}
    (hx : Safe M x) :
    Safe (adj M x) (blok x) ∧ Completed B (adj (adj M x) (blok x)) := by
  have hp := pairElt_of_safe hB hM hx
  have hbp := pairElt_blok hp
  have hbb := blok_blok hp
  have hyM : blok x ∉ M := fun h => hx.2 (hbb ▸ blok_mem hB hM hbp h)
  refine ⟨⟨hbp.1, fun h => ?_⟩, ?_⟩
  · obtain ⟨s, hs, k, hk⟩ := mem_adj.1 h
    have hc := blok_cases hp
    have h2x : blok x < 2 * x := by omega
    have hk2 : k < 2 := by
      by_contra hc2
      have : 2 * x ≤ k * x := Nat.mul_le_mul_right x (by omega)
      omega
    obtain ⟨C, hC, hMeq⟩ := hM
    obtain ⟨h8, h12, _⟩ := base_mem hB
    have hBM : B ≤ M := hMeq ▸ le_sup_left
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact hyM (by rw [hk]; simpa using hs)
    have hsv : blok x = s + x := by omega
    have h1M : 1 ∉ M := fun h1 => hx.2 (by simpa using M.nsmul_mem h1 x)
    have h2M : 2 ∉ M := by
      intro h2
      have hM' : Completed B M := ⟨C, hC, hMeq⟩
      have h3 : 3 ∈ M := by
        have := blok_mem hB hM' (x := 2) ⟨le_rfl, by omega⟩ h2
        simpa [blok] using this
      refine hx.2 ?_
      have h2x := hp.1
      have : x = (x % 2) * 3 + (x / 2 - x % 2) * 2 := by omega
      rw [this]
      exact M.add_mem (by simpa using M.nsmul_mem h3 _) (by simpa using M.nsmul_mem h2 _)
    have hs4 : s = 4 := by
      have : s ≠ 1 := fun e => h1M (e ▸ hs)
      have : s ≠ 2 := fun e => h2M (e ▸ hs)
      omega
    subst hs4
    have h6 : 6 ∈ M := by
      have := blok_mem hB ⟨C, hC, hMeq⟩ (x := 4) ⟨by omega, fun _ => rfl⟩ hs
      simpa [blok] using this
    refine hx.2 ?_
    have h10 : 10 ≤ x := by omega
    have : x = (x / 2 % 2) * 6 + (x / 4 - x / 2 % 2) * 4 := by omega
    rw [this]
    exact M.add_mem (by simpa using M.nsmul_mem h6 _) (by simpa using M.nsmul_mem hs _)
  · obtain ⟨C, hC, rfl⟩ := hM
    refine ⟨insert x (insert (blok x) C), ?_, ?_⟩
    · rintro c (rfl | rfl | hc)
      · exact ⟨hp, Or.inr (Or.inl rfl)⟩
      · exact ⟨hbp, Or.inl hbb⟩
      · exact ⟨(hC c hc).1, Or.inr (Or.inr (hC c hc).2)⟩
    · unfold adj
      rw [Set.insert_eq, Set.insert_eq, AddSubmonoid.closure_union, AddSubmonoid.closure_union]
      simp only [sup_assoc]
      congr 1
      rw [sup_comm (AddSubmonoid.closure C), sup_assoc]

theorem completed_isP {B : AddSubmonoid ℕ} (hB : Base B) :
    ∀ M, Completed B M → IsP M := by
  intro M
  induction M using wf_gt.induction with
  | _ M ih =>
    intro hM
    rw [isP_iff]
    intro x hx hP
    obtain ⟨hsafe, hcomp⟩ := blok_reply hB hM hx
    have hlt : M < adj (adj M x) (blok x) := lt_trans (lt_adj hx) (lt_adj hsafe)
    exact not_isP_adj hP hsafe (ih _ hlt hcomp)

theorem completed_fixedReply {B : AddSubmonoid ℕ} (hB : Base B) :
    ∀ k M, Completed B M → FixedReply blok 0 k M
  | 0, M, hM => completed_isP hB M hM
  | k + 1, M, hM => ⟨completed_isP hB M hM, fun _ _ hx =>
      ⟨(blok_reply hB hM hx).1, completed_fixedReply hB k _ (blok_reply hB hM hx).2⟩⟩

theorem completed_self (B : AddSubmonoid ℕ) : Completed B B :=
  ⟨∅, by simp, by simp⟩

/-- At `⟨4, 6⟩` the responder can use one fixed reply function in every round. -/
theorem fixedReply_four_six (k : ℕ) :
    FixedReply blok 0 k (AddSubmonoid.closure {4, 6}) :=
  completed_fixedReply (Or.inl rfl) k _ (completed_self _)

/-- At `⟨8, 12⟩` the responder can use one fixed reply function in every round. -/
theorem fixedReply_eight_twelve (k : ℕ) :
    FixedReply blok 0 k (AddSubmonoid.closure {8, 12}) :=
  completed_fixedReply (Or.inr rfl) k _ (completed_self _)

end SylverCoinage16
