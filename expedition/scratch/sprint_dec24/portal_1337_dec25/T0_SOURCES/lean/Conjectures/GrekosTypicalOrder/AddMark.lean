import Conjectures.GrekosTypicalOrder.AddMarkThin
import Conjectures.GrekosTypicalOrder.Inv
import Conjectures.GrekosTypicalOrder.CMAux

/-!
# Adding a mark (`lower.md`, "Adding a mark")

`addMark N : AddMarkStatement (Inv N 2) (Inv N 1)`.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

namespace Architecture

theorem addMark (N : ℕ) : AddMarkStatement (Inv N 2) (Inv N 1) := by
  intro s hs
  obtain ⟨m, d, lo, p, f, Ex, Al, hm, hmc, hEM, hmE, hEcl, hCd, hVt, huniq, hcov, hExs, hp8, hcop,
    hRich, hSL, hAlp, hAlc, hAlt, hAlm, hZ1, hres, _⟩ := hs
  obtain ⟨r, hrAl, hrE, hrG⟩ := hres rfl
  set E := s.E with hE
  set M := s.M with hM
  set Vt := s.tail with hVtdef
  have hm2 : 2 ≤ m := by omega
  -- constants independent of the new mark
  set Δmax := (E.card + 1) + 2 * E.card with hΔmax
  obtain ⟨T0, hT0⟩ := superlog_dominates hSL 0 Δmax
  set lo' := max (max lo (p * p + 3)) T0 with hlo'
  set L := lo' + M with hL
  set Pr := tr Vt L with hPrdef
  have hPr : ∀ u ∈ Pr, u ≤ L ∧ u ∈ Vt := fun u hu => mem_tr.1 hu
  set B1 := E.card * E.card + E.card + (E.card + 1) + (E.card + 1) * (L + 1) +
    E.card * (L + 1) with hB1
  have hDelB : ∀ a, (addDel E Pr a).card ≤ B1 := by
    intro a
    refine (card_addDel E Pr a).trans ?_
    have := card_tr_le Vt L
    have h1 : (E.card + 1) * Pr.card ≤ (E.card + 1) * (L + 1) := Nat.mul_le_mul_left _ this
    have h2 : E.card * Pr.card ≤ E.card * (L + 1) := Nat.mul_le_mul_left _ this
    omega
  obtain ⟨T1, hT1⟩ := superlog_dominates hSL (2 * B1 + E.card) Δmax
  -- the new mark
  set R := 4 * T1 + 2 * L + 2 * M + 2 with hR
  have hp0 : 0 < p := by omega
  obtain ⟨a0, ha0m, ha0p⟩ := Nat.chineseRemainder hcop (d + 1) r
  set a := a0 + m * p * R with ha_def
  have haR : R ≤ a := by
    have : R ≤ m * p * R := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hp0)
    omega
  have hamod : a ≡ d + 1 [MOD m] := by
    have h1 : a ≡ a0 [MOD m] := by
      unfold Nat.ModEq
      rw [ha_def, mul_assoc, Nat.add_mul_mod_self_left]
    exact h1.trans ha0m
  have hamodp : a ≡ r [MOD p] := by
    have h1 : a ≡ a0 [MOD p] := by
      unfold Nat.ModEq
      rw [ha_def, mul_comm m p, mul_assoc, Nat.add_mul_mod_self_left]
    exact h1.trans ha0p
  have had : ¬ a ≡ d [MOD m] := by
    intro h
    have h1 : d + 1 ≡ d + 0 [MOD m] := hamod.symm.trans h
    have h2 : 1 ≡ 0 [MOD m] := Nat.ModEq.add_left_cancel' d h1
    have h3 : m ∣ 1 := (Nat.modEq_zero_iff_dvd).1 h2
    have := Nat.le_of_dvd (by omega) h3
    omega
  have ha : 2 * L + 2 * M < a := by omega
  have ha2 : 2 ≤ a := by omega
  have hone : (1 : ℕ) ≠ p := by omega
  have hlosum : (∑ k ∈ ({1, p} : Finset ℕ), k * k) + 2 ≤ lo' := by
    rw [Finset.sum_pair hone]
    have : p * p + 3 ≤ lo' := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  obtain ⟨I, D, hIR⟩ := addmark_thin (E := E) (Pr := Pr) (Ks := {1, p}) (Ex := Ex) (Vt := Vt)
    (M := M) (L := L) (a := a) (d := d) (m := m) (lo := lo')
    (ok := okR {1, p} p Al m d) (f := fun _ s => f s) hEM hVt hPr ha ha2 had
    (hRich.mono Set.Subset.rfl (fun _ _ _ _ h => h) (le_trans (le_max_left _ _) (le_max_left _ _))
      Finset.Subset.rfl (fun _ _ => le_rfl))
    (fun k i j s h => h.1.1) hlosum
  set W : Set ℕ := (Pr : Set ℕ) ∪ I with hW
  have hWV : ∀ w ∈ W, w ∈ Vt := fun w hw => D.wV hw
  set Δa := (addZs E a).card + 2 * (addDs E a).card with hΔa
  have hΔle : Δa ≤ Δmax := by
    have := card_addZs E a; have := card_addDs E a; omega
  have hDelc := hDelB a
  have hDsc := card_addDs E a
  -- positivity of the thinned richness bound
  have hfpos : ∀ s', lo' ≤ s' → 1 ≤ (f s' - 2 * ((addDel E Pr a).filter (fun w => w ≤ s')).card -
      ((addDs E a).filter (fun w => w ≤ s')).card) / Gf Δa s' := by
    intro s' hs'
    rw [Nat.le_div_iff_mul_le (Gf_pos _ _)]
    have hG := Gf_mono hΔle s'
    have hs0 : T0 ≤ s' := (le_max_right _ _).trans hs'
    by_cases hs4 : 4 * s' < a
    · have e1 : (addDel E Pr a).filter (fun w => w ≤ s') = ∅ := by
        rw [filter_eq_empty_iff]
        intro w hw hws
        have := addDel_low hEM (fun u hu => (hPr u hu).1) ha ha2 w hw
        omega
      have e2 : (addDs E a).filter (fun w => w ≤ s') = ∅ := by
        rw [filter_eq_empty_iff]
        intro w hw hws
        have := (addDs_low hEM (by omega) w hw).1
        omega
      rw [e1, e2]
      have := hT0 s' hs0
      simp only [card_empty]
      omega
    · have hs1 : T1 ≤ s' := by omega
      have := hT1 s' hs1
      have c1 := card_filter_le (addDel E Pr a) (fun w => w ≤ s')
      have c2 := card_filter_le (addDs E a) (fun w => w ≤ s')
      omega
  have hWR : RichI W (okR {1, p} p Al m d) lo' (Ex ∪ addZs E a)
      (fun _ s' => (f s' - 2 * ((addDel E Pr a).filter (fun w => w ≤ s')).card -
        ((addDs E a).filter (fun w => w ≤ s')).card) / Gf Δa s') :=
    hIR.mono Set.subset_union_right (fun _ _ _ _ h => h) le_rfl Finset.Subset.rfl
      (fun _ _ => le_rfl)
  have hset : ∀ x, x ∈ ((insert a E ∪ tr W a : Finset ℕ) : Set ℕ) ∪ {w | w ∈ W ∧ a < w} ↔
      x ∈ ((insert a E : Finset ℕ) : Set ℕ) ∪ W := by
    intro x
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union, mem_tr, Set.mem_ofPred_eq]
    constructor
    · rintro ((h | ⟨_, h⟩) | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hxa : x ≤ a
        · exact Or.inl (Or.inr ⟨hxa, h⟩)
        · exact Or.inr ⟨h, by omega⟩
  have hEE : ∀ e ∈ E, e ∈ (insert a E ∪ tr W a : Finset ℕ) := fun e he =>
    mem_union_left _ (mem_insert_of_mem he)
  have haE : a ∈ (insert a E ∪ tr W a : Finset ℕ) := mem_union_left _ (mem_insert_self _ _)
  set c0 := 2 * (addDel E Pr a).card + (addDs E a).card with hc0
  refine ⟨⟨a, insert a E ∪ tr W a, s.cnt + 1, fun k => if k < s.cnt then s.mark k else a,
    {w | w ∈ W ∧ a < w}⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨m, d, lo', p, fun s' => (f s' - c0) / Gf Δa s' - (a + 1), Ex ∪ addZs E a, Al, hm,
      by simp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp only; omega, hcop, ?_, ?_,
      hAlp, hAlc, ?_, ?_, ?_, fun h => absurd h (by norm_num), ?_⟩
    · intro e he
      simp only [Finset.mem_union, Finset.mem_insert, mem_tr] at he
      rcases he with (rfl | he) | ⟨he, _⟩
      · exact le_rfl
      · have := hEM e he; simp only; omega
      · exact he
    · intro k hk
      simp only at hk ⊢
      by_cases hkc : k < s.cnt
      · simp only [hkc, ite_true]; exact hEE _ (hmE k hkc)
      · have : k = s.cnt := by omega
        simp only [hkc, ite_false]; exact haE
    · intro r
      obtain ⟨e, he, her⟩ := hEcl r
      exact ⟨e, hEE e he, her⟩
    · intro k hk
      simp only at hk ⊢
      by_cases hkc : k < s.cnt
      · simp only [hkc, ite_true]; exact hCd k hkc
      · simp only [hkc, ite_false]; exact had
    · intro v hv
      exact ⟨hv.2, (hVt v (hWV v hv.1)).2⟩
    · intro k hk
      simp only at hk ⊢
      have hu : UniqueAt (((insert a E : Finset ℕ) : Set ℕ) ∪ W) (if k < s.cnt then s.mark k else a) := by
        by_cases hkc : k < s.cnt
        · simp only [hkc, ite_true]
          exact addmark_old D (hmE k hkc) (hCd k hkc) (huniq k hkc)
        · simp only [hkc, ite_false]
          exact addmark_new D
      intro x hx y hy z hz hxyz
      refine hu x ((hset x).1 hx) y ((hset y).1 hy) z ((hset z).1 hz) hxyz
    · intro g hg
      have hmem : g ∈ 3 • (((insert a E : Finset ℕ) : Set ℕ) ∪ W) := by
        by_cases hgL : g ≤ L
        · refine three_of_small (hcov g hg) ?_
          intro x hx hxg
          rcases hx with hx | hx
          · exact Or.inl (Finset.mem_coe.2 (mem_insert_of_mem (Finset.mem_coe.1 hx)))
          · exact Or.inr (Or.inl (Finset.mem_coe.2 (mem_tr.2 ⟨by omega, hx⟩)))
        · refine coverage_gen (F := insert a E) (E0 := E) (I := W) (m := m) (d := d) (M := M)
            (k := 1) (lo := lo') (ok := okR {1, p} p Al m d) hWR hm (by norm_num) ?_ hEM
            (fun e he => mem_insert_of_mem he) hEcl ?_ ?_ (by omega)
          · intro s' hs'
            exact ⟨0, by norm_num, 0, by norm_num, ⟨⟨by simp, hs'⟩, fun h => absurd h hone⟩, Nat.modEq_one⟩
          · intro z hz
            simp only [Finset.mem_union, addZs, mem_image] at hz
            rcases hz with hz | ⟨x, hx, rfl⟩
            · obtain ⟨x, hx, y, hy, rfl⟩ := hExs z hz
              exact ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, rfl⟩
            · exact ⟨x, hx, a, mem_insert_self _ _, rfl⟩
          · intro s' hs'
            exact hfpos s' hs'
      have hseteq : (((insert a E ∪ tr W a : Finset ℕ) : Set ℕ) ∪ {w | w ∈ W ∧ a < w}) =
          ((insert a E : Finset ℕ) : Set ℕ) ∪ W := Set.ext hset
      show g ∈ 3 • (((insert a E ∪ tr W a : Finset ℕ) : Set ℕ) ∪ {w | w ∈ W ∧ a < w})
      rw [hseteq]; exact hmem
    · intro z hz
      simp only [Finset.mem_union, addZs, mem_image] at hz
      rcases hz with hz | ⟨x, hx, rfl⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := hExs z hz
        exact ⟨x, hEE x hx, y, hEE y hy, rfl⟩
      · exact ⟨x, mem_union_left _ hx, a, haE, rfl⟩
    · refine (richI_drop_low hWR a).mono Set.Subset.rfl (fun _ _ _ _ h => h) le_rfl
        Finset.Subset.rfl ?_
      intro k s'
      refine Nat.sub_le_sub_right (Nat.div_le_div_right ?_) _
      have c1 := card_filter_le (addDel E Pr a) (fun w => w ≤ s')
      have c2 := card_filter_le (addDs E a) (fun w => w ≤ s')
      omega
    · exact superlog_thin hSL c0 (a + 1) Δa
    · intro v hv
      exact hAlt v (hWV v hv.1)
    · intro k hk
      simp only at hk ⊢
      by_cases hkc : k < s.cnt
      · simp only [hkc, ite_true]; exact hAlm k hkc
      · simp only [hkc, ite_false]
        have : a % p = r % p := hamodp
        rw [this]; exact hrAl
    · intro k hk e he hek
      simp only at hk hek ⊢
      simp only [Finset.mem_union, Finset.mem_insert, mem_tr] at he
      by_cases hkc : k < s.cnt
      · simp only [hkc, ite_true] at hek ⊢
        rcases he with (rfl | he) | ⟨_, he⟩
        · exfalso
          have h1 : a ≡ s.mark k [MOD p] := hek
          have h2 : r ≡ s.mark k [MOD p] := hamodp.symm.trans h1
          exact hrE _ (hmE k hkc) h2.symm
        · exact hZ1 k hkc e he hek
        · exfalso
          have h1 := hAlt e (hWV e he)
          have h2 : e % p = s.mark k % p := hek
          exact hAlm k hkc (h2 ▸ h1)
      · simp only [hkc, ite_false] at hek ⊢
        rcases he with (rfl | he) | ⟨_, he⟩
        · rfl
        · exfalso
          have h2 : r ≡ e [MOD p] := hamodp.symm.trans hek.symm
          exact hrE e he h2.symm
        · exfalso
          have h1 := hAlt e (hWV e he)
          have h2 : e % p = a % p := hek
          have : a % p = r % p := hamodp
          rw [this] at h2
          exact hrAl (h2 ▸ h1)
    · intro _ x hx hxA
      rcases hrG x hx hxA with h | ⟨k, hk, hkx⟩
      · refine ⟨s.cnt, by show s.cnt < s.cnt + 1; omega, ?_⟩
        have : a % p = r % p := hamodp
        show (if s.cnt < s.cnt then s.mark s.cnt else a) % p = x
        simp only [lt_irrefl, ite_false]; omega
      · refine ⟨k, by show k < s.cnt + 1; omega, ?_⟩
        show (if k < s.cnt then s.mark k else a) % p = x
        simp only [hk, ite_true]; exact hkx
  · intro k hk; simp [hk]
  · simp only; omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, mem_tr]
    constructor
    · rintro ((rfl | h) | ⟨_, h⟩)
      · omega
      · exact h
      · exact absurd (hVt x (hWV x h)).1 (by omega)
    · intro h; exact Or.inl (Or.inr h)
  · simp only [lt_irrefl, ite_false]; omega
  · simp only [lt_irrefl, ite_false]; exact haE

end Architecture

end GrekosTypicalOrder
