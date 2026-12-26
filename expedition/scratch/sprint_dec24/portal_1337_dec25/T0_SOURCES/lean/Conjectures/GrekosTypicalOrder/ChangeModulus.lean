import Conjectures.GrekosTypicalOrder.CMAux

/-!
# The change of modulus (`pairs.md`, finite form)
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

theorem change_of_modulus
    {M N lo hi : ℕ} {E C V P Ex : Finset ℕ} {f : ℕ → ℕ} {m d p q c b : ℕ}
    {Ks Ks' Ap A : Finset ℕ} {JT YT BT Pm J1 LT : ℕ}
    (hm : 0 < m) (hp : 0 < p) (hpq : p ∣ q) (hq : 0 < q)
    (hCE : C ⊆ E) (hb : b ∈ C) (hEM : ∀ e ∈ E, e ≤ M)
    (hVd : ∀ v ∈ V, v ≡ d [MOD m])
    (hEcl : ∀ r, ∃ e ∈ E, e ≡ r [MOD m]) (hCd : ∀ x ∈ C, ¬ x ≡ d [MOD m])
    (huniq : ∀ x ∈ C, UniqueAt ((E : Set ℕ) ∪ (V : Set ℕ)) x)
    (hcov : ∀ g, N ≤ g → g ≤ hi → g ∈ 3 • ((E : Set ℕ) ∪ (V : Set ℕ)))
    (hV : Rich V (okC Ks m d) lo hi Ex (fun _ s => f s)) (hpKs : p ∈ Ks)
    (hExs : ∀ s ∈ Ex, ∃ a ∈ E, ∃ b ∈ E, s = a + b)
    (hEP : E ⊆ P) (hPEV : P ⊆ E ∪ V) (hPsmall : ∀ v ∈ V, v ≤ lo + M → v ∈ P)
    (hPcl : ∀ r, ∃ o ∈ P, o ≡ r [MOD q]) (hPm : ∀ o ∈ P, o ≤ Pm)
    (hPalone : ∀ o ∈ P, o ≡ b [MOD q] → o = b)
    (hcx : ∀ x ∈ C, ¬ c ≡ x [MOD p]) (hcb : ∀ x ∈ C, ¬ c + b ≡ 2 * x [MOD p])
    (hApl : ∀ a ∈ Ap, a < p) (hApc : p < 2 * Ap.card)
    (hAp : ∀ a ∈ Ap, ∀ x ∈ C, ¬ a ≡ x [MOD p] ∧ ¬ a + x ≡ 2 * c [MOD p])
    (hAl : ∀ a ∈ A, a < m) (hAc : m < 2 * A.card)
    (hA : ∀ a ∈ A, ¬ a ≡ d [MOD m] ∧ ∀ x ∈ C, ¬ a ≡ x [MOD m] ∧ ¬ a + x ≡ 2 * d [MOD m])
    (hJT : 2 * Pm < JT)
    (hKs' : ∀ k0 ∈ insert 1 Ks', 0 < k0 ∧ Nat.Coprime q (m * k0) ∧ q * (m * k0) ≤ BT)
    (hpk : ∀ k0 ∈ insert 1 Ks', m * k0 ≠ p)
    (hlo : (∑ k ∈ insert p ((insert 1 Ks').image (fun k0 => m * k0)), k * k) + 2 ≤ lo)
    (hloLT : lo ≤ LT) (hJ1H : J1 ≤ min hi (YT + JT)) (hLT : LT + Pm ≤ J1 + 1)
    (hfW : ∀ s, lo ≤ s → s ≤ J1 →
      2 * P.card + (Dset C P).card + Gf (2 * (Dset C P).card) s ≤ f s)
    (hfT : ∀ s, LT ≤ s → s ≤ min hi (YT + JT) →
      2 * P.card + (Dset C P).card + Gf (2 * (Dset C P).card) s ≤ ((s + 1) / 2 - JT) / BT) :
    ∃ O T : Finset ℕ,
      E ⊆ O ∧ O ⊆ E ∪ V ∧ (∀ o ∈ O, o ≤ max Pm J1) ∧
      (∀ r, ∃ o ∈ O, o ≡ r [MOD q]) ∧ (∀ o ∈ O, o ≡ b [MOD q] → o = b) ∧
      (∀ t ∈ T, t ≡ c [MOD q] ∧ Pm < t ∧ t ∉ O ∧ JT ≤ t ∧ t ≤ YT) ∧
      (∀ x ∈ C, ¬ x ≡ c [MOD q] ∧ ¬ c + b ≡ 2 * x [MOD q]) ∧
      (∀ x ∈ C, UniqueAt ((O : Set ℕ) ∪ (T : Set ℕ)) x) ∧
      (∀ g, N ≤ g → g ≤ min hi (YT + JT) → g ∈ 3 • ((O : Set ℕ) ∪ (T : Set ℕ))) ∧
      Rich T (okTag Ks' m A q c) lo (min hi (YT + JT)) Ex
        (fun _ s => ((((s + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
          Gf (2 * (Dset C P).card) s) := by
  set Ks'' := insert 1 Ks' with hKs''
  set V0 : Finset ℕ := V.filter (fun v => v % p ∈ Ap) with hV0
  set T0 : Finset ℕ := (Ico JT (YT + 1)).filter (fun x => x ≡ c [MOD q] ∧ x % m ∈ A) with hT0
  -- richness of the two families
  have hRW : Rich V0 (fun k i j s => k = p ∧ i ∈ Ap ∧ j ∈ Ap ∧ okC Ks m d k i j s) lo hi Ex
      (fun _ s => f s) :=
    rich_filter hV p Ap
  have hRT : Rich T0 (okTag Ks'' m A q c) lo (min hi (YT + JT)) ∅
      (fun _ s => ((s + 1) / 2 - JT) / BT) := by
    have h0 := rich_window_tag hm hq A c JT YT Ks'' BT hKs'
    intro k i hi' j hj s h1 h2 h3 hok h5
    by_cases hs : 2 * JT ≤ s
    · exact h0 k i hi' j hj s hs (by omega) h3 hok h5
    · have : ((s + 1) / 2 - JT) = 0 := by omega
      simp [this]
  have hR := Rich.union_or hRW hRT (le_refl lo) (min_le_left _ _)
    (f := fun k s => if k = p then f s else ((s + 1) / 2 - JT) / BT)
    (fun k i j s h => by simp [h.1])
    (fun k i j s h => by
      obtain ⟨⟨k0, hk0, hk⟩, _⟩ := h
      have : k ≠ p := by rw [hk]; exact hpk k0 hk0
      simp [this])
  obtain ⟨I, hIsub, hIind, hIR⟩ := thin_rich hR
    (Ks := insert p (Ks''.image (fun k0 => m * k0)))
    (by
      intro k i j s h
      rcases h with ⟨hk, _, _, _⟩ | ⟨⟨k0, hk0, hk⟩, _⟩
      · rw [hk]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image.2 ⟨k0, hk0, hk.symm⟩))
    (∅ : Finset ℕ) (Dset C P) P (zero_notMem_Dset C P) (by simp) (by simpa using hlo)
  simp only [union_empty, card_empty, zero_add] at hIR
  have hdisj : ∀ x ∈ V0, x ∉ T0 := by
    intro x hx hx'
    have h1 : x ≡ d [MOD m] := hVd x (mem_filter.1 hx).1
    have h2 : x % m ∈ A := (mem_filter.1 hx').2.2
    exact (hA _ h2).1 ((Nat.mod_modEq x m).trans h1)
  have hT0b : ∀ t ∈ T0, JT ≤ t ∧ t ≤ YT ∧ t ≡ c [MOD q] ∧ t % m ∈ A := by
    intro t ht
    simp only [hT0, mem_filter, mem_Ico] at ht
    exact ⟨ht.1.1, by omega, ht.2.1, ht.2.2⟩
  have hIcases : ∀ u ∈ I, u ∈ V0 ∨ u ∈ T0 := by
    intro u hu
    have := mem_sdiff.1 (hIsub hu)
    exact mem_union.1 this.1
  have hIP : ∀ u ∈ I, u ∉ P := fun u hu => (mem_sdiff.1 (hIsub hu)).2
  have hindep : ∀ u ∈ I, ∀ v ∈ I, v - u ∉ Dset C P := fun u hu v hv => (hIind u hu v hv).2
  set W' : Finset ℕ := I.filter (fun x => x ∈ V0) with hW'
  set T : Finset ℕ := I.filter (fun x => x ∈ T0) with hT
  set O : Finset ℕ := P ∪ W'.filter (fun x => x ≤ J1) with hO
  -- basic facts
  have hW'V0 : ∀ w ∈ W', w ∈ V0 ∧ w ∈ I := fun w hw => ⟨(mem_filter.1 hw).2, (mem_filter.1 hw).1⟩
  have hTT0 : ∀ t ∈ T, t ∈ T0 ∧ t ∈ I := fun t ht => ⟨(mem_filter.1 ht).2, (mem_filter.1 ht).1⟩
  have hW'V : ∀ w ∈ W', w ∈ V ∧ w % p ∈ Ap := fun w hw => by
    have := mem_filter.1 (hW'V0 w hw).1
    exact ⟨this.1, this.2⟩
  have hOEV : O ⊆ E ∪ V := by
    intro o ho
    rcases mem_union.1 ho with h | h
    · exact hPEV h
    · exact mem_union_right _ (hW'V _ (mem_filter.1 h).1).1
  have hOb : ∀ o ∈ O, o ≤ max Pm J1 := by
    intro o ho
    rcases mem_union.1 ho with h | h
    · exact (hPm o h).trans (le_max_left _ _)
    · exact (mem_filter.1 h).2.trans (le_max_right _ _)
  have hOalone : ∀ o ∈ O, o ≡ b [MOD q] → o = b := by
    intro o ho hob
    rcases mem_union.1 ho with h | h
    · exact hPalone o h hob
    · exfalso
      have hw := hW'V _ (mem_filter.1 h).1
      have h1 : o ≡ b [MOD p] := Nat.ModEq.of_dvd hpq hob
      exact (hAp _ hw.2 b hb).1 ((Nat.mod_modEq o p).trans h1)
  have hTprops : ∀ t ∈ T, t ≡ c [MOD q] ∧ Pm < t ∧ t ∉ O ∧ JT ≤ t ∧ t ≤ YT := by
    intro t ht
    obtain ⟨ht0, htI⟩ := hTT0 t ht
    obtain ⟨h1, h2, h3, h4⟩ := hT0b t ht0
    refine ⟨h3, by omega, ?_, h1, h2⟩
    intro hO'
    rcases mem_union.1 hO' with h | h
    · have := hPm t h; omega
    · exact hdisj t (hW'V0 t (mem_filter.1 h).1).1 ht0
  have hmarks : ∀ x ∈ C, ¬ x ≡ c [MOD q] ∧ ¬ c + b ≡ 2 * x [MOD q] := by
    intro x hx
    exact ⟨fun h => hcx x hx (Nat.ModEq.of_dvd hpq h).symm,
      fun h => hcb x hx (Nat.ModEq.of_dvd hpq h)⟩
  have hGpos : ∀ s, 0 < Gf (2 * (Dset C P).card) s := fun s => Gf_pos _ s
  -- uniqueness
  have huniqOT : ∀ x ∈ C, UniqueAt ((O : Set ℕ) ∪ (T : Set ℕ)) x := by
    intro x hx
    have hxP : x ∈ P := hEP (hCE hx)
    have hUP : UniqueAt ((P : Set ℕ) ∪ (W' : Set ℕ)) x := by
      refine (huniq x hx).mono ?_
      intro y hy
      rcases hy with hy | hy
      · have := hPEV (Finset.mem_coe.1 hy)
        rcases mem_union.1 this with h | h
        · exact Or.inl (Finset.mem_coe.2 h)
        · exact Or.inr (Finset.mem_coe.2 h)
      · exact Or.inr (Finset.mem_coe.2 (hW'V y (Finset.mem_coe.1 hy)).1)
    have hU := uniqueAt_union (P := (P : Set ℕ)) (W := (W' : Set ℕ)) (T := (T : Set ℕ))
      (x := x) (p := p) (m := m) (c := c) (d := d) (Mx := Pm) hUP hxP (hCd x hx)
      (fun h => hcx x hx h.symm)
      (fun w hw => hVd w (hW'V w hw).1)
      (fun w hw h => (hAp _ (hW'V w hw).2 x hx).1 ((Nat.mod_modEq w p).trans h))
      (fun w hw h => (hAp _ (hW'V w hw).2 x hx).2
        (((Nat.mod_modEq w p).add_right x).trans h))
      (fun t ht => Nat.ModEq.of_dvd hpq (hTprops t ht).1)
      (fun t ht h => (hA _ (hT0b t (hTT0 t ht).1).2.2.2).2 x hx |>.1
        ((Nat.mod_modEq t m).trans h))
      (fun t ht h => (hA _ (hT0b t (hTT0 t ht).1).2.2.2).2 x hx |>.2
        (((Nat.mod_modEq t m).add_right x).trans h))
      (fun e he => hPm e he) (fun t ht => by have := (hTprops t ht).2.2.2.1; omega)
      (fun t ht w hw e he => by
        by_cases hex : e = x
        · exact Or.inl hex
        · exact Or.inr (edges_of_indep hindep hx (hTT0 t ht).2 (hW'V0 w hw).2 he hex))
      (fun t ht t' ht' e he => by
        by_cases hex : e = x
        · exact Or.inl hex
        · exact Or.inr (edges_of_indep hindep hx (hTT0 t' ht').2 (hTT0 t ht).2 he hex).1)
    refine hU.mono ?_
    intro y hy
    rcases hy with hy | hy
    · rcases mem_union.1 (Finset.mem_coe.1 hy) with h | h
      · exact Or.inl (Or.inl (Finset.mem_coe.2 h))
      · exact Or.inl (Or.inr (Finset.mem_coe.2 (mem_filter.1 h).1))
    · exact Or.inr hy
  have hTclass : ∀ u ∈ I, ∀ k0 i, u ≡ i [MOD m * k0] → i % m ∈ A → u ∈ T := by
    intro u hu k0 i hui hiA
    have hum : u % m = i % m := Nat.ModEq.of_mul_right k0 hui
    rcases hIcases u hu with h | h
    · exfalso
      exact (hA (u % m) (by rw [hum]; exact hiA)).1
        ((Nat.mod_modEq u m).trans (hVd u (mem_filter.1 h).1))
    · exact mem_filter.2 ⟨hu, h⟩
  have hRTout : Rich T (okTag Ks' m A q c) lo (min hi (YT + JT)) Ex
      (fun _ s => ((((s + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
        Gf (2 * (Dset C P).card) s) := by
    intro k i hi' j hj s h1 h2 h3 hok h5
    obtain ⟨⟨k0, hk0, hk⟩, hiA, hjA, hs⟩ := hok
    have hk0' : k0 ∈ Ks'' := mem_insert_of_mem hk0
    have hne : k ≠ p := by rw [hk]; exact hpk k0 hk0'
    have h := hIR k i hi' j hj s h1 h2 h3 (Or.inr ⟨⟨k0, hk0', hk⟩, hiA, hjA, hs⟩) h5
    have h' : ((((s + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
        Gf (2 * (Dset C P).card) s ≤ PairCnt I k i j s := by simpa [hne] using h
    refine h'.trans (card_le_card ?_)
    intro u hu
    simp only [mem_filter] at hu ⊢
    obtain ⟨huI, hu1, hsuI, hu2, hu3⟩ := hu
    subst hk
    have hjA' : j % m ∈ A := hjA
    exact ⟨hTclass u huI k0 i hu1 hiA, hu1, hTclass _ hsuI k0 j hu2 hjA, hu2, hu3⟩
  have hcovOT : ∀ g, N ≤ g → g ≤ min hi (YT + JT) → g ∈ 3 • ((O : Set ℕ) ∪ (T : Set ℕ)) := by
    intro g hNg hgH
    have hgH1 : g ≤ hi := hgH.trans (min_le_left _ _)
    have hPO : ∀ x ∈ P, x ∈ O := fun x hx => mem_union_left _ hx
    rcases le_or_gt g (lo + M) with hA1 | hA1
    · refine three_of_small (hcov g hNg hgH1) ?_
      intro x hx hxg
      rcases hx with hx | hx
      · exact Or.inl (Finset.mem_coe.2 (hPO x (hEP (Finset.mem_coe.1 hx))))
      · exact Or.inl (Finset.mem_coe.2 (hPO x (hPsmall x (Finset.mem_coe.1 hx) (by omega))))
    rcases le_or_gt g J1 with hB1 | hB1
    · have hRB := Rich.mono hIR (Finset.Subset.refl I) (fun k i j s h => h) (le_refl lo)
        (hi' := J1) hJ1H (Finset.Subset.refl Ex) (fun k s => le_refl _)
      have hcv := coverage_of_rich (E := E) (m := m) (d := d) (M := M) (k := p) hRB hm hp
        (fun s hs => by
          obtain ⟨a, ha, b', hb', hab⟩ := exists_add_mod_of_card_gt_half hp Ap hApl hApc s
          exact ⟨a, hApl a ha, b', hApl b' hb', Or.inl ⟨rfl, ha, hb', hpKs, hs⟩, hab.symm⟩)
        hEM hEcl hExs (fun s h1 h2 => by
          have h5 : 1 ≤ ((f s - 2 * P.card - (Dset C P).card) / Gf (2 * (Dset C P).card) s) := by
            rw [Nat.le_div_iff_mul_le (hGpos s)]
            have := hfW s h1 h2
            omega
          simpa using h5) (by omega) hB1
      refine three_of_small hcv ?_
      intro x hx hxg
      rcases hx with hx | hx
      · exact Or.inl (Finset.mem_coe.2 (hPO x (hEP (Finset.mem_coe.1 hx))))
      · have hxI := Finset.mem_coe.1 hx
        rcases hIcases x hxI with h | h
        · exact Or.inl (Finset.mem_coe.2 (mem_union_right _
            (mem_filter.2 ⟨mem_filter.2 ⟨hxI, h⟩, by omega⟩)))
        · exact Or.inr (Finset.mem_coe.2 (mem_filter.2 ⟨hxI, h⟩))
    · obtain ⟨e, he, hecl⟩ := hPcl (g + (q - 1) * (2 * c))
      have heg : e ≤ g := by have := hPm e he; omega
      have hs : g - e ≡ 2 * c [MOD q] := sub_class hq heg hecl
      have hsLT : LT ≤ g - e := by have := hPm e he; omega
      by_cases hex : g - e ∈ Ex
      · obtain ⟨a', ha', b', hb', hab⟩ := hExs _ hex
        exact mem_three.2 ⟨e, Or.inl (Finset.mem_coe.2 (hPO e he)), a',
          Or.inl (Finset.mem_coe.2 (hPO a' (hEP ha'))), b',
          Or.inl (Finset.mem_coe.2 (hPO b' (hEP hb'))), by omega⟩
      · obtain ⟨a, ha, b', hb', hab⟩ := exists_add_mod_of_card_gt_half hm A hAl hAc (g - e)
        have hmpos : m * 1 ≠ p := hpk 1 (mem_insert_self _ _)
        have hok : okTag Ks'' m A q c m a b' (g - e) :=
          ⟨⟨1, mem_insert_self _ _, by simp⟩, by rw [Nat.mod_eq_of_lt (hAl a ha)]; exact ha,
            by rw [Nat.mod_eq_of_lt (hAl b' hb')]; exact hb', hs⟩
        have h := hIR m a (hAl a ha) b' (hAl b' hb') (g - e) (by omega) (by omega) hex
          (Or.inr hok) hab.symm
        have hne : m ≠ p := by simpa using hmpos
        have h1 : 1 ≤ ((((g - e) + 1) / 2 - JT) / BT - 2 * P.card - (Dset C P).card) /
            Gf (2 * (Dset C P).card) (g - e) := by
          rw [Nat.le_div_iff_mul_le (hGpos _)]
          have := hfT (g - e) hsLT (by omega)
          omega
        have hpos : 0 < PairCnt I m a b' (g - e) := by
          refine lt_of_lt_of_le h1 ?_
          simpa [hne] using h
        obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
        simp only [mem_filter] at hu
        obtain ⟨huI, hu1, hsuI, hu2, hu3⟩ := hu
        have hT1 : u ∈ T := hTclass u huI 1 a (by simpa using hu1)
          (by rw [Nat.mod_eq_of_lt (hAl a ha)]; exact ha)
        have hT2 : g - e - u ∈ T := hTclass _ hsuI 1 b' (by simpa using hu2)
          (by rw [Nat.mod_eq_of_lt (hAl b' hb')]; exact hb')
        exact mem_three.2 ⟨e, Or.inl (Finset.mem_coe.2 (hPO e he)), u,
          Or.inr (Finset.mem_coe.2 hT1), g - e - u, Or.inr (Finset.mem_coe.2 hT2), by omega⟩
  exact ⟨O, T, fun e he => mem_union_left _ (hEP he), hOEV, hOb,
    fun r => by
      obtain ⟨o, ho, hor⟩ := hPcl r
      exact ⟨o, mem_union_left _ ho, hor⟩,
    hOalone, hTprops, hmarks, huniqOT, hcovOT, hRTout⟩

end GrekosTypicalOrder
