import Conjectures.GrekosTypicalOrder.CMAux
import Conjectures.GrekosTypicalOrder.RichInf

/-!
# The change of modulus (`pairs.md`) for infinite tails
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

theorem edges_of_indepS {C P : Finset ℕ} {I Tt : Set ℕ}
    (hI : ∀ u ∈ I, ∀ v ∈ I, (u ∈ Tt ∨ v ∈ Tt) → v - u ∉ Dset C P)
    {x : ℕ} (hx : x ∈ C) {t w e : ℕ} (ht : t ∈ I) (hw : w ∈ I) (htT : t ∈ Tt) (he : e ∈ P)
    (hne : e ≠ x) :
    (t : ℤ) - w ≠ (x : ℤ) - e ∧ (w : ℤ) - t ≠ (x : ℤ) - e := by
  constructor
  · intro h
    by_cases hlt : w < t
    · exact hI w hw t ht (Or.inr htT) (mem_Dset hx he hne (Or.inl (by omega)) (by omega))
    · have : t = w ∨ t < w := by omega
      rcases this with rfl | h2
      · omega
      · exact hI t ht w hw (Or.inl htT) (mem_Dset hx he hne (Or.inr (by omega)) (by omega))
  · intro h
    by_cases hlt : t < w
    · exact hI t ht w hw (Or.inl htT) (mem_Dset hx he hne (Or.inl (by omega)) (by omega))
    · have : t = w ∨ w < t := by omega
      rcases this with rfl | h2
      · omega
      · exact hI w hw t ht (Or.inr htT) (mem_Dset hx he hne (Or.inr (by omega)) (by omega))

theorem richI_filter {V : Set ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {lo : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} (hV : RichI V ok lo Ex f) (p : ℕ) (Ap : Finset ℕ) :
    RichI {v | v ∈ V ∧ v % p ∈ Ap}
      (fun k i j s => k = p ∧ i ∈ Ap ∧ j ∈ Ap ∧ ok k i j s) lo Ex f := by
  apply richI_of_tr
  intro H
  have : tr {v | v ∈ V ∧ v % p ∈ Ap} H = (tr V H).filter (fun v => v % p ∈ Ap) := by
    ext x
    simp only [mem_tr, mem_filter, Set.mem_ofPred_eq]
    tauto
  rw [this]
  exact rich_filter (rich_tr_of_richI hV H) p Ap

theorem change_of_modulus_inf
    {M N lo : ℕ} {E C P Ex : Finset ℕ} {V : Set ℕ} {f : ℕ → ℕ} {m d p q c b : ℕ}
    {Ks Ks' Ap A : Finset ℕ} {JT BT Pm J1 LT K0 : ℕ}
    (hm : 0 < m) (hp : 0 < p) (hpq : p ∣ q) (hq : 0 < q)
    (hCE : C ⊆ E) (hb : b ∈ C) (hEM : ∀ e ∈ E, e ≤ M)
    (hVd : ∀ v ∈ V, v ≡ d [MOD m])
    (hEcl : ∀ r, ∃ e ∈ E, e ≡ r [MOD m]) (hCd : ∀ x ∈ C, ¬ x ≡ d [MOD m])
    (huniq : ∀ x ∈ C, UniqueAt ((E : Set ℕ) ∪ V) x)
    (hcov : ∀ g, N ≤ g → g ∈ 3 • ((E : Set ℕ) ∪ V))
    (hV : RichI V (fun k i j s => okC Ks m d k i j s ∧ (k = p → i ∈ Ap ∧ j ∈ Ap)) lo Ex
      (fun _ s => f s)) (hpKs : p ∈ Ks)
    (hExs : ∀ s ∈ Ex, ∃ a ∈ E, ∃ b ∈ E, s = a + b)
    (hEP : E ⊆ P) (hPEV : (P : Set ℕ) ⊆ (E : Set ℕ) ∪ V)
    (hPsmall : ∀ v ∈ V, v ≤ lo + M → v ∈ P)
    (hPcl : ∀ r, ∃ o ∈ P, o ≡ r [MOD q]) (hPm : ∀ o ∈ P, o ≤ Pm)
    (hPalone : ∀ o ∈ P, o ≡ b [MOD q] → o = b)
    (hcx : ∀ x ∈ C, ¬ c ≡ x [MOD p]) (hcb : ∀ x ∈ C, ¬ c + b ≡ 2 * x [MOD p])
    (hApl : ∀ a ∈ Ap, a < p) (hApc : p < 2 * Ap.card)
    (hAp : ∀ a ∈ Ap, ∀ x ∈ C, ¬ a ≡ x [MOD p] ∧ ¬ a + x ≡ 2 * c [MOD p])
    (hAl : ∀ a ∈ A, a < m) (hAc : m < 2 * A.card)
    (hA : ∀ a ∈ A, ¬ a ≡ d [MOD m] ∧ ∀ x ∈ C, ¬ a ≡ x [MOD m] ∧ ¬ a + x ≡ 2 * d [MOD m])
    (hJT : K0 + 2 * Pm < JT)
    (hKs' : ∀ k0 ∈ insert 1 Ks', 0 < k0 ∧ Nat.Coprime q (m * k0) ∧ q * (m * k0) ≤ BT)
    (hpk : ∀ k0 ∈ insert 1 Ks', m * k0 ≠ p)
    (hlo : (∑ k ∈ insert p ((insert 1 Ks').image (fun k0 => m * k0)), k * k) + 2 ≤ lo)
    (hloLT : lo ≤ LT) (hLT : LT + Pm ≤ J1 + 1)
    (hK0 : lo + M ≤ K0) (hK0J : K0 ≤ J1) (hf1 : ∀ s, lo ≤ s → 1 ≤ f s)
    (hfW : ∀ s, K0 ≤ s + M →
      2 * P.card + (Dset C P).card + Gf (2 * (Dset C P).card) s ≤ f s)
    (hfT : ∀ s, LT ≤ s →
      2 * P.card + (Dset C P).card + Gf (2 * (Dset C P).card) s ≤ ((s + 1) / 2 - JT) / BT) :
    ∃ (O : Finset ℕ) (T : Set ℕ),
      E ⊆ O ∧ (O : Set ℕ) ⊆ (E : Set ℕ) ∪ V ∧ (∀ o ∈ O, o ≤ max Pm J1) ∧
      (∀ r, ∃ o ∈ O, o ≡ r [MOD q]) ∧ (∀ o ∈ O, o ≡ b [MOD q] → o = b) ∧
      (∀ t ∈ T, t ≡ c [MOD q] ∧ Pm < t ∧ t ∉ O ∧ JT ≤ t) ∧
      (∀ x ∈ C, ¬ x ≡ c [MOD q] ∧ ¬ c + b ≡ 2 * x [MOD q]) ∧
      (∀ x ∈ C, UniqueAt ((O : Set ℕ) ∪ T) x) ∧
      (∀ g, N ≤ g → g ∈ 3 • ((O : Set ℕ) ∪ T)) ∧
      RichI T (okTag Ks' m A q c) lo Ex
        (fun _ s => ((((s + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
          Gf (2 * (Dset C P).card) s) := by
  set Ks'' := insert 1 Ks' with hKs''
  set V0 : Set ℕ := {v | v ∈ V ∧ v % p ∈ Ap} with hV0
  set T0 : Set ℕ := {x | JT ≤ x ∧ x ≡ c [MOD q] ∧ x % m ∈ A} with hT0
  have hRW : RichI V0 (fun k i j s => k = p ∧ i ∈ Ap ∧ j ∈ Ap ∧ okC Ks m d k i j s) lo Ex
      (fun _ s => f s) :=
    (richI_filter hV p Ap).mono Set.Subset.rfl
      (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ => ⟨h.2.1, h.2.2.1⟩⟩) le_rfl
      Finset.Subset.rfl (fun _ _ => le_rfl)
  have hRT : RichI T0 (okTag Ks'' m A q c) lo ∅
      (fun _ s => ((s + 1) / 2 - JT) / BT) := by
    have h0 := rich_window_tag_inf hm hq A c JT Ks'' BT hKs'
    intro k i hi' j hj s h1 h3 hok h5
    by_cases hs : 2 * JT ≤ s
    · exact h0 k i hi' j hj s hs h3 hok h5
    · have : ((s + 1) / 2 - JT) = 0 := by omega
      simp [this]
  have hR := RichI.union_or hRW hRT (le_refl lo)
    (f := fun k s => if k = p then f s else ((s + 1) / 2 - JT) / BT)
    (fun k i j s h => by simp [h.1])
    (fun k i j s h => by
      obtain ⟨⟨k0, hk0, hk⟩, _⟩ := h
      have : k ≠ p := by rw [hk]; exact hpk k0 hk0
      simp [this])
  obtain ⟨I, hIsub, hIind, hIR⟩ := thin_rich_infinite hR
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
    have h1 : x ≡ d [MOD m] := hVd x hx.1
    have h2 : x % m ∈ A := hx'.2.2
    exact (hA _ h2).1 ((Nat.mod_modEq x m).trans h1)
  have hIcases : ∀ u ∈ I, u ∈ V0 ∨ u ∈ T0 := fun u hu => (hIsub hu).1
  have hindep : ∀ u ∈ I, ∀ v ∈ I, v - u ∉ Dset C P := fun u hu v hv => (hIind u hu v hv).2
  set Lw : Set ℕ := {w | w ∈ V0 ∧ w ≤ K0} with hLw
  set W' : Set ℕ := (I ∩ V0) ∪ Lw with hW'
  set T : Set ℕ := I ∩ T0 with hT
  set I2 : Set ℕ := I ∪ Lw with hI2
  have hDle : ∀ n ∈ Dset C P, n ≤ Pm := by
    intro n hn
    unfold Dset at hn
    obtain ⟨⟨x, e⟩, hxe, rfl⟩ := mem_image.1 hn
    have hx := (mem_product.1 (mem_filter.1 hxe).1).1
    have he := (mem_product.1 (mem_filter.1 hxe).1).2
    have h1 := hPm e he
    have h2 := hPm x (hEP (hCE hx))
    simp only
    split_ifs <;> omega
  have hindep2 : ∀ u ∈ I2, ∀ v ∈ I2, (u ∈ T ∨ v ∈ T) → v - u ∉ Dset C P := by
    intro u hu v hv huv hD
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hindep u hu v hv hD
    · rcases huv with huT | hvT
      · have h1 : JT ≤ u := huT.2.1
        have h2 := hv.2
        have h3 : v - u = 0 := by omega
        rw [h3] at hD
        exact zero_notMem_Dset C P hD
      · exact hdisj v hv.1 hvT.2
    · rcases huv with huT | hvT
      · exact hdisj u hu.1 huT.2
      · have h1 : JT ≤ v := hvT.2.1
        have h4 := hDle _ hD
        have h2 := hu.2
        omega
    · rcases huv with huT | hvT
      · exact hdisj u hu.1 huT.2
      · exact hdisj v hv.1 hvT.2
  set O : Finset ℕ := P ∪ tr W' J1 with hO
  have hW'V0 : ∀ w ∈ W', w ∈ V0 ∧ w ∈ I2 := by
    intro w hw
    rcases hw with hw | hw
    · exact ⟨hw.2, Or.inl hw.1⟩
    · exact ⟨hw.1, Or.inr hw⟩
  have hTT0 : ∀ t ∈ T, t ∈ T0 ∧ t ∈ I := fun t ht => ⟨ht.2, ht.1⟩
  have hW'V : ∀ w ∈ W', w ∈ V ∧ w % p ∈ Ap := fun w hw => (hW'V0 w hw).1
  have hOEV : (O : Set ℕ) ⊆ (E : Set ℕ) ∪ V := by
    intro o ho
    rcases mem_union.1 (Finset.mem_coe.1 ho) with h | h
    · exact hPEV (Finset.mem_coe.2 h)
    · exact Or.inr (hW'V _ (mem_tr.1 h).2).1
  have hOb : ∀ o ∈ O, o ≤ max Pm J1 := by
    intro o ho
    rcases mem_union.1 ho with h | h
    · exact (hPm o h).trans (le_max_left _ _)
    · exact (mem_tr.1 h).1.trans (le_max_right _ _)
  have hOalone : ∀ o ∈ O, o ≡ b [MOD q] → o = b := by
    intro o ho hob
    rcases mem_union.1 ho with h | h
    · exact hPalone o h hob
    · exfalso
      have hw := hW'V _ (mem_tr.1 h).2
      have h1 : o ≡ b [MOD p] := Nat.ModEq.of_dvd hpq hob
      exact (hAp _ hw.2 b hb).1 ((Nat.mod_modEq o p).trans h1)
  have hTprops : ∀ t ∈ T, t ≡ c [MOD q] ∧ Pm < t ∧ t ∉ O ∧ JT ≤ t := by
    intro t ht
    obtain ⟨ht0, htI⟩ := hTT0 t ht
    obtain ⟨h1, h3, h4⟩ := ht0
    refine ⟨h3, by omega, ?_, h1⟩
    intro hO'
    rcases mem_union.1 hO' with h | h
    · have := hPm t h; omega
    · exact hdisj t (hW'V0 t (mem_tr.1 h).2).1 ⟨h1, h3, h4⟩
  have hmarks : ∀ x ∈ C, ¬ x ≡ c [MOD q] ∧ ¬ c + b ≡ 2 * x [MOD q] := by
    intro x hx
    exact ⟨fun h => hcx x hx (Nat.ModEq.of_dvd hpq h).symm,
      fun h => hcb x hx (Nat.ModEq.of_dvd hpq h)⟩
  have hGpos : ∀ s, 0 < Gf (2 * (Dset C P).card) s := fun s => Gf_pos _ s
  have huniqOT : ∀ x ∈ C, UniqueAt ((O : Set ℕ) ∪ T) x := by
    intro x hx
    have hxP : x ∈ P := hEP (hCE hx)
    have hUP : UniqueAt ((P : Set ℕ) ∪ W') x := by
      refine (huniq x hx).mono ?_
      intro y hy
      rcases hy with hy | hy
      · exact hPEV hy
      · exact Or.inr (hW'V y hy).1
    have hU := uniqueAt_union (P := (P : Set ℕ)) (W := W') (T := T)
      (x := x) (p := p) (m := m) (c := c) (d := d) (Mx := Pm) hUP (Finset.mem_coe.2 hxP)
      (hCd x hx)
      (fun h => hcx x hx h.symm)
      (fun w hw => hVd w (hW'V w hw).1)
      (fun w hw h => (hAp _ (hW'V w hw).2 x hx).1 ((Nat.mod_modEq w p).trans h))
      (fun w hw h => (hAp _ (hW'V w hw).2 x hx).2
        (((Nat.mod_modEq w p).add_right x).trans h))
      (fun t ht => Nat.ModEq.of_dvd hpq (hTprops t ht).1)
      (fun t ht h => (hA _ (hTT0 t ht).1.2.2).2 x hx |>.1
        ((Nat.mod_modEq t m).trans h))
      (fun t ht h => (hA _ (hTT0 t ht).1.2.2).2 x hx |>.2
        (((Nat.mod_modEq t m).add_right x).trans h))
      (fun e he => hPm e (Finset.mem_coe.1 he))
      (fun t ht => by have := (hTprops t ht).2.2.2; omega)
      (fun t ht w hw e he => by
        by_cases hex : e = x
        · exact Or.inl hex
        · exact Or.inr (edges_of_indepS hindep2 hx (Or.inl (hTT0 t ht).2) (hW'V0 w hw).2 ht
            (Finset.mem_coe.1 he) hex))
      (fun t ht t' ht' e he => by
        by_cases hex : e = x
        · exact Or.inl hex
        · exact Or.inr (edges_of_indepS hindep2 hx (Or.inl (hTT0 t' ht').2) (Or.inl (hTT0 t ht).2) ht'
            (Finset.mem_coe.1 he) hex).1)
    refine hU.mono ?_
    intro y hy
    rcases hy with hy | hy
    · rcases mem_union.1 (Finset.mem_coe.1 hy) with h | h
      · exact Or.inl (Or.inl (Finset.mem_coe.2 h))
      · exact Or.inl (Or.inr (mem_tr.1 h).2)
    · exact Or.inr hy
  have hTclass : ∀ u ∈ I, ∀ k0 i, u ≡ i [MOD m * k0] → i % m ∈ A → u ∈ T := by
    intro u hu k0 i hui hiA
    have hum : u % m = i % m := Nat.ModEq.of_mul_right k0 hui
    rcases hIcases u hu with h | h
    · exfalso
      exact (hA (u % m) (by rw [hum]; exact hiA)).1
        ((Nat.mod_modEq u m).trans (hVd u h.1))
    · exact ⟨hu, h⟩
  have hRTout : RichI T (okTag Ks' m A q c) lo Ex
      (fun _ s => ((((s + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
        Gf (2 * (Dset C P).card) s) := by
    intro k i hi' j hj s h1 h3 hok h5
    obtain ⟨⟨k0, hk0, hk⟩, hiA, hjA, hs⟩ := hok
    have hk0' : k0 ∈ Ks'' := mem_insert_of_mem hk0
    have hne : k ≠ p := by rw [hk]; exact hpk k0 hk0'
    have h := hIR k i hi' j hj s h1 h3 (Or.inr ⟨⟨k0, hk0', hk⟩, hiA, hjA, hs⟩) h5
    have h' : ((((s + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
        Gf (2 * (Dset C P).card) s ≤ PairCntS I k i j s := by simpa [hne] using h
    refine h'.trans ?_
    unfold PairCntS PairCnt
    refine card_le_card ?_
    intro u hu
    simp only [mem_filter, mem_tr] at hu ⊢
    obtain ⟨⟨hus, huI⟩, hu1, ⟨hsus, hsuI⟩, hu2, hu3⟩ := hu
    subst hk
    exact ⟨⟨hus, hTclass u huI k0 i hu1 hiA⟩, hu1, ⟨hsus, hTclass _ hsuI k0 j hu2 hjA⟩, hu2, hu3⟩
  have hcovOT : ∀ g, N ≤ g → g ∈ 3 • ((O : Set ℕ) ∪ T) := by
    intro g hNg
    have hPO : ∀ x ∈ P, x ∈ O := fun x hx => mem_union_left _ hx
    rcases le_or_gt g (lo + M) with hA1 | hA1
    · refine three_of_small (hcov g hNg) ?_
      intro x hx hxg
      rcases hx with hx | hx
      · exact Or.inl (Finset.mem_coe.2 (hPO x (hEP (Finset.mem_coe.1 hx))))
      · exact Or.inl (Finset.mem_coe.2 (hPO x (hPsmall x hx (by omega))))
    rcases le_or_gt g K0 with hK | hK
    · have hcv := coverage_of_richI (E := E) (m := m) (d := d) (M := M) (k := p) (lo := lo) (g := g)
        hRW hm hp
        (fun s hs => by
          obtain ⟨a, ha, b', hb', hab⟩ := exists_add_mod_of_card_gt_half hp Ap hApl hApc s
          exact ⟨a, hApl a ha, b', hApl b' hb', ⟨rfl, ha, hb', hpKs, hs⟩, hab.symm⟩)
        hEM hEcl hExs (fun s hs => hf1 s hs) (by omega)
      refine three_of_small hcv ?_
      intro x hx hxg
      rcases hx with hx | hx
      · exact Or.inl (Finset.mem_coe.2 (hPO x (hEP (Finset.mem_coe.1 hx))))
      · exact Or.inl (Finset.mem_coe.2 (mem_union_right _
          (mem_tr.2 ⟨by omega, Or.inr ⟨hx, by omega⟩⟩)))
    rcases le_or_gt g J1 with hB1 | hB1
    · have hRB := Rich.mono (rich_tr_of_richI hIR g) (V' := tr I g) subset_rfl
        (fun _ _ _ _ h => h) (le_max_left lo (K0 - M)) le_rfl subset_rfl (fun _ _ => le_rfl)
      have hcv := coverage_of_rich (E := E) (m := m) (d := d) (M := M) (k := p) hRB hm hp
        (fun s hs => by
          obtain ⟨a, ha, b', hb', hab⟩ := exists_add_mod_of_card_gt_half hp Ap hApl hApc s
          exact ⟨a, hApl a ha, b', hApl b' hb', Or.inl ⟨rfl, ha, hb', hpKs, hs⟩, hab.symm⟩)
        hEM hEcl hExs (fun s h1 h2 => by
          have h5 : 1 ≤ ((f s - 2 * P.card - (Dset C P).card) / Gf (2 * (Dset C P).card) s) := by
            rw [Nat.le_div_iff_mul_le (hGpos s)]
            have := hfW s (by omega)
            omega
          simpa using h5) (by omega) le_rfl
      refine three_of_small hcv ?_
      intro x hx hxg
      rcases hx with hx | hx
      · exact Or.inl (Finset.mem_coe.2 (hPO x (hEP (Finset.mem_coe.1 hx))))
      · have hxI := (mem_tr.1 (Finset.mem_coe.1 hx)).2
        rcases hIcases x hxI with h | h
        · exact Or.inl (Finset.mem_coe.2 (mem_union_right _
            (mem_tr.2 ⟨by omega, Or.inl ⟨hxI, h⟩⟩)))
        · exact Or.inr ⟨hxI, h⟩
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
        have h := hIR m a (hAl a ha) b' (hAl b' hb') (g - e) (by omega) hex
          (Or.inr hok) hab.symm
        have hne : m ≠ p := by simpa using hmpos
        have h1 : 1 ≤ ((((g - e) + 1) / 2 - JT) / BT - 2 * P.card - (Dset C P).card) /
            Gf (2 * (Dset C P).card) (g - e) := by
          rw [Nat.le_div_iff_mul_le (hGpos _)]
          have := hfT (g - e) hsLT
          omega
        have hpos : 0 < PairCntS I m a b' (g - e) := by
          refine lt_of_lt_of_le h1 ?_
          simpa [hne] using h
        unfold PairCntS PairCnt at hpos
        obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
        simp only [mem_filter, mem_tr] at hu
        obtain ⟨⟨_, huI⟩, hu1, ⟨_, hsuI⟩, hu2, hu3⟩ := hu
        have hT1 : u ∈ T := hTclass u huI 1 a (by simpa using hu1)
          (by rw [Nat.mod_eq_of_lt (hAl a ha)]; exact ha)
        have hT2 : g - e - u ∈ T := hTclass _ hsuI 1 b' (by simpa using hu2)
          (by rw [Nat.mod_eq_of_lt (hAl b' hb')]; exact hb')
        exact mem_three.2 ⟨e, Or.inl (Finset.mem_coe.2 (hPO e he)), u,
          Or.inr hT1, g - e - u, Or.inr hT2, by omega⟩
  exact ⟨O, T, fun e he => mem_union_left _ (hEP he), hOEV, hOb,
    fun r => by
      obtain ⟨o, ho, hor⟩ := hPcl r
      exact ⟨o, mem_union_left _ ho, hor⟩,
    hOalone, hTprops, hmarks, huniqOT, hcovOT, hRTout⟩

end GrekosTypicalOrder
