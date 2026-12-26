import Conjectures.GrekosTypicalOrder.AddMark
import Conjectures.GrekosTypicalOrder.GapChoices
import Conjectures.GrekosTypicalOrder.ChangeModulusInf
import Conjectures.GrekosTypicalOrder.TagBridge
import Conjectures.GrekosTypicalOrder.RichAl

/-!
# The call of the change of modulus at the gap

From `Inv N 1 s` and a mark index `i` we produce `O, T, c, p'` as in `lower.md` (with the new
modulus `q = p`).
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

/-- A tail element in each allowed class modulo `p`. -/
theorem tail_rep {V : Set ℕ} {Ks : Finset ℕ} {p m d lo : ℕ} {Al Ex : Finset ℕ} {f : ℕ → ℕ}
    (hm : 0 < m) (hp : 0 < p) (hcop : Nat.Coprime m p) (hpKs : p ∈ Ks)
    (hR : RichI V (okR Ks p Al m d) lo Ex (fun _ s => f s)) (hf1 : ∀ s, lo ≤ s → 1 ≤ f s)
    {x : ℕ} (hx : x < p) (hxA : x ∈ Al) : ∃ v ∈ V, v ≡ x [MOD p] := by
  obtain ⟨s0, hs0m, hs0p⟩ := Nat.chineseRemainder hcop (2 * d) (2 * x)
  set T0 := lo + Ex.sup id + 1 with hT0
  set s := s0 + m * p * T0 with hs
  have hge : T0 ≤ s := by
    have : T0 ≤ m * p * T0 := Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hp)
    omega
  have hnEx : s ∉ Ex := by
    intro h
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  have hsm : s ≡ 2 * d [MOD m] := by
    have h1 : s ≡ s0 [MOD m] := by
      unfold Nat.ModEq
      rw [hs, mul_assoc, Nat.add_mul_mod_self_left]
    exact h1.trans hs0m
  have hsp : s ≡ 2 * x [MOD p] := by
    have h1 : s ≡ s0 [MOD p] := by
      unfold Nat.ModEq
      rw [hs, mul_comm m p, mul_assoc, Nat.add_mul_mod_self_left]
    exact h1.trans hs0p
  have h := hR p x hx x hx s (by omega) hnEx ⟨⟨hpKs, hsm⟩, fun _ => ⟨hxA, hxA⟩⟩
    (by rw [two_mul] at hsp; exact hsp)
  have hpos : 0 < PairCntS V p x x s := lt_of_lt_of_le (hf1 s (by omega)) h
  unfold PairCntS PairCnt at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
  simp only [mem_filter, mem_tr] at hu
  exact ⟨u, hu.1.2, hu.2.1⟩


theorem gap_cm (N : ℕ) {s : Architecture.StageData} (hs : Architecture.Inv N 1 s) {i : ℕ} (hi : i < s.cnt) :
    ∃ (m lo p p' c : ℕ) (Ex A O : Finset ℕ) (T : Set ℕ) (f' : ℕ → ℕ),
      0 < m ∧ 8 * (s.cnt + 1) < m ∧ 8 * (s.cnt + 1 + 2) < p ∧ Nat.Coprime m p ∧
      p'.Prime ∧ max m p < p' ∧ (∀ z ∈ Ex, ∃ a ∈ s.E, ∃ b ∈ s.E, z = a + b) ∧
      (∀ a ∈ A, a < m) ∧ m < 2 * A.card ∧
      s.E ⊆ O ∧ (O : Set ℕ) ⊆ (s.E : Set ℕ) ∪ s.tail ∧ (∀ r, ∃ o ∈ O, o ≡ r [MOD p]) ∧
      (∀ o ∈ O, o ≡ s.mark i [MOD p] → o = s.mark i) ∧
      (∀ t ∈ T, t ≡ c [MOD p] ∧ s.M < t ∧ t ∉ O) ∧
      (∀ k < s.cnt, ¬ s.mark k ≡ c [MOD p] ∧ ¬ c + s.mark i ≡ 2 * s.mark k [MOD p]) ∧
      (∀ k < s.cnt, UniqueAt ((O : Set ℕ) ∪ T) (s.mark k)) ∧
      (∀ g, N ≤ g → g ∈ 3 • ((O : Set ℕ) ∪ T)) ∧
      RichI T (okC {1, p'} p c) lo Ex (fun _ s => f' s) ∧ Superlog f' := by
  obtain ⟨m, d, lo0, p, f, Ex, Al, hm, hmc, hEM, hmE, hEcl, hCd, hVt, huniq, hcov, hExs, hp8,
    hcop, hRich, hSL, hAlp, hAlc, hAlt, hAlm, hZ1, _, hG1⟩ := hs
  set C : Finset ℕ := (range s.cnt).image s.mark with hC
  have hCcard : C.card ≤ s.cnt := card_image_le.trans (by simp)
  have hbC : s.mark i ∈ C := mem_image.2 ⟨i, mem_range.2 hi, rfl⟩
  have hmC : ∀ x ∈ C, ∃ k < s.cnt, s.mark k = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    exact ⟨k, mem_range.1 hk, rfl⟩
  have hCE : C ⊆ s.E := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := hmC x hx
    exact hmE k hk
  obtain ⟨c, hc, Ap, hApl, hApc, hApAl, hAp⟩ := exists_c_Ap (C := C) (Al := Al) (b := s.mark i)
    (p := p) (by omega) (by
      intro x hx hxA
      obtain ⟨k, hk, hkx⟩ := hG1 rfl x hx hxA
      exact ⟨s.mark k, mem_image.2 ⟨k, mem_range.2 hk, rfl⟩, hkx⟩)
  obtain ⟨A, hAl, hAc, hA⟩ := exists_A_mod (C := C) (m := m) (d := d) (by omega)
  obtain ⟨p', hp'ge, hp'pr⟩ := Nat.exists_infinite_primes (max m p + 1)
  have hp'gt : max m p < p' := by omega
  have hm0 : 0 < m := hm
  have hp0 : 0 < p := by omega
  have hp'0 : 0 < p' := by omega
  have hcopp' : Nat.Coprime p p' := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp'pr]
    intro h
    have := Nat.le_of_dvd hp0 h
    omega
  have hcopm' : Nat.Coprime m p' := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp'pr]
    intro h
    have := Nat.le_of_dvd hm0 h
    omega
  set Ks' : Finset ℕ := {1, p'} with hKs'def
  set BT : ℕ := p * (m * p') with hBT
  have hBT0 : 0 < BT := Nat.mul_pos hp0 (Nat.mul_pos hm0 hp'0)
  have hKs'' : insert 1 Ks' = Ks' := by simp [hKs'def]
  have hKs'c : ∀ k0 ∈ insert 1 Ks', 0 < k0 ∧ Nat.Coprime p (m * k0) ∧ p * (m * k0) ≤ BT := by
    intro k0 hk0
    rw [hKs''] at hk0
    simp only [hKs'def, mem_insert, mem_singleton] at hk0
    rcases hk0 with h | h
    · subst h
      refine ⟨by norm_num, by simpa using hcop.symm, ?_⟩
      have : m * 1 ≤ m * p' := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul_left _ this
    · subst h
      exact ⟨hp'0, Nat.Coprime.mul_right hcop.symm hcopp', le_rfl⟩
  have hmp : m ≠ p := by
    intro h
    rw [h] at hcop
    simp at hcop
    omega
  have hpk : ∀ k0 ∈ insert 1 Ks', m * k0 ≠ p := by
    intro k0 hk0
    rw [hKs''] at hk0
    simp only [hKs'def, mem_insert, mem_singleton] at hk0
    rcases hk0 with h | h
    · subst h; simpa using hmp
    · subst h
      have : k0 ≤ m * k0 := Nat.le_mul_of_pos_left _ hm0
      omega
  obtain ⟨L1, hL1⟩ := hSL 1
  set S0 := (∑ k ∈ insert p ((insert 1 Ks').image (fun k0 => m * k0)), k * k) + 2 with hS0
  set lo1 := max (max lo0 S0) L1 with hlo1
  have hlo01 : lo0 ≤ lo1 := (le_max_left _ _).trans (le_max_left _ _)
  have hlo1S : S0 ≤ lo1 := (le_max_right _ _).trans (le_max_left _ _)
  have hf1 : ∀ s', lo1 ≤ s' → 1 ≤ f s' := by
    intro s' hs'
    have := hL1 s' ((le_max_right _ _).trans hs')
    have h1 : 1 ≤ (Nat.log 2 s' + 1) ^ 1 := by simp
    omega
  have hRich1 : RichI s.tail (okR {1, p} p Al m d) lo1 Ex (fun _ s => f s) :=
    hRich.mono Set.Subset.rfl (fun _ _ _ _ h => h) hlo01 Finset.Subset.rfl (fun _ _ => le_rfl)
  have hVap : RichI s.tail
      (fun k i j s => okC {1, p} m d k i j s ∧ (k = p → i ∈ Ap ∧ j ∈ Ap)) lo1 Ex
      (fun _ s => f s) :=
    hRich1.mono Set.Subset.rfl (fun k i j s h => ⟨h.1, fun hk =>
      ⟨hApAl _ (h.2 hk).1, hApAl _ (h.2 hk).2⟩⟩) le_rfl Finset.Subset.rfl (fun _ _ => le_rfl)
  have hrepx : ∀ x, ∃ v, x < p → x ∈ Al → v ∈ s.tail ∧ v ≡ x [MOD p] := by
    intro x
    by_cases h : x < p ∧ x ∈ Al
    · obtain ⟨v, hv, hvx⟩ := tail_rep (Ks := {1, p}) hm0 hp0 hcop (by simp) hRich1 hf1 h.1 h.2
      exact ⟨v, fun _ _ => ⟨hv, hvx⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose rep hrep using hrepx
  set R := (range p).sup rep with hR
  obtain ⟨P, hEP, hPEV, hPsmall, hPcl, hPm, hPalone⟩ := exists_P2 (E := s.E) (V := s.tail)
    (Em := s.M) (J0 := lo1 + s.M) (q := p) (b := s.mark i) (R := R) hp0 (hmE i hi) hEM
    (by
      intro o ho hob
      rcases ho with ho | ⟨ho, _⟩
      · exact hZ1 i hi o ho hob
      · exfalso
        have h1 := hAlt o ho
        have h2 : o % p = s.mark i % p := hob
        exact hAlm i hi (h2 ▸ h1))
    (by
      intro r
      by_cases hr : r % p ∈ Al
      · right
        refine ⟨rep (r % p), (hrep _ (Nat.mod_lt _ hp0) hr).1,
          (hrep _ (Nat.mod_lt _ hp0) hr).2.trans (Nat.mod_modEq r p),
          Finset.le_sup (f := rep) (mem_range.2 (Nat.mod_lt _ hp0))⟩
      · left
        obtain ⟨k, hk, hkx⟩ := hG1 rfl (r % p) (Nat.mod_lt _ hp0) hr
        exact ⟨s.mark k, hmE k hk, by
          have : s.mark k % p = r % p := hkx
          exact this⟩)
  set Pm := max (max s.M (lo1 + s.M)) R with hPmdef
  set c0 := 2 * P.card + (Dset C P).card with hc0
  set Δ := 2 * (Dset C P).card with hΔ
  obtain ⟨T1, hT1⟩ := superlog_dominates hSL c0 Δ
  set K0 := max (lo1 + s.M) (T1 + s.M) with hK0def
  set JT := K0 + 2 * Pm + 1 with hJTdef
  have hwin := superlog_window JT BT hBT0
  obtain ⟨T2, hT2⟩ := superlog_dominates hwin c0 Δ
  set LT := max lo1 T2 with hLTdef
  set J1 := max K0 (LT + Pm) with hJ1
  obtain ⟨O, T, hEO, hOEV, hOb, hOcl, hOalone, hTp, hmarks, huniqOT, hcovOT, hRT⟩ :=
    change_of_modulus_inf (M := s.M) (N := N) (lo := lo1) (E := s.E) (C := C) (P := P) (Ex := Ex)
      (V := s.tail) (f := f) (m := m) (d := d) (p := p) (q := p) (c := c) (b := s.mark i)
      (Ks := {1, p}) (Ks' := Ks') (Ap := Ap) (A := A) (JT := JT) (BT := BT) (Pm := Pm)
      (J1 := J1) (LT := LT) (K0 := K0)
      hm0 hp0 dvd_rfl hp0 hCE hbC hEM (fun v hv => (hVt v hv).2) hEcl
      (by intro x hx; obtain ⟨k, hk, rfl⟩ := hmC x hx; exact hCd k hk)
      (by intro x hx; obtain ⟨k, hk, rfl⟩ := hmC x hx; exact huniq k hk) hcov hVap (by simp)
      hExs hEP hPEV hPsmall hPcl hPm hPalone (fun x hx => (hc x hx).1) (fun x hx => (hc x hx).2)
      hApl hApc hAp hAl hAc hA
      (by omega) hKs'c hpk hlo1S (le_max_left _ _) (by omega)
      (by omega) (by omega) hf1
      (fun s' hs' => hT1 s' (by omega))
      (fun s' hs' => hT2 s' ((le_max_right _ _).trans hs'))
  have hbr := richI_tag_to_plain (Ks := Ks') (m := m) (q := p) (c := c) (lo := lo1) (A := A)
    (Ex := Ex) hm0 hAl hAc (fun k0 hk0 => by
      refine ⟨(hKs'c k0 (mem_insert_of_mem hk0)).1, ?_⟩
      simp only [hKs'def, mem_insert, mem_singleton] at hk0
      rcases hk0 with h | h
      · subst h; simp
      · subst h; exact hcopm') hRT
  have hsl : Superlog (fun s' => ((((s' + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
      Gf (2 * (Dset C P).card) s') := by
    have h := superlog_thin hwin c0 0 Δ
    have e : (fun s' => ((((s' + 1) / 2 - JT) / BT) - 2 * P.card - (Dset C P).card) /
        Gf (2 * (Dset C P).card) s') = fun s' => ((((s' + 1) / 2 - JT) / BT) - c0) /
        Gf Δ s' - 0 := by
      funext s'
      simp only [hc0, hΔ, Nat.sub_sub, Nat.sub_zero]
    rw [e]; exact h
  refine ⟨m, lo1, p, p', c, Ex, A, O, T, _, hm0, hmc, hp8, hcop, hp'pr, hp'gt, hExs, hAl, hAc,
    hEO, hOEV, hOcl, hOalone, ?_, ?_, ?_, hcovOT, hbr, hsl⟩
  · intro t ht
    obtain ⟨h1, h2, h3, _⟩ := hTp t ht
    exact ⟨h1, lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) h2, h3⟩
  · intro k hk
    exact hmarks (s.mark k) (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)
  · intro k hk
    exact huniqOT (s.mark k) (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)

end GrekosTypicalOrder
