import Conjectures.GrekosTypicalOrder.AddMarkK
import Conjectures.GrekosTypicalOrder.GapChoices
import Conjectures.GrekosTypicalOrder.ChangeModulusInfK
import Conjectures.GrekosTypicalOrder.TagBridgeK

/-!
# The call of the change of modulus at the gap (richness for all coprime moduli)

From `InvK N 1 s` and a mark index `i` we produce `O, T, c` and the new modulus `q` (a power of a
fresh prime above everything seen so far), as in `pairs.md`.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

/-- A tail element in each class modulo `k` (any `k` coprime to `D`). -/
theorem tail_repK {V : Set ℕ} {D m d lo k L : ℕ} {Ex : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hm : 0 < m) (hmD : m ∣ D) (hk : 0 < k) (hkD : Nat.Coprime k D)
    (hR : RichI V (Architecture.okK D m d) lo Ex f) (hf1 : ∀ s, L ≤ s → 1 ≤ f k s)
    (x : ℕ) : ∃ v ∈ V, v ≡ x [MOD k] := by
  have hcop : Nat.Coprime m k := (Nat.Coprime.coprime_dvd_right hmD hkD).symm
  obtain ⟨s0, hs0m, hs0p⟩ := Nat.chineseRemainder hcop (2 * d) (2 * x)
  set T0 := L + lo + 4 * k ^ 4 + 2 + Ex.sup id + 1 with hT0
  set s := s0 + m * k * T0 with hs
  have hge : T0 ≤ s := by
    have : T0 ≤ m * k * T0 := Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hk)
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
  have hsp : s ≡ 2 * x [MOD k] := by
    have h1 : s ≡ s0 [MOD k] := by
      unfold Nat.ModEq
      rw [hs, mul_comm m k, mul_assoc, Nat.add_mul_mod_self_left]
    exact h1.trans hs0p
  have hxk : x % k + x % k ≡ 2 * x [MOD k] := by
    rw [two_mul]; exact (Nat.mod_modEq x k).add (Nat.mod_modEq x k)
  have h := hR k (x % k) (Nat.mod_lt _ hk) (x % k) (Nat.mod_lt _ hk) s (by omega) hnEx
    ⟨hk, hkD, hsm, by have : 4 * k ^ 4 ≤ 4 * k ^ 4 := le_rfl; omega⟩ (hsp.trans hxk.symm)
  have hpos : 0 < PairCntS V k (x % k) (x % k) s := lt_of_lt_of_le (hf1 s (by omega)) h
  unfold PairCntS PairCnt at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
  simp only [mem_filter, mem_tr] at hu
  exact ⟨u, hu.1.2, hu.2.1.trans (Nat.mod_modEq x k)⟩

theorem gap_cmK (N : ℕ) {s : Architecture.StageData} (hs : Architecture.InvK N 1 s) {i : ℕ}
    (hi : i < s.cnt) :
    ∃ (D m q lo c : ℕ) (Ex A O : Finset ℕ) (T : Set ℕ) (f' : ℕ → ℕ → ℕ),
      0 < m ∧ m ∣ D ∧ 8 * (s.cnt + 1) < m ∧ 8 * (s.cnt + 1 + 2) < q ∧ Nat.Coprime q D ∧
      Nat.Coprime q 6 ∧ 6 ≤ lo ∧ (∀ z ∈ Ex, z < lo) ∧
      (∀ a ∈ A, a < m) ∧ m < 2 * A.card ∧
      s.E ⊆ O ∧ (O : Set ℕ) ⊆ (s.E : Set ℕ) ∪ s.tail ∧ (∀ r, ∃ o ∈ O, o ≡ r [MOD q]) ∧
      (∀ o ∈ O, o ≡ s.mark i [MOD q] → o = s.mark i) ∧
      (∀ t ∈ T, t ≡ c [MOD q] ∧ s.M < t ∧ t ∉ O) ∧
      (∀ k < s.cnt, ¬ s.mark k ≡ c [MOD q] ∧ ¬ c + s.mark i ≡ 2 * s.mark k [MOD q]) ∧
      (∀ k < s.cnt, UniqueAt ((O : Set ℕ) ∪ T) (s.mark k)) ∧
      (∀ g, N ≤ g → g ∈ 3 • ((O : Set ℕ) ∪ T)) ∧
      RichI T (Architecture.okK (D * q) q c) lo Ex f' ∧ (∀ k, 0 < k → Superlog (f' k)) := by
  obtain ⟨D, m, d, lo0, f, Ex, hm, hD0, hmD, hmc, hEM, hmE, hEcl, hCd, hVt, huniq, hcov,
    hRich, hSL⟩ := hs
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
  -- the prime `p`
  obtain ⟨p, hpge, hppr⟩ := Nat.exists_infinite_primes (s.M + D + 8 * (s.cnt + 3) + m + 2)
  have hp0 : 0 < p := by omega
  have hpD : Nat.Coprime p D := by
    rw [Nat.Prime.coprime_iff_not_dvd hppr]
    intro h
    have := Nat.le_of_dvd hD0 h
    omega
  obtain ⟨c, hc, Ap, hApl, hApc, _, hAp⟩ := exists_c_Ap (C := C) (Al := range p)
    (b := s.mark i) (p := p) (by omega) (by
      intro x hx hxA
      exact absurd (mem_range.2 hx) hxA)
  obtain ⟨A, hAl, hAc, hA⟩ := exists_A_mod (C := C) (m := m) (d := d) (by omega)
  obtain ⟨L1, hL1⟩ := hSL p hp0 1
  set lo1 := max (max (max lo0 L1) (max (4 * p ^ 4 + 2) 6)) (Ex.sup id + 1) with hlo1
  have hlo01 : lo0 ≤ lo1 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlop : 4 * p ^ 4 + 2 ≤ lo1 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hf1 : ∀ s', lo1 ≤ s' → 1 ≤ f p s' := by
    intro s' hs'
    have := hL1 s' (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hs'))
    have h1 : 1 ≤ (Nat.log 2 s' + 1) ^ 1 := by simp
    omega
  have hRich1 : RichI s.tail (Architecture.okK D m d) lo1 Ex f :=
    hRich.mono Set.Subset.rfl (fun _ _ _ _ h => h) hlo01 Finset.Subset.rfl (fun _ _ => le_rfl)
  -- the prime power `q`
  set J0 := lo1 + s.M with hJ0
  set q := p ^ (J0 + 1) with hq
  have hq0 : 0 < q := pow_pos hp0 _
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hqD : Nat.Coprime q D := Nat.Coprime.pow_left _ hpD
  have hqJ : J0 < q := by
    have h1 : J0 + 1 < 2 ^ (J0 + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (J0 + 1) ≤ p ^ (J0 + 1) := Nat.pow_le_pow_left (by omega) _
    omega
  obtain ⟨L2, hL2⟩ := hSL q hq0 1
  have hf2 : ∀ s', L2 ≤ s' → 1 ≤ f q s' := by
    intro s' hs'
    have := hL2 s' hs'
    have h1 : 1 ≤ (Nat.log 2 s' + 1) ^ 1 := by simp
    omega
  have hrepx : ∀ x, ∃ v, v ∈ s.tail ∧ v ≡ x [MOD q] := fun x =>
    tail_repK hm hmD hq0 hqD hRich1 hf2 x
  choose rep hrep using hrepx
  set R := (range q).sup rep with hR
  obtain ⟨P, hEP, hPEV, hPsmall, hPcl, hPm, hPalone⟩ := exists_P2 (E := s.E) (V := s.tail)
    (Em := s.M) (J0 := J0) (q := q) (b := s.mark i) (R := R) hq0 (hmE i hi) hEM
    (by
      intro o ho hob
      have hbM := hEM _ (hmE i hi)
      have hoM : o ≤ J0 := by
        rcases ho with ho | ⟨_, ho⟩
        · have := hEM o ho; omega
        · exact ho
      have h1 : o % q = s.mark i % q := hob
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact h1)
    (by
      intro r
      right
      exact ⟨rep (r % q), (hrep _).1, (hrep _).2.trans (Nat.mod_modEq r q),
        Finset.le_sup (f := rep) (mem_range.2 (Nat.mod_lt _ hq0))⟩)
  set Pm := max (max s.M J0) R with hPmdef
  set c0 := 2 * P.card + (Dset C P).card with hc0
  set Δ := 2 * (Dset C P).card with hΔ
  obtain ⟨T1, hT1⟩ := superlog_dominates (hSL p hp0) c0 Δ
  set K0 := max (lo1 + s.M) (T1 + s.M) with hK0def
  set JT := K0 + 2 * Pm + 1 with hJTdef
  have hqm0 : 0 < q * m := Nat.mul_pos hq0 hm
  have hwin := superlog_window JT (q * m) hqm0
  obtain ⟨T2, hT2⟩ := superlog_dominates hwin c0 Δ
  set LT := max (max lo1 T2) (4 * m ^ 4 + 2) with hLTdef
  set J1 := max K0 (LT + Pm) with hJ1
  have hm1 : 1 < m := by omega
  have hp1 : 1 < p := by omega
  obtain ⟨O, T, hEO, hOEV, hOb, hOcl, hOalone, hTp, hmarks, huniqOT, hcovOT, hRT⟩ :=
    change_of_modulus_infK (M := s.M) (N := N) (lo := lo1) (E := s.E) (C := C) (P := P)
      (Ex := Ex) (V := s.tail) (f := f) (D := D) (m := m) (d := d) (p := p) (q := q) (c := c)
      (b := s.mark i) (Ap := Ap) (A := A) (JT := JT) (Pm := Pm) (J1 := J1) (LT := LT) (K0 := K0)
      hm1 hmD hp1 hpD hqD hpq hq0 hCE hbC hEM (fun v hv => (hVt v hv).2) hEcl
      (by intro x hx; obtain ⟨k, hk, rfl⟩ := hmC x hx; exact hCd k hk)
      (by intro x hx; obtain ⟨k, hk, rfl⟩ := hmC x hx; exact huniq k hk) hcov hRich1
      (fun z hz hlz => absurd (le_trans (le_max_right _ _) hlz) (by
        have := Finset.le_sup (f := id) hz
        simp only [id] at this
        omega)) hEP hPEV hPsmall hPcl hPm hPalone
      (fun x hx => (hc x hx).1) (fun x hx => (hc x hx).2)
      hApl hApc hAp hAl hAc hA
      (by omega) hlop (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _)) (by omega)
      (by omega) (by omega) hf1
      (fun s' hs' => hT1 s' (by omega))
      (fun s' hs' => hT2 s' (le_trans (le_trans (le_max_right lo1 T2) (le_max_left _ (4 * m ^ 4 + 2))) hs'))
  have hbr := richI_tag_to_plainK (D := D) (m := m) (q := q) (c := c) (lo := lo1) (A := A)
    (Ex := Ex) hm hmD hAl hAc hRT
  have hsl : ∀ k, 0 < k → Superlog (fun s' => if 4 * (m * k) ^ 4 + 2 ≤ s' then
      (((((s' + 1) / 2 - JT) / (q * (m * k))) - 2 * P.card - (Dset C P).card) /
        Gf (2 * (Dset C P).card) s') else 0) := by
    intro k hk
    have hB : 0 < q * (m * k) := Nat.mul_pos hq0 (Nat.mul_pos hm hk)
    have h := superlog_thin (superlog_window JT (q * (m * k)) hB) c0 0 Δ
    have e : (fun s' => (((((s' + 1) / 2 - JT) / (q * (m * k))) - 2 * P.card - (Dset C P).card) /
        Gf (2 * (Dset C P).card) s')) = fun s' => ((((s' + 1) / 2 - JT) / (q * (m * k))) - c0) /
        Gf Δ s' - 0 := by
      funext s'
      simp only [hc0, hΔ, Nat.sub_sub, Nat.sub_zero]
    rw [← e] at h
    exact superlog_ite h _
  have hpq' : p ≤ q := Nat.le_of_dvd hq0 hpq
  have hq6 : Nat.Coprime q 6 := by
    have h6 : Nat.Coprime p 6 := by
      rw [Nat.Prime.coprime_iff_not_dvd hppr]
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    exact Nat.Coprime.pow_left _ h6
  have hlo6' : 6 ≤ lo1 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hExlo : ∀ z ∈ Ex, z < lo1 := by
    intro z hz
    have := Finset.le_sup (f := id) hz
    simp only [id] at this
    have h2 : Ex.sup id + 1 ≤ lo1 := le_max_right _ _
    omega
  refine ⟨D, m, q, lo1, c, Ex, A, O, T, _, hm, hmD, hmc, by omega, hqD, hq6, hlo6', hExlo, hAl, hAc,
    hEO, hOEV, hOcl, hOalone, ?_, ?_, ?_, hcovOT, hbr, hsl⟩
  · intro t ht
    obtain ⟨h1, h2, h3, _⟩ := hTp t ht
    exact ⟨h1, lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) h2, h3⟩
  · intro k hk
    exact hmarks (s.mark k) (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)
  · intro k hk
    exact huniqOT (s.mark k) (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)

end GrekosTypicalOrder
