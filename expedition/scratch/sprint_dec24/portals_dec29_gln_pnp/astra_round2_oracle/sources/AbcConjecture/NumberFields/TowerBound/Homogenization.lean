import AbcConjecture.NumberFields.TowerBound.Statements
import AbcConjecture.NumberFields.Effective.Homogenization.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.Tower
open E AbcFoundations MvPolynomial
open E.Homog

theorem card_homog_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (Tw' ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (Rl' κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ kH k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h28 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have haa : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hak2 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hsφ : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hk8 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [kH, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem hKill : HKill :=
  kill_transfer (claimOf homLaws phiLaws (relTransferOf homLaws phiLaws bLaws wMulBihom relPhi relHomog)
    (placeTransfer_of_laws homLaws phiLaws barCoeff) oneDecomp barCoeff claimNum) hKe

theorem homogOf : HomogOf := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show Calc ι κ φ n s k (hgF (F (6 * a ^ 2)) k) (hgF (F (6 * a ^ 2)) k)
  set FQ : ℕ → ℕ := F (6 * a ^ 2)
  have hιk := hι.trans hak
  have hκk := hκ.trans hak
  have hφk := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', hak'⟩ := card_homog_le (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, hkk, hk1⟩ := hShape ι κ φ n s k hιk hκk hφk hn hnk hsk
  intro J z ρ u g τ γ M hJ hz hρ hu hM hMJ
  have hH : BlockC.CalcHyp s k (hgF FQ k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k hk1; omega)
  have hQc : FQ (kH k) + 1 ≤ hgF FQ k := by
    unfold hgF kH
    calc FQ (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (FQ (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (FQ (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (FQ (kH k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := hJ
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hQc) hJ
  have hJ0 : ((FQ (kH k) : ℕ) : ℝ) ≤ scH k * J := by
    have h1 : ((FQ (kH k) : ℕ) : ℝ) ≤ (hgF FQ k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans hQc
    have h2 : (1 : ℝ) ≤ scH k := by exact_mod_cast (show 1 ≤ scH k by unfold scH; omega)
    exact h1.trans (hJ.trans (le_mul_of_one_le_left hJpos.le h2))
  obtain ⟨hτ', hpl, hM0, hMl⟩ :=
    hPre ι κ φ n s k hιk hκk hφk hn hnk hsk (hgF FQ k) J z ρ u g τ γ M hJpos hH hM hMJ
  obtain ⟨q, hq, hqM, hq2, hall⟩ := hF (Tw' ι φ s) (Rl' κ φ s) φ n s (6 * a ^ 2) (kH k) hι' hκ' hφ' hn hn' hs'
    hak' (scH k * J) (pl' s) (fun j f => eval z (u j f)) g (tau' n k τ u) (gam' k γ) (M' s z u M) hJ0 hτ' hpl hM0 hMl
  obtain ⟨hrel, hplv⟩ := relations_slow_and_vanish ι κ φ n s k hιk hκk hφk hn hnk hsk (hgF FQ k) (FQ (kH k)) J z ρ
    u g τ γ q hJ' hQc hH hq hq2
  obtain ⟨p, hp, hpqM, hkp, hkill⟩ := hall (y' n k q J z u) (e' n k q J τ z u) (rho' n k τ ρ u)
    (hVa ι κ φ n s k hιk hκk hφk hn hnk hsk (hgF FQ k) (FQ (kH k)) J z ρ u g τ γ q hJ' hQc hH hq hq2) hrel hplv
  refine ⟨p, hp, fun hd => hpqM (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans hkk hkp, ?_⟩
  exact hKill ι κ φ n s k hιk hκk hφk hn hnk hsk (hgF FQ k) J z ρ u g τ γ q hJpos hH p
    (fun h => hpqM (Dvd.dvd.mul_right h _)) hkill

end AbcNumberFields.Tower
