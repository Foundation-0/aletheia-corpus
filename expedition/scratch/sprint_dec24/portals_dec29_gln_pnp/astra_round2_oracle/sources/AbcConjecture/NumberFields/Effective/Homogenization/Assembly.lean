import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

theorem homogAt (hS : HShape) (hP : HomogenisedDatumHypotheses) (hVa : HVa) (hVb : HVb) (hK : HKill) (FQ : ℕ → ℕ)
    (hQ : CalcQWith FQ) : CalcWith (hgF FQ) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M hJ hz hρ hu hM hMJ
  obtain ⟨hι', hκ', hφ', hn', hs', hkk, hk1⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : BlockC.CalcHyp s k (hgF FQ k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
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
  obtain ⟨hτ', hpl, hM0, hMl⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (hgF FQ k) J z ρ u g τ γ M hJpos hH hM hMJ
  obtain ⟨q, hq, hqM, hq2, hall⟩ := hQ (Tw' ι φ s) (Rl' κ φ s) φ n s (kH k) hι' hκ' hφ' hn hn' hs'
    (scH k * J) (pl' s) (fun j f => eval z (u j f)) g (tau' n k τ u) (gam' k γ) (M' s z u M) hJ0 hτ' hpl hM0 hMl
  obtain ⟨hrel, hplv⟩ := hVb ι κ φ n s k hι hκ hφ hn hnk hs (hgF FQ k) (FQ (kH k)) J z ρ u g τ γ q hJ' hQc hH hq hq2
  obtain ⟨p, hp, hpqM, hkp, hkill⟩ := hall (y' n k q J z u) (e' n k q J τ z u) (rho' n k τ ρ u)
    (hVa ι κ φ n s k hι hκ hφ hn hnk hs (hgF FQ k) (FQ (kH k)) J z ρ u g τ γ q hJ' hQc hH hq hq2) hrel hplv
  refine ⟨p, hp, fun hd => hpqM (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans hkk hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (hgF FQ k) J z ρ u g τ γ q hJpos hH p
    (fun h => hpqM (Dvd.dvd.mul_right h _)) hkill

theorem homog_of (hS : HShape) (hP : HomogenisedDatumHypotheses) (hVa : HVa) (hVb : HVb) (hK : HKill) : AbcNumberFields.E.Homog :=
  fun FQ hQ => homogAt hS hP hVa hVb hK FQ hQ

theorem homog_of_leaves (hS : HShape) (hP : HomogenisedDatumHypotheses) (hVa : HVa) (hVb : HVb) (hKc : HKc) (hKe : HKe) (hKs : HKs) :
    AbcNumberFields.E.Homog :=
  homog_of hS hP hVa hVb (hKs hKc hKe)

theorem homog_of_laws (hS : HShape) (hP : HomogenisedDatumHypotheses) (hVa : HVa) (hVb : HVb) (h1 : HomLaws) (h2 : PhiLaws)
    (h3 : RelTransfer) (h4 : PlaceTransfer) (h5 : OneDecomp) (hBC : BarCoeff) (hCN : ClaimNum) (hC : ClaimOf)
    (hKe : HKe) (hKs : HKs) : AbcNumberFields.E.Homog :=
  homog_of_leaves hS hP hVa hVb (hC h1 h2 h3 h4 h5 hBC hCN) hKe hKs

theorem homog_of_all (hS : HShape) (hP : HomogenisedDatumHypotheses) (hVa : HVa) (hVb : HVb) (h1 : HomLaws) (h2 : PhiLaws) (hB : InverseSeriesLaws)
    (hW : WittMulBihomogeneous) (hRP : RelPhi) (hRH : RelHomog) (hRT : RelTransferOf) (hBC : BarCoeff) (hPT : PlaceTransferOf)
    (h5 : OneDecomp) (hCN : ClaimNum) (hC : ClaimOf) (hKe : HKe) (hKs : HKs) : AbcNumberFields.E.Homog :=
  homog_of_leaves hS hP hVa hVb
    (hC h1 h2 (hRT h1 h2 hB hW hRP hRH) (hPT h1 h2 hBC) h5 hBC hCN) hKe hKs

end AbcNumberFields.E.Homog
