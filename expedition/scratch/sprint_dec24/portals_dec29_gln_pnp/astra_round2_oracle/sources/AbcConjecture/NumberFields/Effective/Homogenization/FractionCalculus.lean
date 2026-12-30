import AbcConjecture.NumberFields.Effective.Homogenization.StatementFractionCalculus

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial BlockC

theorem calcQOf_of (h1 : C1) (h1e : C1e) (h1f : C1f) (h2 : C2) (h8a : TemplatesWellFormed) (h8f : C8f) (h8s : C8s) (h9 : C9)
    (h10 : RulesAtCongruentValuation) (h10e : LastStageVanishes) (h11 : CountExceedsError) (hT : TemplateWeightLeOne) (hV : FractionValuesAdmissibleOfFit) (hR : RepsOfCongr) : CalcQOf := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hJ hτ hpl hM hMJ
  have hk1 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := h8a ι κ φ n s k hι hκ hφ hn hnk hs
  have hszk : 1 ≤ szC k := le_trans hk1 hk.le
  have hJpos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hszk) hJ
  obtain ⟨x, hA, hG, -⟩ := h8f ι φ s k hι hφ hk1 hs g τ γ (fun j f => lp (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hpl j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJpos.le, by
      rw [div_le_iff₀ hJpos]; linarith [((hpl j hj).1 f).2.2.2]⟩, (hpl j hj).2.2.1, (hpl j hj).2.2.2⟩)
  have hM' : lp M ≤ ((indexedTemplate ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJpos.le)
  have hJ0 : ((F (indexedTemplate ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hJ
    exact_mod_cast (show F (szC k) ≤ cqF F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hszk))
  obtain ⟨q, hq, hqM, hq2, hall⟩ := hF _ (hwf x) (hT ι κ φ n s k x hk1) J hJ0 M hM hM'
  refine ⟨q, hq, hqM, hq2, ?_⟩
  intro y e ρ hye hρ hplw
  obtain ⟨p, hp, N, hpqM, hkp, hkN, hN3, hRul⟩ := hall _ _
    (hV h8s h11 ι κ φ n s k hι hκ hφ hn hnk hs (F (szC k)) J pl w g τ γ M q y e ρ x hJ hτ
      (fun j hj => ⟨(hpl j hj).1, (hpl j hj).2.1⟩) hqM hye (fun i => (hρ i).1) hplw hA)
  refine ⟨p, hp, hpqM, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hpqM (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdiv⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hplw hz
  exact h10e h1 h1e h1f h2 h9 h10 h11 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (yv (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => lp (fractionPointNumerators (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => lp (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdiv c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1) hkp hkN hN3
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hRul _ hrep) hA

end AbcNumberFields.E.Homog
