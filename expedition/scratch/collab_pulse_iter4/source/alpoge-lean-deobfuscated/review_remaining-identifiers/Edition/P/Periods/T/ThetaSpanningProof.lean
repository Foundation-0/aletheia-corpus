/- Reading edition
Computes translation of theta functions by lattice kernel elements up to an exponential
factor and proves that admissible functions lie in the span of theta translates.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.Periods.G.GaloisTransportOfLatticeThetaValues

namespace PeriodLatticeRealization

open Transcendence.K

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : ThetaCoverData g k C Γ}

theorem ThetaCoverData.translate_theta_by_kernel {l : V (Fin g)} (hl : X.map l = 0) (t : V (Fin g)) :
    translateWitt 1 (16 • l) (translateWitt 1 t (thetaChar X.Ω)) = ex (2 * sym ((16 : ℝ) • t) l) • translateWitt 1 t (thetaChar X.Ω) := by
  conv_rhs => rw [← (ThetaCoverData.is_lattice_theta_char (X := X)).2 l hl]
  rw [translate_translate2, translate_translate2, add_comm, PiIExponential.sym_antisymm _ t, sym_nsmul_right, PiIExponential.sym_smul_left, smul_smul, ← PiIExponential.ex_add]
  congr 2
  push_cast
  ring

theorem lattice_theta_spanning : LatticeThetaSpanning := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (LayeredIndex (Fin g) (16 * k))) : ∀ c : _ → ℂ, F = ∑ b, c b • translateWitt 1 (point2 b) (thetaChar X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 b)) → F ∈ Submodule.span ℂ (Set.range X.val_translate) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ : ∃ l, X.map l = 0 ∧ 1 - ex (2 * sym ((16 : ℝ) • point2 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl => (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (sym ((16 : ℝ) • point2 a) l : ℂ) = _ * (n : ℂ) by linear_combination hn)
      refine ih (fun b => (1 - ex (2 * sym ((16 : ℝ) • point2 a) l))⁻¹ * (c b *
        (ex (2 * sym ((16 : ℝ) • point2 b) l) - ex (2 * sym ((16 : ℝ) • point2 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, PiIExponential.translate_finset_sum]
        simp only [PiIExponential.translate_smul, ThetaCoverData.translate_theta_by_kernel hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (ex (2 * sym ((16 : ℝ) • point2 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.siegelProof.span_bounded_elements_eq_top (m := 16 * k) ⟨8 * k, by ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.isSection2.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end PeriodLatticeRealization
