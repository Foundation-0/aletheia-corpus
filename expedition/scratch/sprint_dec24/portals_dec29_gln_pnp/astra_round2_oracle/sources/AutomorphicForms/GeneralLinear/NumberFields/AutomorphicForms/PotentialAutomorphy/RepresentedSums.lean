import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.LanglandsGroupStatements.Pair

namespace Part
variable {K : Type} [Field K] [NumberField K] {α β δ c : Sys K} {S : Finset (Pl K)}

theorem bt (h : IsWeaklyAutomorphic α) : Bd (tr α) := (auxiliary_assembly_step_holds K).tm α ((was K).tm α h)

theorem ta (h : α =ᶠ[cofinite] β + δ) : tr α =ᶠ[cofinite] tr β + tr δ := h.mono fun v hv => by
  simp only [tr, hv, Pi.add_apply, Multiset.sum_add]

theorem zero (w : IsWeaklyAutomorphic δ) (h : HasMeanInnerProduct (tr δ) (tr δ) 0) : δ =ᶠ[cofinite] 0 :=
  (waP K _ _ w ⟨∅, 0, by simp, by simp⟩).2.1 (by rw [Close, show tr (0 : Sys K) = 0 from rfl, sub_zero]; exact h)

theorem ne (hc : IsUnimodularCuspidalOff S c) : ¬ c =ᶠ[cofinite] 0 := fun h =>
  one_ne_zero (unique ((was K).cuspCondition₂ S c hc).2 (hasDirichletMean_zero_of_eventually_zero (h.mono fun v hv => by simp [tr, hv])))

theorem two (wβ : IsWeaklyAutomorphic β) (wδ : IsWeaklyAutomorphic δ) (e : α =ᶠ[cofinite] β + δ) (h : HasMeanInnerProduct (tr α) (tr α) 1) : β =ᶠ[cofinite] 0 ∨ δ =ᶠ[cofinite] 0 := by
  have M := auxiliary_assembly_step_holds K
  have bβ := bt wβ
  have bδ := bt wδ
  have bα := bt ((wβ.add wδ).congr e.symm)
  obtain ⟨n1, h1⟩ := (waP K _ _ wβ wβ).1
  obtain ⟨n2, h2⟩ := (waP K _ _ wβ wδ).1
  obtain ⟨n3, h3⟩ := (waP K _ _ wδ wβ).1
  obtain ⟨n4, h4⟩ := (waP K _ _ wδ wδ).1
  have s := unique (congr M bα bα (ta e) (ta e) h) (add_l M bβ bδ (bd_add bβ bδ) (add_r M bβ bβ bδ h1 h2) (add_r M bδ bβ bδ h3 h4))
  have s' : 1 = n1 + n2 + (n3 + n4) := by exact_mod_cast s
  obtain rfl | rfl : n1 = 0 ∨ n4 = 0 := by omega
  exacts [.inl (zero wβ (by simpa using h1)), .inr (zero wδ (by simpa using h4))]

end Part
open GeneralLinearForms.Descent.Part

theorem s_part : St_part := by
  intro R P
  have A : ∀ (K : Type) [Field K] [NumberField K], (∀ α, R K α → IsWeaklyAutomorphic α) → ∀ S c, IsUnimodularCuspidalOff S c →
      Simple (R K) c ∧ ∀ α δ, R K α → IsWeaklyAutomorphic δ → α =ᶠ[cofinite] c + δ → R K c := by
    intro K _ _ ds S c hc
    have M := auxiliary_assembly_step_holds K
    have cc := ((was K).cuspCondition₂ S c hc).2
    have bc := bt hc.wa
    refine ⟨fun β γ hβ hγ h => ?_, fun α δ hα wδ e => ?_⟩
    · rcases two (ds β hβ) (ds γ hγ) (h.mono fun v hv => hv.2.2) cc with z | z
      all_goals obtain ⟨v, -, a, a'⟩ := ((degs K).inf.and_eventually (h.and z)).exists
      exacts [a.1 a', a.2.1 a']
    obtain ⟨Λ⟩ := P.level K
    obtain ⟨-, r, ρ, hρ, s⟩ := spl K _ Λ α hα
    have wρ := fun t => ds _ (hρ t).1
    obtain ⟨t, ht⟩ : ∃ t, ¬ HasMeanInnerProduct (tr c) (tr (ρ t)) 0 := by
      by_contra! h
      have x := sum_r M Finset.univ (fun t => tr (ρ t)) (fun _ => 0) bc fun t _ => ⟨bt (wρ t), h t⟩
      obtain ⟨n, hn⟩ := (waP K _ _ hc.wa wδ).1
      have y := unique (congr M bc (bd_sum _ _ fun t _ => bt (wρ t)) .rfl (s.symm.trans (ta e)) x) (add_r M bc bc (bt wδ) cc hn)
      rw [Finset.sum_const_zero] at y
      have : 0 = 1 + n := by exact_mod_cast y
      omega
    obtain ⟨δ', w', e'⟩ := mem K S c _ hc (wρ t) ht
    refine P.congr K _ _ (hρ t).1 ?_
    filter_upwards [e', (two hc.wa w' e' (hρ t).2).resolve_left (ne hc)] with v h1 h2
    rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]
  refine ⟨A, fun ir ds K _ _ hK S c hc => ?_⟩
  have I := ir K
  have M := auxiliary_assembly_step_holds ℚ
  have wr := I.up c hc.wa
  have wα : IsWeaklyAutomorphic (IR K c) := I.down _ wr
  have rα : R ℚ (IR K c) := by
    obtain ⟨T, r, b, hb, e⟩ := wr.fam
    exact P.induce K _ (P.congr K _ _ (P.sum K r b fun i => hK T _ (hb i)) ((ev_notMem T).mono fun v hv => by rw [e v hv, Finset.sum_apply]))
  have nz : ¬ HasMeanInnerProduct (tr c) (tr (IR K c)) 0 := fun h => by
    have z : HasMeanInnerProduct (tr (IR K c)) (tr (IR K c)) 0 := by
      refine M.zero _ fun ε hε => ⟨_, _, bd_smul (Module.finrank ℚ K : ℂ) (bounded_mul_conj (bt hc.wa) (bt wα)), .of_forall fun v => ?_, M.mul _ _ _ h, by simpa using hε.le⟩
      obtain ⟨m, hm, -, e⟩ := I.pow v 1
      have e1 : tr (IR K c) v = m * tr c v := by simpa [FunctorialLifts₂.ps, tr] using e c
      have e2 : ((Module.finrank ℚ K : ℂ) • fun v => tr c v * conj (tr (IR K c) v)) v = ((Module.finrank ℚ K * (m * ‖tr c v‖ ^ 2) : ℝ) : ℂ) := by
        simp only [Pi.smul_apply, smul_eq_mul, e1, map_mul, map_natCast]
        push_cast
        rw [← mul_conj']
        ring
      rw [e2, ofReal_re, norm_mul, RCLike.norm_conj, e1, norm_mul, Complex.norm_natCast]
      have : (m : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hm
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ m * ‖tr c v‖ ^ 2)
      linarith
    refine ne hc ((zero wα z).mono fun v hv => ?_)
    obtain ⟨m, -, m0, e⟩ := I.pow v 0
    simpa [FunctorialLifts₂.ps, hv, (m0 rfl).ne'] using e c
  obtain ⟨δ, w, e⟩ := mem ℚ S c _ hc wα nz
  exact (A ℚ ds S c hc).2 _ δ rα w e

end GeneralLinearForms.Descent
