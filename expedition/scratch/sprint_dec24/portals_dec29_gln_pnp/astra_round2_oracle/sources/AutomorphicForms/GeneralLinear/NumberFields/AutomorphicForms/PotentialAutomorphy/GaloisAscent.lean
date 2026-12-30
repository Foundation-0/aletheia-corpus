import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.LanglandsGroupStatements.Uniq

theorem Rise.orth {K : Type} [Field K] [NumberField K] {e : Pl K → ℂ} (he : Chr e) (fr : Free e) : Orth fun j : ℕ => e ^ j := by
  have X := allFieldsUnramifiedCharacterRules_holds K
  have w1 : IsWeaklyAutomorphic (ch fun _ : Pl K => (1 : ℂ)) := ((was K).cuspCondition₂ ∅ _ ⟨X.one, fun v _ z hz => by simp [Multiset.mem_singleton.1 hz]⟩).1
  have t : ∀ j : ℕ, tr (tw (ch fun _ : Pl K => (1 : ℂ)) (e ^ j)) = e ^ j := fun j => funext fun v => by simp [tr, tw, ch]
  refine ⟨⟨1, fun j => .of_forall fun v => (X.norm _ (X.pow e j he) v).le⟩, fun i => ?_⟩
  simpa only [t] using (waP K _ _ (((was K).tw ∅ _ _ (X.pow e i he)).1 w1) w1).2.2 e he fr

theorem s_rise : St_rise := by
  intro cone ir R P hQ K _ _ _ α hα
  have W := was K
  have X := allFieldsUnramifiedCharacterRules_holds K
  obtain ⟨⟨χ, hχ⟩, hres, -⟩ := chi K
  obtain ⟨Λ⟩ := P.level K
  have iα : In α := ⟨(spl K _ Λ α hα).1, fun e he => hQ _ (P.induce K _ (P.twist K α e hα he))⟩
  have bα := (auxiliary_assembly_step_holds K).tm α iα.1
  have g1 : ∀ v : Pl K, Hk.gal (1 : Gal(K/ℚ)) v = v := fun v => HeightOneSpectrum.ext (one_smul _ _)
  have c1 : Chr χ := by simpa only [g1] using (hχ 1).1
  have n0 : ∀ v, χ v ≠ 0 := fun v h => by simpa [h] using X.norm χ c1 v
  obtain ⟨c, wc, hc⟩ := cone K _ (Finset.univ.erase (1 : Gal(K/ℚ))) (tr α) (fun σ v => tr α (Hk.gal σ v))
    (fun σ j => (fun v => χ (Hk.gal σ v) / χ v) ^ j) (fun j => sX α (χ ^ j)) bα
    (fun σ hσ => ⟨bα.imp fun _ h _ => h _, Rise.orth (X.mul _ _ (hχ σ).1 (X.inv χ c1)) ((hχ σ).2 (Finset.ne_of_mem_erase hσ))⟩)
    fun j => ⟨(W.tw ∅ _ _ (X.inv _ (X.pow _ j c1))).1 ((ir K).up _ (iα.2 _ (X.pow _ j c1))), by
      filter_upwards [hres] with v hv
      have h1 : tr (res K (inductionToRat (tw α (χ ^ j)))) v = ∑ σ : Gal(K/ℚ), tr (tw α (χ ^ j)) (Hk.gal σ v) := by
        unfold tr
        rw [hv]
        exact map_sum Multiset.sumAddMonoidHom _ _
      simp only [sX, Pi.add_apply, Finset.sum_apply, tr_tw, h1, Finset.sum_mul, Pi.inv_apply, Pi.pow_apply, Pi.mul_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), g1, mul_inv_cancel_right₀ (pow_ne_zero j (n0 v))]
      refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
      rw [mul_assoc, ← div_eq_mul_inv, ← div_pow, mul_comm]⟩
  exact W.congr _ _ wc (uqA K α c iα ⟨W.tm c wc, fun e he => (ir K).down _ ((W.tw ∅ c e he).1 wc)⟩ hc).symm

end GeneralLinearForms.Descent
