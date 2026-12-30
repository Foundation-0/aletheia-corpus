import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.WittPointRules.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Correspondence
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.SlopeStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open AbcFoundations AbcFoundations.Heights NumberField AbcNumberFields.E AbcNumberFields.E.MachineQ
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem machineBelow (slopeLawsAt : SlopeLaws) {n a : ℕ} (hna : n ≤ a) :
    MachineBelow (slopeExp n) n a (machineFactor n a) := by
  rintro F _ _ T J hWF h1 hτ rfl hι hJ
  have hk : 1 ≤ T.k := hWF.card.2.2
  have hk4 : T.k + 1 ≤ 20 * T.k ^ 4 := (sizes_before_prime T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hsε, hsN, hsN1, hs⟩ := dictionary_of_card_le T.dep T.n a (20 * T.k ^ 4) hWF.ne hWF.dep hι hna (by omega)
  obtain ⟨-, hkm, hAm, hmN⟩ :=
    sizes_before_prime T.k (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hsN1
  have hH : Hyp T s (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) := ⟨hWF, hτ, hkm, hAm, hsε, hsN, hmN⟩
  intro M hM hMJ
  have hJ0 : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have hk0 : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg hk0 h
    linarith [logNorm_nonneg M]
  have hMm : logNorm M ≤ ((2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hJ0)
  obtain ⟨q, hq, hq2, hy⟩ := slopeLawsAt F T s (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) J hH h1 hJ M hM hMm
  have hJpos : 0 < J := scale_parameter_pos q J hq hJ0 hq2
  refine ⟨q, hq, hq2, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, hτM, hCont, hU, hFr, hmσ, hσp, hR⟩ :=
    hy y e hV
  obtain ⟨hkN, hN3, hkp, hFσ⟩ :=
    sizes_at_prime T.k (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hsN1 hsN hmσ hσp
  refine ⟨p, hp, frobTwist p T.n τ, s.N * σ, hpq, isUnit_frobTwist hτM, hkp, hkN, hN3, fun y' hy' => ?_⟩
  have hYq : ∀ v l', (q : Witt p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => natCast_pow_mul_frobenius_iterate_eq (hWF.dep l').1 (hWF.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have hY0 : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYq T.o l'
    rw [hV.zero, hV.small T.o hWF.zero] at h
    simpa using h
  have hRules := rulesFor_wordValue L hH (depth_mem_Icc hτ hJpos hV) ξ Z w σ _ hY0 (hR _ hYq)
  obtain ⟨hl0, hdic⟩ := hs p W ζ ξ σ l Z w y' hCont hU hFr hFσ hσp
  intro r hr
  obtain ⟨hS, hK, hKsz, hγ0, hγk, hlen, hpl⟩ := RulesAtPrimeProofs.rule_word_bounds T hWF (20 * T.k ^ 4) (by omega) r hr
  have hdp := depth_mem_Icc hτ hJpos hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧ logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1' := hdp f hf
    have h2' := hpl f hf
    refine ⟨mul_nonneg h1'.1 h2'.1, ?_⟩
    have := mul_le_mul h1'.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0, hC⟩ := place_sum_bound r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have herr := rule_error_bound T.k (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hl0 hC0 hC hγ0 hγk
  have hbaseLengthPos : 0 < baseLength ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4) : ℝ) * baseLength ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hSsz : wordSize₂ r.S = 1 := rfl
  have ht := RulesAtPrimeProofs.length_dimension_transfer r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => ValLat.rel (wordValue ξ Z w σ s _ r.S) (wordValue ξ Z w σ s _ f.P))
    (fun f => ValLat.rel (wordValue ξ Z w σ s _ r.S) (wordValue ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => relDim p T.dep (s.N * σ) y' r.S f.P)
    (fun f => relDim p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValLat.rel (wordValue ξ Z w σ s _ r.S) (wordValue ξ Z w σ s _ (r.K T.o)))
    (relDim p T.dep (s.N * σ) y' r.S (r.K T.o)) (baseLength ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hbaseLengthPos (by positivity) (fun f hf => (hc f hf).1)
    (hdic _ _ hS hK (by rw [hSsz]; omega))
    (fun f hf => ⟨hdic _ _ hS (hpl f hf).2.2.1 (by have := (hpl f hf).2.2.2.1; rw [hSsz]; omega),
      hdic _ _ hS (hpl f hf).2.2.2.2 (by rw [hSsz]; show 1 + 1 ≤ _; omega)⟩)
    (hRules r hr)
  exact ht.trans (add_le_add le_rfl herr)

end AbcNumberFields.DegreeFree.Two
