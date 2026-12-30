import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.WittPointRules.TemplateRules
import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.WittPointRules.FrobeniusTwist
import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.WittPointRules.PlaceDepth
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.RealArithmetic
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.Transfer

namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcNumberFields.E AbcNumberFields.E.MachineQ
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem machineOf : MachineOf := by
  intro D P hD hP F _ _ T J hWF hplace hτ hJ
  have hk : 1 ≤ T.k := hWF.card.2.2
  have hk4 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, hsε, hsN, hsN1, hs⟩ := hD T.dep T.n k' hWF.ne hWF.dep
    (by have := hWF.card.1; omega) (by have := hWF.card.2.1; omega)
  obtain ⟨-, hkm, hAm, hmN⟩ := sizes_before_prime T.k (D k') m s.A s.N hk rfl hsA hsN hsN1
  have hH : Hyp T s m := ⟨hWF, hτ, hkm, hAm, hsε, hsN, hmN⟩
  intro M hM hMJ
  have hJ0 : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((logNorm_nonneg M).trans hMJ) (by exact_mod_cast hk)
  have hMm : logNorm M ≤ (m : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hJ0)
  obtain ⟨q, hq, hq2, hy⟩ := hP F T s m J hH hplace hJ M hM hMm
  have hJpos : 0 < J := scale_parameter_pos q J hq hJ0 hq2
  refine ⟨q, hq, hq2, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, hτM, hCont, hU, hFr, hmσ, hσp,
    hR⟩ := hy y e hV
  obtain ⟨hkN, hN3, hkp, hDσ⟩ := sizes_at_prime T.k (D k') m p s.N σ hk rfl hsN1 hsN hmσ hσp
  refine ⟨p, hp, frobTwist p T.n τ, s.N * σ, hpq, isUnit_frobTwist hτM, hkp, hkN, hN3,
    fun y' hy' => ?_⟩
  have hYq : ∀ v l', (q : Witt p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    natCast_pow_mul_frobenius_iterate_eq (hWF.dep l').1 (hWF.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have hY0 : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYq T.o l'
    rw [hV.zero, hV.small T.o hWF.zero] at h
    simpa using h
  have hdepth := depth_mem_Icc hτ hJpos hV
  have hRules := rulesFor_wordValue L hH hdepth ξ Z w σ _ hY0 (hR _ hYq)
  obtain ⟨hl0, hdic⟩ := hs p W ζ ξ σ l Z w y' hCont hU hFr hDσ hσp
  have hbaseLengthPos : 0 < baseLength ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hl0) (Nat.cast_nonneg _)
  have hatom : ∀ a : Letter T.ι T.V, wordSize₂ (LatticeWord.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, hKsz, hγ0, hγk, hlen, hpl⟩ := RulesAtPrimeProofs.rule_word_bounds T hWF k' (by omega) r hr
  have hSsz : wordSize₂ r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧
      logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨hd0, hd1⟩ := hdepth r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hpl f hf
    have hk3 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg hd0 hg0,
      ((mul_le_mul hd1 hgk hg0 zero_le_one).trans_eq (one_mul _)).trans hk3⟩
  obtain ⟨hC0, hC⟩ := place_sum_bound r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have herr := rule_error_bound T.k (D k') m _ r.γ _ hk rfl hl0 hC0 hC hγ0 hγk
  have ht := RulesAtPrimeProofs.length_dimension_transfer r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => ValLat.rel (wordValue ξ Z w σ s _ r.S) (wordValue ξ Z w σ s _ f.P))
    (fun f => ValLat.rel (wordValue ξ Z w σ s _ r.S)
      (wordValue ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => relDim p T.dep (s.N * σ) y' r.S f.P)
    (fun f => relDim p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValLat.rel (wordValue ξ Z w σ s _ r.S) (wordValue ξ Z w σ s _ (r.K T.o)))
    (relDim p T.dep (s.N * σ) y' r.S (r.K T.o)) (baseLength ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) hbaseLengthPos (by positivity) (fun f hf => (hc f hf).1)
    (hdic _ _ hS hK (by rw [hSsz]; omega))
    (fun f hf => by
      obtain ⟨-, -, hPok, hPsz, hTok⟩ := hpl f hf
      exact ⟨hdic _ _ hS hPok (by rw [hSsz]; omega),
        hdic _ _ hS hTok (by rw [hSsz, hatom]; omega)⟩)
    (hRules r hr)
  exact ht.trans (add_le_add le_rfl herr)

end AbcNumberFields.DegreeFree
