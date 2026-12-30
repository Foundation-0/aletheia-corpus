import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.StatementNamedBounds

namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem machineQOf (h1 : RuleWordBounds) (h2 : PlaceDepthBound) (h3 : ScaleParameterPos) (h4 : LengthToDimensionTransfer) (h5 : PlaceSumBound)
    (h6 : RuleErrorBound) (h7 : SizesBeforePrime) (h8 : SizesAtPrime) : AbcNumberFields.E.MachineQOf := by
  intro FD FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have hk4 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hsε, hsN, hsN1, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, hkm, hAm, hmN⟩ := h7 T.k (FD (20 * T.k ^ 4)) (2 * T.k * FD (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hsN1
  intro J hJ M hM hMJ
  have hJ1 : ((FP (2 * T.k * FD (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJ
  have hJ0 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have hMm : AbcNumberFields.lp M ≤ ((2 * T.k * FD (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hJ0)
  obtain ⟨q, hq, hqM, hq2, hy⟩ := hP T s (2 * T.k * FD (20 * T.k ^ 4)) hT hτ hkm hAm hsε hsN hmN J hJ1 M hM hMm
  have hJpos : 0 < J := h3 q J hq hJ0 hq2
  refine ⟨q, hq, hqM, hq2, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hpqM, hEx, hU, hmσ, hσp, hR⟩ := hy y e hV
  obtain ⟨hkN, hN3, hkp, hFσ⟩ :=
    h8 T.k (FD (20 * T.k ^ 4)) (2 * T.k * FD (20 * T.k ^ 4)) p s.N σ hk rfl hsN1 hsN hmσ hσp
  refine ⟨p, hp, s.N * σ, hpqM, hkp, hkN, hN3, fun y' hy' => ?_⟩
  obtain ⟨hl0, hdic⟩ := hs p W ζ σ E y' hEx hU hFσ hσp
  have hRF := hR y' hy'
  have hdp := h2 T _ J q y e hT hJpos hV
  intro r hr
  obtain ⟨hS, hK, hKsz, hγ0, hγk, hlen, hpl⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ∧ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1' := hdp r hr f hf
    have h2' := hpl f hf
    refine ⟨mul_nonneg h1'.1 h2'.1, ?_⟩
    have := mul_le_mul h1'.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0, hC⟩ := h5 r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have herr := h6 T.k (FD (20 * T.k ^ 4)) (2 * T.k * FD (20 * T.k ^ 4)) _ r.γ _ hk rfl hl0 hC0 hC hγ0 hγk
  have hbaseLengthPos : 0 < G.relLengthModPrime s ζ E σ := by
    by_contra h
    push_neg at h
    have : (FD (20 * T.k ^ 4) : ℝ) * G.relLengthModPrime s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hSsz : wordSize₂ r.S = 1 := rfl
  have ht := h4 r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g)
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' f.P))
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => AbcNumberFields.dr p T.dep (s.N * σ) y' r.S f.P)
    (fun f => AbcNumberFields.dr p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (r.K T.o)))
    (AbcNumberFields.dr p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relLengthModPrime s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * FD (20 * T.k ^ 4) : ℕ) : ℝ)) hbaseLengthPos (by positivity) (fun f hf => (hc f hf).1)
    (hdic _ _ hS hK (by rw [hSsz]; omega))
    (fun f hf => ⟨hdic _ _ hS (hpl f hf).2.2.1 (by have := (hpl f hf).2.2.2.1; rw [hSsz]; omega),
      hdic _ _ hS (hpl f hf).2.2.2.2 (by rw [hSsz]; show 1 + 1 ≤ _; omega)⟩)
    (hRF r hr)
  exact ht.trans (add_le_add le_rfl herr)

end AbcNumberFields.E.MachineQ
