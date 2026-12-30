module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Statement

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology SiegelRelations

private theorem siegel_subset_siegelDomain {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} ⊆ siegelDomain g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem siegel_diagonal_I (g : ℕ) :
    Siegel (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem aeval_subtype_apply (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem mem_siegelRelations_iff (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ siegelRelations F ↔ ∀ τ, Siegel τ → aeval (fun s => F s τ) P = 0 := by
  unfold siegelRelations
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [aeval_subtype_apply] at this
  · intro h
    funext τ
    rw [aeval_subtype_apply]
    exact h τ.1 τ.2

private theorem aeval_regular (hSHP : SiegelHolomorphicPolynomial)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g))
    (P : MvPolynomial σ ℚ) :
    SiegelHolomorphic (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (siegelDomain g) := by
  simpa only [aeval_map_algebraMap] using hSHP g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem mem_siegelRelations_of_eventually (hSHP : SiegelHolomorphicPolynomial)
    (hSI : SiegelIdentity) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : Siegel τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ siegelRelations F :=
  (mem_siegelRelations_iff F P).2 (hSI g _ (aeval_regular hSHP hF P).1 τ₀ hτ₀ h)

private theorem exists_ne_zero_of_not_mem (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ siegelRelations F) :
    ∃ τ, Siegel τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((mem_siegelRelations_iff F P).2 h)

private theorem eventually_ne_zero (hSHP : SiegelHolomorphicPolynomial)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : Siegel τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((aeval_regular hSHP hF P).2.mono siegel_subset_siegelDomain) τ₀ hτ₀) h

private theorem siegelRelations_isPrime (hSHP : SiegelHolomorphicPolynomial)
    (hSI : SiegelIdentity) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g)) :
    (siegelRelations F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ siegelRelations F := htop ▸ Submodule.mem_top
    have := (mem_siegelRelations_iff F 1).1 h1 _ (siegel_diagonal_I g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, hτ₀, hQ₀⟩ := exists_ne_zero_of_not_mem F hQ
    refine hP (mem_siegelRelations_of_eventually hSHP hSI hF P hτ₀ ?_)
    filter_upwards [eventually_ne_zero hSHP hF Q hτ₀ hQ₀, self_mem_nhdsWithin] with τ hτ hτS
    have := (mem_siegelRelations_iff F (P * Q)).1 hPQ τ hτS
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem mem_closure_ne_zero (hSHP : SiegelHolomorphicPolynomial)
    (hSI : SiegelIdentity) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ siegelRelations F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : Siegel τ) :
    τ ∈ closure {τ' | Siegel τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra hcl
  rw [mem_closure_iff_nhds] at hcl
  push Not at hcl
  obtain ⟨t, ht, hempty⟩ := hcl
  refine hQ (mem_siegelRelations_of_eventually hSHP hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | Siegel τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem exists_continuous_of_isIntegral [Finite σ] (hIFE : IntegralFractionExtends)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g))
    (hprime : (siegelRelations F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ siegelRelations F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ siegelRelations F)
      (algebraMap (MvPolynomial σ ℚ ⧸ siegelRelations F)
          (FractionRing (MvPolynomial σ ℚ ⧸ siegelRelations F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ siegelRelations F)
          (FractionRing (MvPolynomial σ ℚ ⧸ siegelRelations F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧ ∀ τ, Siegel τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := siegelRelations F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, hpm, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨pL, hmap, -, hmon⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) hpm
  have hpL : pL.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← hmap, Polynomial.eval₂_map] at hp
    exact hp
  have hker : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have hQK : φ Q ≠ 0 := fun h => hQ (hker Q h)
  have hrel : (pL.scaleRoots Q).eval P ∈ I := by
    apply hker
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) hQK, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have hroot : ∀ τ, Siegel τ → aeval (fun s => F s τ) Q ≠ 0 →
      pL.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ hQτ
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((pL.scaleRoots Q).eval P) = 0 := (mem_siegelRelations_iff F _).1 hrel τ hτ
    have hψQ : ψ Q ≠ 0 := hQτ
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) hψQ,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hψQ)
  obtain ⟨τ₀, hτ₀, hQ₀⟩ := exists_ne_zero_of_not_mem F hQ
  obtain ⟨v, hv, hvQ⟩ := hIFE g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (pL.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (hmon.map _) ⟨τ₀, hτ₀, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ hQτ => by
      rw [aeval_map_algebraMap] at hQτ
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert hroot τ hτ hQτ using 2
      ext <;> simp)
  refine ⟨v, hv, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using hvQ τ hτ

private theorem weightedHomogeneousComponent_monomial_eq {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem weight_mapDomain {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem rename_map_weightedHomogeneousComponent {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [weightedHomogeneousComponent_monomial_eq, h, weight_mapDomain, hw', rename_monomial,
        map_monomial]
    · simp [weightedHomogeneousComponent_monomial_eq, h, weight_mapDomain, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem thetaFrameValue_elim (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : Characteristic g M ⊕ (Frame g M ⊕ Empty)) :
    thetaFrameValue M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      thetaGenerators M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem thetaFrameWeight_elim (s : Characteristic g M ⊕ (Frame g M ⊕ Empty)) :
    thetaFrameWeight g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      thetaWeights g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem weightedHomogeneousComponent_mem (hWS : WeightSplitting) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ SiegelRelations.thetaRelations M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (thetaWeights g M (Empty.elim : Empty → ℕ)) m P ∈
      SiegelRelations.thetaRelations M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have hval : ∀ τ (G : MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (thetaFrameValue M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => thetaGenerators M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show thetaFrameValue M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (thetaFrameValue_elim τ)]
  have hP' := (mem_siegelRelations_iff _ P).1 hP
  refine (mem_siegelRelations_iff _ _).2 fun τ hτ => ?_
  rw [← hval, rename_map_weightedHomogeneousComponent _ _ _ thetaFrameWeight_elim]
  exact hWS g M hg h2 hM _ (fun τ' hτ' => by rw [hval]; exact hP' τ' hτ') m τ hτ

private theorem thetaGenerators_regular (hGR : GeneratorsRegular)
    (s : Characteristic g M ⊕ (Frame g M ⊕ Empty)) :
    SiegelHolomorphic (thetaGenerators M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (thetaGenerators M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (siegelDomain g) := by
  rcases s with c | f | e
  · exact (hGR g M).1 c
  · exact (hGR g M).2 f
  · exact e.elim

private theorem frame_integral {f : Frame g M}
    {q : Polynomial (MvPolynomial (Characteristic g M) ℚ)}
    (hq : ∀ τ, Siegel τ →
      (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      SiegelRelations.thetaRelations M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (mem_siegelRelations_iff _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => thetaGenerators M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [thetaGenerators]
  · simp [thetaGenerators]

public theorem thetaAnalyticFramesOf_holds : ThetaAnalyticFramesOf := by
  intro hFJ hWS hSI hGR hSHP hIFE g hg
  obtain ⟨M₀, hM₀, hFJg⟩ := hFJ g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have hdvd₀ : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have hdvd₂ : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := thetaGenerators_regular (g := g) (M := M) hGR
  have hprime := siegelRelations_isPrime hSHP hSI hF
  refine ⟨hprime, fun P hP m => weightedHomogeneousComponent_mem hWS (by omega) hdvd₂ hM P hP m,
    ?_, fun s => (hF s).2.mono siegel_subset_siegelDomain,
    fun Q hQ τ hτ => mem_closure_ne_zero hSHP hSI hF Q hQ τ hτ,
    fun P Q hQ hint => exists_continuous_of_isIntegral hIFE hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := hFJg M hM hdvd₀ f
    exact ⟨q, hqm, frame_integral hq⟩
  · exact e.elim

end AbcNumberFields.ThetaHeights
