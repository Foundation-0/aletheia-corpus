module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

private theorem card_siegelIndex_eq (g : ℕ) : Fintype.card (SiegelIndex g) = g * (g + 1) / 2 := by
  have hrow : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (SiegelIndex g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [hrow]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem aeval_eq_eval_complex {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem eval_aeval_complex {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem continuous_evalPair {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2 := by
  simp only [evalPair, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem isPreconnected_offDisc {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : GraphData ι d} (hmc : MonicCoverConnected)
    (h𝒢 : 𝒢.IsPresentation P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.coords x) 𝒢.disc ≠ 0}) := by
  obtain ⟨hmon, hirr, hD, -, -, hroot, hnum, hlift, hsep⟩ := h𝒢
  have hC := (hmc d 𝒢.eqn 𝒢.disc hmon hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => evalPair (𝒢.numer i) p.1 p.2 / eval p.1 𝒢.disc
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
      ψ (𝒢.coords x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change evalPair (𝒢.numer i) (𝒢.coords x) (eval x 𝒢.sep) / eval (𝒢.coords x) 𝒢.disc = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.disc ≠ 0 ∧ evalPair 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.coords x) 𝒢.disc ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.coords x, eval x 𝒢.sep), ⟨hs, hroot x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (continuous_evalPair _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem subset_of_relClopen {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (hne : (W ∩ K).Nonempty) : W ⊆ K := by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  let S : Set W := {y | (y : X) ∈ K}
  have hS : IsClopen S := by
    constructor
    · have hSc : S = Subtype.val ⁻¹' closure K := by
        ext y
        exact ⟨fun hy => subset_closure hy, fun hy => hclosed ⟨y.2, hy⟩⟩
      rw [hSc]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨O, hO, hOK⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => hOK ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := hne
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem thetaBicone_subset_zeroLocus (g M : ℕ) :
    thetaBicone g M ⊆ zeroLocus ℂ (thetaBiconeIdeal g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_zero_chiProduct {g M : ℕ} {T : Finset (Characteristic g M)}
    (hT : IsQuarterTransversal M T) : eval 0 (chiProduct T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [chiProduct, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem presentation_dim_le {g M d : ℕ} (htr : ThetaBiconeTrdegBound)
    {h : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ}
    {𝒢 : GraphData (Characteristic g M ⊕ Characteristic g M) d}
    (h𝒢 : 𝒢.IsPresentation (thetaBiconeIdeal g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := htr g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem fderiv_chart_eq_sum {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : Characteristic g M) {L : (SiegelIndex g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => thetaConstant M (siegelChart τ t) c) L 0)
    (v : SiegelIndex g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * thetaConstantDeriv M τ c p) := by
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hline : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * thetaConstantDeriv M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : SiegelIndex g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : SiegelIndex g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => thetaConstant M (siegelChart τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : SiegelIndex g → ℂ)) =
        fun z => thetaConstant M (τ + z • siegelDirection p) c := by
      funext z
      simp only [Function.comp, siegelChart]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [thetaConstantDeriv, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : SiegelIndex g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, hline]

private theorem clm_eq_sum_single {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem bicone_nhds_subset {g M d : ℕ} (hsm : ThetaConstantSmooth)
    (hsmF : ThetaFunctionSmooth) (himm : ImmersionOpenIntoGraph)
    {h : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ}
    {𝒢 : GraphData (Characteristic g M ⊕ Characteristic g M) d}
    (h𝒢 : 𝒢.IsPresentation (thetaBiconeIdeal g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (hfirst : ∀ y : Characteristic g M ⊕ Characteristic g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (hsecond : ∀ y : Characteristic g M ⊕ Characteristic g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (hjac : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0)
    (hzjac : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → Characteristic g M, zJacobian M τ z I ≠ 0)
    {x : Characteristic g M ⊕ Characteristic g M → ℂ} (hxK : x ∈ thetaBicone g M)
    (hxD : eval (𝒢.coords x) 𝒢.disc ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (thetaBiconeIdeal g M) ∩ O ⊆ thetaBicone g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have hxZ := thetaBicone_subset_zeroLocus g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ hxZ hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact hfirst _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact hsecond _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := hsm g M τ hτ
  obtain ⟨ε₂, hε₂, comp_eq_chart, hsmoothF⟩ := hsmF g M τ hτ
  obtain ⟨f, hf⟩ := hjac τ hτ
  obtain ⟨K, hK⟩ := hzjac τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : Characteristic g M → (SiegelIndex g → ℂ) → ℂ :=
    fun c t => thetaConstant M (siegelChart τ t) c
  let F : Characteristic g M → (SiegelIndex g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => thetaFunction M (siegelChart τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ)) →
      Characteristic g M ⊕ Characteristic g M → ℂ := fun w =>
    Sum.elim (w.1.1 • thetaVector M (siegelChart τ w.2.1))
      (w.1.2 • fun c => thetaFunction M (siegelChart τ w.2.1) w.2.2 c)
  have hchart0 : siegelChart τ 0 = τ := by simp [siegelChart]
  have hΦ0 : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • thetaVector M τ) (r • fun c => thetaFunction M τ z₁ c) := by
    simp only [Φ, hchart0]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hdiffF : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((hsmoothF c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have hZ : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => thetaFunction M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have hin : HasFDerivAt (fun w : Fin g → ℂ => ((0 : SiegelIndex g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (SiegelIndex g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (hdiffF c).comp z₁ hin
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : SiegelIndex g → ℂ), w)) =
        fun w => thetaFunction M τ w c := by
      funext w
      simp [F, hchart0]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using clm_eq_sum_single
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (SiegelIndex g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have hΦd : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have hpR : HasFDerivAt (fun w : (ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SiegelIndex g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact hpR.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ))) (hdiffF c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [hΦd.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ hv
    have hrow : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun hv (Sum.inl c)
    have hrow₂ : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun hv (Sum.inr c)
    let a : Option (SiegelIndex g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (SiegelIndex g) =>
        t.elim (thetaConstant M τ (f b)) fun p => thetaConstantDeriv M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have hθ0 : θ (f b) 0 = thetaConstant M τ (f b) := by simp [θ, hchart0]
      rw [Pi.zero_apply, ← hrow (f b), fderiv_chart_eq_sum (f b) (hdiff (f b)), hθ0, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have hv0 : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst hv0
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (thetaFunction M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => thetaFunction M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = thetaFunction M τ z₁ (K e) := by simp [F, hchart0]
      rw [Pi.zero_apply, ← hrow₂ (K e), hZ, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have hb0 := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun hb0 none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun hb0 (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((hsmoothF c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : SiegelIndex g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (thetaBiconeIdeal g M) := fun w hw =>
    thetaBicone_subset_zeroLocus g M ⟨siegelChart τ w.2.1,
      comp_eq_chart _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((SiegelIndex g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      card_siegelIndex_eq, Fintype.card_fin]
    omega
  obtain ⟨O, hO, hOsub⟩ := himm _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [hΦ0]; exact hxD)
  refine ⟨O, hΦ0 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hOsub hy
  exact ⟨siegelChart τ w.2.1,
    comp_eq_chart _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem thetaBiconeImageOf_holds : ThetaBiconeImageOf := by
  intro hprime htr hjac hzjac hsm hsmF hclosed hgraph hdense hmc himm g
  obtain ⟨M₁, hM₁, hjacM⟩ := hjac g
  obtain ⟨M₂, hM₂, hzjacM⟩ := hzjac g
  obtain ⟨M₃, hM₃, hclM⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) hM₃,
    fun M hM hdvd x hx hχ hsec => ?_⟩
  have hdvd₁ : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have hdvd₂ : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have hdvd₃ : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, hTx⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := hsec
  have hP := hprime g M
  have heval : ∀ y : Characteristic g M ⊕ Characteristic g M → ℂ,
      eval y (rename Sum.inl (chiProduct T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (chiProduct T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have hhP : rename Sum.inl (chiProduct T) * X (Sum.inr c₀) ∉ thetaBiconeIdeal g M :=
    fun hmem => mul_ne_zero hTx hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := hgraph _ (thetaBiconeIdeal g M) hP _ hhP
  have hfirst : ∀ y : Characteristic g M ⊕ Characteristic g M → ℂ,
      eval y (rename Sum.inl (chiProduct T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, eval_zero_chiProduct hT, zero_mul]
  have hsecond : ∀ y : Characteristic g M ⊕ Characteristic g M → ℂ,
      eval y (rename Sum.inl (chiProduct T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have hWK : zeroLocus ℂ (thetaBiconeIdeal g M) ∩ {y | eval (𝒢.coords y) 𝒢.disc ≠ 0} ⊆
      thetaBicone g M := by
    refine subset_of_relClopen (isPreconnected_offDisc hmc h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, hyD⟩, hyK⟩
      obtain ⟨O, hO, hOK⟩ := bicone_nhds_subset hsm hsmF himm h𝒢 (presentation_dim_le htr h𝒢)
        hfirst hsecond (hjacM M hM hdvd₁) (hzjacM M hM hdvd₂) hyK hyD
      exact ⟨O, hO, fun z hz => hOK ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨hyZ, hyD⟩, hycl⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y hyZ hyD).1
      rw [heval] at hyh
      exact hclM M hM hdvd₃ y hycl ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have hne : aeval 𝒢.coord 𝒢.disc ∉ thetaBiconeIdeal g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [thetaBiconeIdeal, mem_vanishingIdeal_iff, not_forall] at hne
      obtain ⟨y, hyK, hy⟩ := hne
      refine ⟨y, ⟨thetaBicone_subset_zeroLocus g M hyK, ?_⟩, hyK⟩
      intro h0
      apply hy
      rw [aeval_eq_eval_complex, eval_aeval_complex]
      exact h0
  exact hclM M hM hdvd₃ x (closure_mono hWK (hdense _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, hTx⟩
    ⟨c₀, hc₀⟩

end AbcNumberFields.ThetaHeights
