module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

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

private theorem thetaCone_subset_zeroLocus (g M : ℕ) :
    thetaCone g M ⊆ zeroLocus ℂ (thetaConeIdeal g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_zero_chiProduct {g M : ℕ} {T : Finset (Characteristic g M)}
    (hT : IsQuarterTransversal M T) : eval 0 (chiProduct T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [chiProduct, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem presentation_dim_le {g M d : ℕ} (htr : ThetaConeTrdegBound)
    {h : MvPolynomial (Characteristic g M) ℂ} {𝒢 : GraphData (Characteristic g M) d}
    (h𝒢 : 𝒢.IsPresentation (thetaConeIdeal g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := htr g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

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

private theorem cone_nhds_subset {g M d : ℕ} (hsm : ThetaConstantSmooth)
    (himm : ImmersionOpenIntoGraph) {h : MvPolynomial (Characteristic g M) ℂ}
    {𝒢 : GraphData (Characteristic g M) d} (h𝒢 : 𝒢.IsPresentation (thetaConeIdeal g M) h)
    (hd : d ≤ g * (g + 1) / 2 + 1) (h0 : eval 0 h = 0)
    (hjac : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0)
    {x : Characteristic g M → ℂ} (hxK : x ∈ thetaCone g M)
    (hxD : eval (𝒢.coords x) 𝒢.disc ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (thetaConeIdeal g M) ∩ O ⊆ thetaCone g M := by
  obtain ⟨τ, hτ, s, rfl⟩ := hxK
  have hxZ := thetaCone_subset_zeroLocus g M ⟨τ, hτ, s, rfl⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact (h𝒢.2.2.2.2.2.2.1 _ hxZ hxD).1 (by rw [zero_smul]; exact h0)
  obtain ⟨ε, hε, comp_eq_chart, hsmooth⟩ := hsm g M τ hτ
  obtain ⟨f, hf⟩ := hjac τ hτ
  let θ : Characteristic g M → (SiegelIndex g → ℂ) → ℂ :=
    fun c t => thetaConstant M (siegelChart τ t) c
  let Φ : ℂ × (SiegelIndex g → ℂ) → Characteristic g M → ℂ := fun w c => w.1 * θ c w.2
  have hchart0 : siegelChart τ 0 = τ := by simp [siegelChart]
  have hΦ : ∀ w, Φ w = w.1 • thetaVector M (siegelChart τ w.2) := fun w => rfl
  have hΦ0 : Φ (s, 0) = s • thetaVector M τ := by rw [hΦ, hchart0]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hline : ∀ c p, fderiv ℂ (θ c) 0 (Pi.single p 1) =
      2 * Real.pi * I * thetaConstantDeriv M τ c p := fun c p => by
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : SiegelIndex g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : SiegelIndex g → ℂ)
    have hc := (hdiff c).comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : (θ c ∘ fun z : ℂ => z • (Pi.single p 1 : SiegelIndex g → ℂ)) =
        fun z => thetaConstant M (τ + z • siegelDirection p) c := by
      funext z
      simp only [Function.comp, θ, siegelChart]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [thetaConstantDeriv, hc.deriv]
    field_simp
  have hD : ∀ c (v : SiegelIndex g → ℂ), fderiv ℂ (θ c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * thetaConstantDeriv M τ c p) := fun c v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (Pi.single p (v p) : SiegelIndex g → ℂ) = v p • Pi.single p 1 by
      ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, hline]
  have hΦd : HasFDerivAt Φ (ContinuousLinearMap.pi fun c =>
      s • (fderiv ℂ (θ c) 0).comp (ContinuousLinearMap.snd ℂ ℂ (SiegelIndex g → ℂ)) +
        θ c 0 • ContinuousLinearMap.fst ℂ ℂ (SiegelIndex g → ℂ)) (s, 0) :=
    hasFDerivAt_pi.2 fun c => by
      have h1 : HasFDerivAt (fun w : ℂ × (SiegelIndex g → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (SiegelIndex g → ℂ)) (s, 0) := hasFDerivAt_fst
      have h2 := (hdiff c).comp ((s, 0) : ℂ × (SiegelIndex g → ℂ))
        (hasFDerivAt_snd (𝕜 := ℂ) (p := ((s, 0) : ℂ × (SiegelIndex g → ℂ))))
      exact h1.mul h2
  have hinj : Function.Injective (fderiv ℂ Φ (s, 0)) := by
    rw [hΦd.fderiv, injective_iff_map_eq_zero]
    rintro ⟨μ, v⟩ hv
    have hrow : ∀ c, s * fderiv ℂ (θ c) 0 v + thetaConstant M τ c * μ = 0 := fun c => by
      have := congrFun hv c
      simpa [θ, hchart0] using this
    let u : Option (SiegelIndex g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have hu : (Matrix.of fun a t : Option (SiegelIndex g) =>
        t.elim (thetaConstant M τ (f a)) fun p => thetaConstantDeriv M τ (f a) p) *ᵥ u = 0 := by
      funext a
      rw [Pi.zero_apply, ← hrow (f a), hD, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
        add_comm]
      simp only [of_apply, Option.elim, u]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hf hu
    have hμ : μ = 0 := congrFun hu0 none
    have hv0 : v = 0 := funext fun p => by
      have := congrFun hu0 (some p)
      simpa [u, hs, Real.pi_ne_zero, I_ne_zero] using this
    rw [hμ, hv0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ Metric.ball 0 ε) :=
    contDiffOn_pi.2 fun c => contDiffOn_fst.mul ((hsmooth c).comp contDiffOn_snd fun w hw => hw.2)
  have hmaps : ∀ w ∈ Set.univ ×ˢ Metric.ball (0 : SiegelIndex g → ℂ) ε,
      Φ w ∈ zeroLocus ℂ (thetaConeIdeal g M) := fun w hw =>
    thetaCone_subset_zeroLocus g M
      ⟨siegelChart τ w.2, comp_eq_chart _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩
  have hdim : d ≤ Module.finrank ℂ (ℂ × (SiegelIndex g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_siegelIndex_eq]
    omega
  obtain ⟨O, hO, hOsub⟩ := himm _ _ h d 𝒢 h𝒢 (ℂ × (SiegelIndex g → ℂ)) hdim Φ
    (Set.univ ×ˢ Metric.ball 0 ε) (s, 0) (isOpen_univ.prod Metric.isOpen_ball)
    ⟨trivial, Metric.mem_ball_self hε⟩ hcont hinj hmaps (by rw [hΦ0]; exact hxD)
  refine ⟨O, hΦ0 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hOsub hy
  exact ⟨siegelChart τ w.2, comp_eq_chart _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩

theorem thetaConeImageOf_holds : ThetaConeImageOf := by
  intro hprime htr hjac hsm hclosed hgraph hdense hmc himm g
  obtain ⟨M₁, hM₁, hjacM⟩ := hjac g
  obtain ⟨M₂, hM₂, hclM⟩ := hclosed g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd x hx hχ => ?_⟩
  have hdvd₁ : M₁ ∣ M := dvd_trans (dvd_mul_right _ _) hdvd
  have hdvd₂ : M₂ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, hTx⟩ := hχ
  have hP := hprime g M
  have hhP : chiProduct T ∉ thetaConeIdeal g M := fun hmem => hTx (hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := hgraph _ (thetaConeIdeal g M) hP (chiProduct T) hhP
  have hWK : zeroLocus ℂ (thetaConeIdeal g M) ∩ {y | eval (𝒢.coords y) 𝒢.disc ≠ 0} ⊆
      thetaCone g M := by
    refine subset_of_relClopen (isPreconnected_offDisc hmc h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, hyD⟩, hyK⟩
      obtain ⟨O, hO, hOK⟩ := cone_nhds_subset hsm himm h𝒢 (presentation_dim_le htr h𝒢)
        (eval_zero_chiProduct hT) (hjacM M hM hdvd₁) hyK hyD
      exact ⟨O, hO, fun z hz => hOK ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨hyZ, hyD⟩, hycl⟩
      exact hclM M hM hdvd₂ y hycl ⟨T, hT, (h𝒢.2.2.2.2.2.2.1 y hyZ hyD).1⟩
    · have hne : aeval 𝒢.coord 𝒢.disc ∉ thetaConeIdeal g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [thetaConeIdeal, mem_vanishingIdeal_iff, not_forall] at hne
      obtain ⟨y, hyK, hy⟩ := hne
      refine ⟨y, ⟨thetaCone_subset_zeroLocus g M hyK, ?_⟩, hyK⟩
      intro h0
      apply hy
      rw [aeval_eq_eval_complex, eval_aeval_complex]
      exact h0
  exact hclM M hM hdvd₂ x (closure_mono hWK (hdense _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, hTx⟩

end AbcNumberFields.ThetaHeights
