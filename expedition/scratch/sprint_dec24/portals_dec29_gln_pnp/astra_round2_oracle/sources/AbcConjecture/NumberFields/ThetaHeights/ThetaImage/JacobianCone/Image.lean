module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.JacobianCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem card_siegelIndex_eq (g : ℕ) : Fintype.card (SiegelIndex g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem siegelChart_zero (τ : Matrix (Fin g) (Fin g) ℂ) : siegelChart τ 0 = τ := by
  simp [siegelChart]

private theorem continuous_evalPair {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2 := by
  simp only [evalPair, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem nonempty_of_isTransversal {M : ℕ} {T : Finset (Characteristic g M)}
    (hT : IsQuarterTransversal M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem jacobianCone_subset_zeroLocus (g M : ℕ) :
    jacobianCone g M ⊆ zeroLocus ℂ (jacobianConeIdeal g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem aeval_eq_eval_complex {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem eval_aeval_coord {ι : Type} {d : ℕ} (𝒢 : GraphData ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.coords x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def jacobianConeChart (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (SiegelIndex g → ℂ)) : Characteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * thetaConstant M (siegelChart τ w.2) c)
    (fun f => w.1 ^ frameDegree g * frameJacobian M (siegelChart τ w.2) f)

private theorem fderiv_single {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : Characteristic g M}
    {L : (SiegelIndex g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => thetaConstant M (siegelChart τ t) c) L 0) (p : SiegelIndex g) :
    L (Pi.single p 1) = 2 * Real.pi * I * thetaConstantDeriv M τ c p := by
  have hline : (fun t : ℂ => thetaConstant M (τ + t • siegelDirection p) c) =
      (fun t => thetaConstant M (siegelChart τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ) := by
    funext t
    simp [siegelChart, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : SiegelIndex g → ℂ)
  have h2 : HasFDerivAt (fun t => thetaConstant M (siegelChart τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← hline] at hd
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [thetaConstantDeriv, hd.deriv, mul_div_cancel₀ _ h2pi]

private theorem fderiv_apply_eq_sum {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : Characteristic g M}
    (hθ : DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0)
    (v : SiegelIndex g → ℂ) :
    fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * thetaConstantDeriv M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← fderiv_single hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem injective_fderiv_jacobianConeChart {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : frameJacobian M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (jacobianConeChart M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (jacobianConeChart M τ) (s, 0)) := by
  set L := fderiv ℂ (jacobianConeChart M τ) (s, 0)
  have hcomp : ∀ (c : Characteristic g M) (u : ℂ × (SiegelIndex g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * thetaConstantDeriv M τ c p) +
        thetaConstant M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (SiegelIndex g → ℂ) =>
        w.1 * thetaConstant M (siegelChart τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (SiegelIndex g → ℂ) =>
        thetaConstant M (siegelChart τ w.2) c)
        ((fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (SiegelIndex g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (SiegelIndex g → ℂ) → SiegelIndex g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (SiegelIndex g → ℂ)) (s, 0) := hasFDerivAt_snd
        have hθ' : HasFDerivAt (fun t => thetaConstant M (siegelChart τ t) c)
            (fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (SiegelIndex g → ℂ))) := (hθ c).hasFDerivAt
        exact hθ'.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (SiegelIndex g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, siegelChart_zero] at h3
    rw [h3, fderiv_apply_eq_sum (hθ c)]
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (SiegelIndex g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have hdet : (Matrix.of fun a t : Option (SiegelIndex g) =>
      t.elim (thetaConstant M τ (f a)) fun p => thetaConstantDeriv M τ (f a) p).det ≠ 0 := hf
  have hAw : (Matrix.of fun a t : Option (SiegelIndex g) =>
      t.elim (thetaConstant M τ (f a)) fun p => thetaConstantDeriv M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, thetaConstantDeriv M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * thetaConstantDeriv M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hdet hAw
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs h2pi)

private theorem exists_nhds_subset_jacobianCone {M : ℕ}
    (hFJ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0)
    (hθ : ThetaConstantSmooth) (hW : FrameJacobianSmooth) (hImm : ImmersionOpenIntoGraph)
    {T : Finset (Characteristic g M)} (hT : IsQuarterTransversal M T) {d : ℕ}
    (𝒢 : GraphData (Characteristic g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsPresentation (jacobianConeIdeal g M) (rename Sum.inl (chiProduct T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : Characteristic g M ⊕ Frame g M → ℂ}
    (hy : y ∈ jacobianCone g M) (hD : eval (𝒢.coords y) 𝒢.disc ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (jacobianConeIdeal g M) ∩ O ⊆ jacobianCone g M := by
  have hy0 := jacobianCone_subset_zeroLocus g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := nonempty_of_isTransversal hT
    apply hh
    rw [eval_rename, chiProduct, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := hFJ τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (SiegelIndex g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (SiegelIndex g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : SiegelIndex g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : SiegelIndex g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, jacobianConeChart M τ w ∈ jacobianCone g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (jacobianConeChart M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : SiegelIndex g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (jacobianConeChart M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have hval : jacobianConeChart M τ (s, 0) = Sum.elim (fun c => s * thetaConstant M τ c)
      (fun f => s ^ frameDegree g * frameJacobian M τ f) := by
    simp only [jacobianConeChart, siegelChart_zero]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (SiegelIndex g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_siegelIndex_eq]
    omega
  obtain ⟨O, hO, hOsub⟩ := hImm _ _ _ d 𝒢 h𝒢 (ℂ × (SiegelIndex g → ℂ)) hdim
    (jacobianConeChart M τ) V (s, 0) hV hw₀ hsmooth
    (injective_fderiv_jacobianConeChart hs hf hθ₀ hΦ)
    (fun w hw => jacobianCone_subset_zeroLocus g M (hcone w hw)) (by rwa [hval])
  rw [hval] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := hOsub hz
  rw [← hwz]
  exact hcone w hw

private theorem dim_le_of_isPresentation (hTrdeg : JacobianConeTrdegBound) {M : ℕ}
    {h : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : GraphData (Characteristic g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsPresentation (jacobianConeIdeal g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hRP⟩ := hTrdeg g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hRP

private theorem offDisc_subset_jacobianCone {M : ℕ}
    (hFJ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0)
    (hTrdeg : JacobianConeTrdegBound) (hθ : ThetaConstantSmooth) (hW : FrameJacobianSmooth)
    (hCl : ∀ x ∈ closure (jacobianCone g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) → x ∈ jacobianCone g M)
    (hConn : MonicCoverConnected) (hImm : ImmersionOpenIntoGraph)
    {T : Finset (Characteristic g M)} (hT : IsQuarterTransversal M T) {d : ℕ}
    (𝒢 : GraphData (Characteristic g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsPresentation (jacobianConeIdeal g M) (rename Sum.inl (chiProduct T))) :
    zeroLocus ℂ (jacobianConeIdeal g M) ∩ {y | eval (𝒢.coords y) 𝒢.disc ≠ 0} ⊆
      jacobianCone g M := by
  have hd := dim_le_of_isPresentation hTrdeg 𝒢 h𝒢
  obtain ⟨hmon, hirr, hD0, hind, -, hFeq, hnum, hsurj, hsep⟩ := id h𝒢
  set Cov := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.disc ≠ 0 ∧ evalPair 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected Cov := hConn d 𝒢.eqn 𝒢.disc hmon hirr hD0 hsep
  have : ConnectedSpace Cov := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → Characteristic g M ⊕ Frame g M → ℂ :=
    fun p i => evalPair (𝒢.numer i) p.1 p.2 / eval p.1 𝒢.disc
  have hinv : ∀ y ∈ zeroLocus ℂ (jacobianConeIdeal g M), eval (𝒢.coords y) 𝒢.disc ≠ 0 →
      inv (𝒢.coords y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change evalPair (𝒢.numer i) (𝒢.coords y) (eval y 𝒢.sep) / eval (𝒢.coords y) 𝒢.disc = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ Cov, inv p ∈ zeroLocus ℂ (jacobianConeIdeal g M) ∧
      𝒢.coords (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : Cov => inv p.1 :=
    continuous_pi fun i => ((continuous_evalPair _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set Cov := {p | inv p.1 ∈ jacobianCone g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (jacobianCone g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact hCl _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, hOsub⟩ := exists_nhds_subset_jacobianCone hFJ hθ hW hImm hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact hOsub ⟨(hcov q.1 q.2).1, hq⟩
  have hne : S.Nonempty := by
    have hnot := hind 𝒢.disc hD0
    simp only [jacobianConeIdeal, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, hzD⟩ := hnot
    rw [aeval_eq_eval_complex, eval_aeval_coord] at hzD
    have hz0 := jacobianCone_subset_zeroLocus g M hz
    refine ⟨⟨(𝒢.coords z, eval z 𝒢.sep), hzD, hFeq z hz0⟩, ?_⟩
    change inv (𝒢.coords z, eval z 𝒢.sep) ∈ jacobianCone g M
    rw [hinv z hz0 hzD]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  rintro y ⟨hy, hyD⟩
  have hmem : (⟨(𝒢.coords y, eval y 𝒢.sep), hyD, hFeq y hy⟩ : Cov) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.coords y, eval y 𝒢.sep) ∈ jacobianCone g M at hmem
  rwa [hinv y hy hyD] at hmem

theorem jacobianConeImageOf_holds : JacobianConeImageOf := by
  intro hDegreeOnePlacePrimes hTrdeg hFJN hθ hW hClosed hGraph hDens hConn hImm g
  obtain ⟨M₁, hM₁, hFJ⟩ := hFJN g
  obtain ⟨M₂, hM₂, hCl⟩ := hClosed g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdiv x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hCl' := hCl M hM (dvd_trans (dvd_mul_left _ _) hdiv)
  refine hCl' x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (chiProduct T) ∉ jacobianConeIdeal g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [aeval_eq_eval_complex, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := hGraph _ _ (hDegreeOnePlacePrimes g M) _ hh
  exact closure_mono (offDisc_subset_jacobianCone
    (hFJ M hM (dvd_trans (dvd_mul_right _ _) hdiv)) hTrdeg hθ hW hCl' hConn hImm hT 𝒢 h𝒢)
    (hDens _ _ _ d 𝒢 (hDegreeOnePlacePrimes g M) h𝒢 hx)

end AbcNumberFields.ThetaHeights
