/- Reading edition
Combines local coordinate inverses, compactness, generic extension of complex points, and
projection changes to construct a finite cover by adapted charts.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Metric Set Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2)

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private def restrictPoint3 {A R : Subalgebra k K} (h : A ≤ R) (φ : ComplexPoint R) : ComplexPoint A :=
  (show R →ₐ[k] ℂ from φ).comp (Subalgebra.inclusion h)

private lemma restrict_point_val3 {A R : Subalgebra k K} (h : A ≤ R) (φ : ComplexPoint R) {s : K} (hs : s ∈ A) :
    (restrictPoint3 h φ).val s = φ.val s := by
  simp only [ComplexPoint.val, dite_eq_left hs, dite_eq_left (h hs)]
  rfl

private lemma val_mul_of_mem3 {R : Subalgebra k K} (φ : ComplexPoint R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  simp only [ComplexPoint.val, dite_eq_left hs, dite_eq_left ht, dite_eq_left (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_one2 {R : Subalgebra k K} (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  simp only [ComplexPoint.val, dite_eq_left R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

end Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n d c : ℕ} {y : Fin (d + 2) → K}

private lemma exists_chart_cover_of_bounded_ratios (connected : PolynomialComplementFacts) (space : CharacterSpaceClosedEmbedding) (inverse : ChartLocalHomeomorph)
    (finite : CompactLocalHomeoCover) (extend : GenericCharacterExtension) (projection : JacobianChartChange) (A : MonomialChartModel k y n)
    (R : Subalgebra k K) (U : BranchedDomain (ComplexPoint R) n) (hCover60 : A.IsAdmissibleAtlas c) (admissibleScale_weightTarget : A.AdmissibleScale R)
    (exists_derivation_adapted_chart : IsGoodAnalyticModel U A.affineCoordinates3 A.D) (b : Fin A.N) (B : ℝ) :
    ∃ (V : BranchedDomain (ComplexPoint R) n) (N : ℕ) (T : Fin N → LocalChart3 (ComplexPoint R) n), (∀ γ, (T γ).V = V) ∧
      (∀ γ, (∃ ζ ∈ (T γ).regularLocus, (T γ).ι ζ ∈ U.Ω) → (T γ).Adapted2 U ∧ A.IsSmoothFormDisk b (T γ)) ∧
      (∃ γ, ∃ ζ ∈ (T γ).regularLocus, (T γ).ι ζ ∈ U.Ω) ∧
      (∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0) ∧
      ∀ x ∈ U.Ω, x ∈ V.Ω → (∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ B) →
        ∃ γ, V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (V.p x) = x := by
  have hRingLeR : A.ring b ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (admissibleScale_weightTarget.1 i) (admissibleScale_weightTarget.2.2 b).1)
  have : IsFractionRing (A.ring b) K := (hCover60.2 b).2.2.1
  have hFG : (A.ring b).FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  have hTranscBasis : IsTranscendenceBasis k (A.z b) := (hCover60.2 b).2.1
  have hzMemRing : ∀ i, A.z b i ∈ A.ring b := fun i => ((A.chart2 b).2.mem i).1
  have hloc := inverse k K n (d + 2) y (A.ring b) (A.z b) (A.a b) hFG (A.chart2 b) hTranscBasis
  have : Nonempty (ComplexPoint R) := ⟨exists_derivation_adapted_chart.regular8.2.nonempty.some⟩
  obtain ⟨H, e, hH, hExtSpec, he⟩ := extend k K n (A.ring b) R (A.z b) hRingLeR exists_derivation_adapted_chart.fg hzMemRing hTranscBasis
  obtain ⟨V, J, hch, hProjFirst, hProjSecond, hProjThird⟩ := (projection k K n R U A.affineCoordinates3 (A.z b) A.D exists_derivation_adapted_chart
    (fun i => hRingLeR (hzMemRing i)) (hCover60.2 b).1 (admissibleScale_weightTarget.2.2 b).2.2.1).2 H hH
  obtain ⟨x₀, hx₀⟩ := hch.2.1
  obtain ⟨baseSpace, -⟩ := space k K (Fin A.M) (A.ring b) (fun i => A.w i / A.σ b) rfl
  set resPoint := restrictPoint3 hRingLeR x₀
  set Q : Set (ComplexPoint (A.ring b)) :=
    ComplexPoint.evalFamily (fun i => A.w i / A.σ b) ⁻¹' univ.pi (fun _ => closedBall 0 B) ∪ {resPoint} with hQDef
  have hQ : IsCompact Q :=
    (baseSpace.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)).union isCompact_singleton
  obtain ⟨M, cc, r, Φ, hΦ, hCoverSpec3⟩ := finite n _ (ComplexPoint.evalFamily (A.z b)) Q hloc hQ
  have hVOmegaSubAndNeZero : ∀ φ ∈ V.Ω, φ ∈ U.Ω ∧ MvPolynomial.eval (φ.evalFamily (A.z b)) V.Δ ≠ 0 := fun φ hφ => by
    rw [hProjFirst] at hφ
    exact hφ
  have hEvalNeImp2 : ∀ ψ : ComplexPoint (A.ring b), MvPolynomial.eval (ψ.evalFamily (A.z b)) H ≠ 0 →
      ∀ s ∈ A.ring b, (e ψ).val s = ψ.val s := fun ψ h => (he ψ h (e ψ)).1 rfl
  have hEvalNeImp : ∀ ψ : ComplexPoint (A.ring b), MvPolynomial.eval (ψ.evalFamily (A.z b)) H ≠ 0 →
      (e ψ).evalFamily (A.z b) = ψ.evalFamily (A.z b) := fun ψ h => funext fun i => hEvalNeImp2 ψ h _ (hzMemRing i)
  have hres : ∀ φ : ComplexPoint R, (restrictPoint3 hRingLeR φ).evalFamily (A.z b) = φ.evalFamily (A.z b) := fun φ =>
    funext fun i => restrict_point_val3 hRingLeR φ (hzMemRing i)
  have huniq : ∀ φ ∈ V.Ω, e (restrictPoint3 hRingLeR φ) = φ := by
    intro φ hφ
    have h : MvPolynomial.eval ((restrictPoint3 hRingLeR φ).evalFamily (A.z b)) H ≠ 0 := by
      rw [hres]
      exact hProjSecond _ (hVOmegaSubAndNeZero φ hφ).2
    exact ((he _ h φ).2 fun s hs => (restrict_point_val3 hRingLeR φ hs).symm).symm
  let T : Fin M → LocalChart3 (ComplexPoint R) n := fun γ => ⟨V, J, cc γ, r γ, e ∘ Φ γ⟩
  have hChartEq2 : ∀ γ, ∀ ζ ∈ (T γ).regularLocus, (Φ γ ζ).evalFamily (A.z b) = ζ := fun γ ζ hζ =>
    (hΦ γ).2.2 ζ (ball_subset_closedBall hζ.1)
  have hEvalChartNe : ∀ γ, ∀ ζ ∈ (T γ).regularLocus, MvPolynomial.eval ((Φ γ ζ).evalFamily (A.z b)) H ≠ 0 := fun γ ζ hζ => by
    rw [hChartEq2 γ ζ hζ]
    exact hProjSecond ζ hζ.2
  have hIotaEq2 : ∀ γ, ∀ ζ ∈ (T γ).regularLocus, ((T γ).ι ζ).evalFamily (A.z b) = ζ := fun γ ζ hζ => by
    show (e (Φ γ ζ)).evalFamily (A.z b) = ζ
    rw [hEvalNeImp _ (hEvalChartNe γ ζ hζ), hChartEq2 γ ζ hζ]
  have hcont : ∀ γ, ContinuousOn (T γ).ι (T γ).regularLocus := fun γ =>
    hExtSpec.comp ((hΦ γ).2.1.mono fun ζ hζ => ball_subset_closedBall hζ.1) fun ζ hζ => hEvalChartNe γ ζ hζ
  have hopen : ∀ γ, IsOpen (T γ).regularLocus := fun γ =>
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hpre : ∀ γ, IsPreconnected (T γ).regularLocus := fun γ =>
    (connected n (ball (cc γ) (2 * r γ)) V.Δ isOpen_ball hch.1.1).2.2 (convex_ball _ _)
  have hdom : ∀ x ∈ V.Ω, ∀ γ, x.evalFamily (A.z b) ∈ ball (cc γ) (r γ) → x.evalFamily (A.z b) ∈ (T γ).regularLocus :=
    fun x hx γ h => ⟨ball_subset_ball (by linarith [(hΦ γ).1]) h, (hVOmegaSubAndNeZero x hx).2⟩
  refine ⟨V, M, T, fun _ => rfl, ?_, ?_, hch.1.2.1, ?_⟩
  · rintro γ ⟨hGammaMem, hGammaSpec2, hU⟩
    have hsub : (T γ).ι '' (T γ).regularLocus ⊆ U.Ω :=
      ((hpre γ).image _ (hcont γ)).subset_isClopen exists_derivation_adapted_chart.clopen ⟨_, ⟨hGammaMem, hGammaSpec2, rfl⟩, hU⟩
    refine ⟨⟨hch, (hΦ γ).1, hopen γ, hcont γ, fun ζ hζ => ?_⟩,
      ⟨hProjThird, Φ γ, (hΦ γ).2.1, (hΦ γ).2.2, fun ζ hζ s hs => hEvalNeImp2 _ (hEvalChartNe γ ζ hζ) s hs⟩⟩
    have hV : (T γ).ι ζ ∈ V.Ω := by
      rw [hProjFirst]
      exact ⟨hsub ⟨ζ, hζ, rfl⟩, by rw [hIotaEq2 γ ζ hζ]; exact hζ.2⟩
    exact ⟨hV, by rw [(hProjThird _ hV).1, hIotaEq2 γ ζ hζ]⟩
  · obtain ⟨γ, hγ, hGammaEq5⟩ := hCoverSpec3 resPoint (Or.inr rfl)
    rw [hres] at hγ hGammaEq5
    refine ⟨γ, _, hdom x₀ hx₀ γ hγ, ?_⟩
    show e (Φ γ (x₀.evalFamily (A.z b))) ∈ U.Ω
    rw [hGammaEq5, huniq x₀ hx₀]
    exact (hVOmegaSubAndNeZero x₀ hx₀).1
  · intro x hx hxV hB
    have hψ : restrictPoint3 hRingLeR x ∈ Q := Or.inl fun i _ => by
      rw [mem_closedBall, dist_zero_right]
      show ‖(restrictPoint3 hRingLeR x).val (A.w i / A.σ b)‖ ≤ B
      rw [restrict_point_val3 hRingLeR x (Algebra.subset_adjoin ⟨i, rfl⟩)]
      exact hB i
    obtain ⟨γ, hγ, hGammaEq5⟩ := hCoverSpec3 _ hψ
    rw [hres] at hγ hGammaEq5
    rw [(hProjThird x hxV).1]
    refine ⟨γ, hγ, ?_⟩
    show e (Φ γ (x.evalFamily (A.z b))) = x
    rw [hGammaEq5, huniq x hxV]

theorem exists_finite_adapted_chart_cover : AdaptedChartCoverReduction := by
  intro connected _ space inverse finite extend projection k K _ _ _ _ n d c y A R U _ _ _ hCover60 admissibleScale_weightTarget exists_derivation_adapted_chart
  have hbound : ∀ i, ∃ C : ℝ, ∀ φ : ComplexPoint R, ‖φ.val (A.w i)‖ ^ 2 ≤ C * normSq2 (φ.evalFamily A.σ) := fun i =>
    exists_derivation_adapted_chart.bounds2 (Fin A.N) A.σ (A.w i) (fun b' => admissibleScale_weightTarget.1 (A.s b')) (admissibleScale_weightTarget.1 i) (A.dom i).2
  choose C hC using hbound
  choose V N T hV hNMem5 hGammaExists2 hΔ hcov using fun b =>
    exists_chart_cover_of_bounded_ratios connected space inverse finite extend projection A R U hCover60 admissibleScale_weightTarget exists_derivation_adapted_chart b
      (Real.sqrt ((∑ i, |C i|) * A.N))
  classical
  let ι := {p : Σ b, Fin (N b) // ∃ ζ ∈ (T p.1 p.2).regularLocus, (T p.1 p.2).ι ζ ∈ U.Ω}
  let f := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun γ => (f.symm γ).1.1, fun γ => T (f.symm γ).1.1 (f.symm γ).1.2,
    ⟨fun γ => (hNMem5 _ _ (f.symm γ).2).1, ?_⟩, fun γ => (hNMem5 _ _ (f.symm γ).2).2⟩
  intro x hx hxExtra
  have hxV : ∀ b, x ∈ (V b).Ω := by
    intro b
    obtain ⟨γ, hγ⟩ := hGammaExists2 b
    have h := hxExtra (f ⟨⟨b, γ⟩, hγ⟩)
    rw [hV, Equiv.symm_apply_apply] at h
    exact h
  have : Nonempty (Fin A.N) := by
    obtain ⟨b, -⟩ := hCover60.1 ⊤ fun _ => trivial
    exact ⟨b⟩
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖x.val (A.σ b)‖) Finset.univ_nonempty
  have hSigmaMem : A.σ b ∈ R := admissibleScale_weightTarget.1 (A.s b)
  have hSigmaNe : A.σ b ≠ 0 := A.ne b
  have hσ : x.val (A.σ b) ≠ 0 := by
    intro h0
    have h1 := val_mul_of_mem3 x hSigmaMem (admissibleScale_weightTarget.2.2 b).1
    rw [mul_inv_cancel₀ hSigmaNe, val_one2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hs : 0 < ‖x.val (A.σ b)‖ := norm_pos_iff.2 hσ
  have hValBound : ∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ Real.sqrt ((∑ i, |C i|) * A.N) := by
    intro i
    have hmul : x.val (A.w i / A.σ b) * x.val (A.σ b) = x.val (A.w i) := by
      have hQuotMem : A.w i / A.σ b ∈ R := by
        rw [div_eq_mul_inv]
        exact R.mul_mem (admissibleScale_weightTarget.1 i) (admissibleScale_weightTarget.2.2 b).1
      rw [← val_mul_of_mem3 x hQuotMem hSigmaMem,
        div_mul_cancel₀ _ hSigmaNe]
    have hNormBound : normSq2 (x.evalFamily A.σ) ≤ A.N * ‖x.val (A.σ b)‖ ^ 2 := by
      calc normSq2 (x.evalFamily A.σ) = ∑ b', ‖x.val (A.σ b')‖ ^ 2 := rfl
        _ ≤ ∑ _b' : Fin A.N, ‖x.val (A.σ b)‖ ^ 2 :=
          Finset.sum_le_sum fun b' _ => pow_le_pow_left₀ (norm_nonneg _) (hb b' (Finset.mem_univ _)) 2
        _ = A.N * ‖x.val (A.σ b)‖ ^ 2 := by simp
    have hAbsLeSum : |C i| ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hwi : ‖x.val (A.w i)‖ ^ 2 ≤ (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 :=
      calc ‖x.val (A.w i)‖ ^ 2 ≤ C i * normSq2 (x.evalFamily A.σ) := hC i x
        _ ≤ |C i| * normSq2 (x.evalFamily A.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold normSq2; positivity)
        _ ≤ |C i| * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_left hNormBound (abs_nonneg _)
        _ ≤ (∑ j, |C j|) * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_right hAbsLeSum (by positivity)
        _ = (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 := by ring
    apply Real.le_sqrt_of_sq_le
    rw [← hmul, norm_mul, mul_pow] at hwi
    exact le_of_mul_le_mul_right hwi (by positivity)
  obtain ⟨γ, hGammaCov, hGammaSpec⟩ := hcov b x hx (hxV b) hValBound
  have hk : ∃ ζ ∈ (T b γ).regularLocus, (T b γ).ι ζ ∈ U.Ω := by
    refine ⟨(V b).p x, ⟨ball_subset_ball ?_ hGammaCov, ?_⟩, by rw [hGammaSpec]; exact hx⟩
    · linarith [pos_of_mem_ball hGammaCov]
    · rw [hV]
      exact hΔ b x (hxV b)
  let p : ι := ⟨⟨b, γ⟩, hk⟩
  refine ⟨f p, ?_⟩
  show (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x ∈
      ball (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).c (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).r ∧
    (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).ι ((T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x) = x
  rw [Equiv.symm_apply_apply, hV]
  exact ⟨hGammaCov, hGammaSpec⟩

end ArithmeticCore.MilnorWood2.ArithmeticModel
