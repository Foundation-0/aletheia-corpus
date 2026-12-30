module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology SiegelRelations

private theorem siegelDomain_of_siegel {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ siegelDomain g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    exact Matrix.map_add _ Complex.add_im _ _
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem thetaFrame_regular (hGR : GeneratorsRegular) (hSHP : SiegelHolomorphicPolynomial)
    {g M : ℕ} (G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ) :
    SiegelHolomorphic (fun τ => aeval (thetaFrameValue M τ) G) ∧
      ContinuousOn (fun τ => aeval (thetaFrameValue M τ) G) (siegelDomain g) :=
  hSHP g _ (fun s τ => thetaFrameValue M τ s) (by
    rintro (c | f)
    · exact (hGR g M).1 c
    · exact (hGR g M).2 f) G

private theorem vanish_of_mul (hSI : SiegelIdentity) (hGR : GeneratorsRegular)
    (hSHP : SiegelHolomorphicPolynomial) {g M : ℕ}
    (P Q : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ)
    (hP : ∃ τ, Siegel τ ∧ aeval (thetaFrameValue M τ) P ≠ 0)
    (hPQ : ∀ τ, Siegel τ →
      aeval (thetaFrameValue M τ) P * aeval (thetaFrameValue M τ) Q = 0) :
    ∀ τ, Siegel τ → aeval (thetaFrameValue M τ) Q = 0 := by
  obtain ⟨τ₀, hτ₀, hP₀⟩ := hP
  have hcont : ContinuousWithinAt (fun τ => aeval (thetaFrameValue M τ) P) {τ | Siegel τ} τ₀ :=
    ((thetaFrame_regular hGR hSHP P).2.mono fun τ hτ => siegelDomain_of_siegel hτ) τ₀ hτ₀
  have hne : ∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, aeval (thetaFrameValue M τ) P ≠ 0 :=
    Filter.Tendsto.eventually_ne hcont hP₀
  refine hSI g _ (thetaFrame_regular hGR hSHP Q).1 τ₀ hτ₀ ?_
  filter_upwards [hne, self_mem_nhdsWithin] with τ h1 h2
  exact (mul_eq_zero.1 (hPQ τ h2)).resolve_left h1

private theorem exists_monic_complex (hJB : JacobianBound) (hTJI : ThetaJacobianImage)
    (hBI : BoundedIntegral) (hSI : SiegelIdentity) (hGR : GeneratorsRegular)
    (hSHP : SiegelHolomorphicPolynomial) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
      ∃ Q : Polynomial (MvPolynomial (Characteristic g M) ℂ), Q.Monic ∧
        ∀ τ, Siegel τ →
          (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) =
            0 := by
  obtain ⟨M₁, hM₁, hB⟩ := hJB g
  obtain ⟨M₂, hM₂, hI⟩ := hTJI g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂, fun M hM hdvd f => ?_⟩
  obtain ⟨K, hK⟩ := hB M hM ((Nat.dvd_lcm_left _ _).trans hdvd)
  obtain ⟨h, ⟨τ₁, hτ₁, hh⟩, himg⟩ := hI M hM ((Nat.dvd_lcm_right _ _).trans hdvd)
  let F : Characteristic g M ⊕ Frame g M → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ :=
    fun s τ => thetaFrameValue M τ.1 s
  let ev := aeval (R := ℂ) F
  have hev : ∀ G τ, ev G τ = aeval (thetaFrameValue M τ.1) G := by
    intro G τ
    show Pi.evalAlgHom ℂ (fun _ => ℂ) τ (aeval F G) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have : Nonempty {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} := ⟨⟨τ₁, hτ₁⟩⟩
  have : NoZeroDivisors ev.range := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨P, hP⟩ := (AlgHom.mem_range ev).1 a.2
    obtain ⟨Q, hQ⟩ := (AlgHom.mem_range ev).1 b.2
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hab' : ∀ τ : {τ // Siegel τ}, a.1 τ * b.1 τ = 0 := fun τ =>
      congrArg (fun x : ev.range => x.1 τ) hab
    have hP0 : ∃ τ, Siegel τ ∧ aeval (thetaFrameValue M τ) P ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      apply ha
      apply Subtype.ext
      funext τ
      show a.1 τ = 0
      rw [← hP, hev]
      exact hc τ.1 τ.2
    have hQ0 := vanish_of_mul hSI hGR hSHP P Q hP0 fun τ hτ => by
      rw [← hev P ⟨τ, hτ⟩, ← hev Q ⟨τ, hτ⟩, hP, hQ]
      exact hab' ⟨τ, hτ⟩
    apply Subtype.ext
    funext τ
    show b.1 τ = 0
    rw [← hQ, hev]
    exact hQ0 τ.1 τ.2
  have : IsDomain ev.range := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType ℂ ev.range :=
    Algebra.FiniteType.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  let ρ := ev.rangeRestrict
  let e := Fintype.equivFin (Characteristic g M)
  let s : Fin (Fintype.card (Characteristic g M)) → ev.range :=
    fun j => ρ (X (Sum.inl (e.symm j)))
  have hρ : ∀ G τ, (ρ G).1 τ = aeval (thetaFrameValue M τ.1) G := fun G τ => hev G τ
  have hh0 : ρ h ≠ 0 := by
    intro h0
    apply hh
    have := congrArg (fun x : ev.range => x.1 ⟨τ₁, hτ₁⟩) h0
    simp only [hρ] at this
    rw [← coe_aeval_eq_eval]
    exact this
  have hbound : ∀ φ : ev.range →ₐ[ℂ] ℂ, φ (ρ h) ≠ 0 →
      ‖φ (ρ (X (Sum.inr f)))‖ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ frameDegree g := by
    intro φ hφh
    let x : Characteristic g M ⊕ Frame g M → ℂ := fun i => φ (ρ (X i))
    have hφ : ∀ G, φ (ρ G) = eval x G := by
      intro G
      have hc : φ.comp ρ = aeval x := MvPolynomial.algHom_ext fun i => by
        simp only [AlgHom.comp_apply, aeval_X, x]
      rw [← coe_aeval_eq_eval, ← hc]
      rfl
    have hrel : ∀ G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
        (∀ τ, Siegel τ → eval (thetaFrameValue M τ) G = 0) → eval x G = 0 := by
      intro G hG
      have : ρ G = 0 := by
        apply Subtype.ext
        funext τ
        show (ρ G).1 τ = 0
        rw [hρ]
        exact hG τ.1 τ.2
      rw [← hφ, this, map_zero]
    obtain ⟨τ, hτ, t, hx⟩ := himg x hrel (by rwa [← hφ])
    obtain ⟨c, hc⟩ := hK τ hτ f
    have hr : φ (ρ (X (Sum.inr f))) = t ^ frameDegree g * frameJacobian M τ f := by
      rw [hφ, eval_X, hx]
      rfl
    have hsc : φ (s (e c)) = t * thetaConstant M τ c := by
      show φ (ρ (X (Sum.inl (e.symm (e c))))) = _
      rw [hφ, eval_X, hx, Equiv.symm_apply_apply]
      rfl
    have hle : ‖φ (s (e c))‖ ≤ 1 + ∑ j, ‖φ (s j)‖ := by
      have := Finset.single_le_sum (f := fun j => ‖φ (s j)‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ (e c))
      linarith
    have hWK : ‖frameJacobian M τ f‖ ≤ |K| * ‖thetaConstant M τ c‖ ^ frameDegree g :=
      hc.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    calc ‖φ (ρ (X (Sum.inr f)))‖ = ‖t‖ ^ frameDegree g * ‖frameJacobian M τ f‖ := by
          rw [hr, norm_mul, norm_pow]
      _ ≤ ‖t‖ ^ frameDegree g * (|K| * ‖thetaConstant M τ c‖ ^ frameDegree g) :=
          mul_le_mul_of_nonneg_left hWK (by positivity)
      _ = |K| * ‖φ (s (e c))‖ ^ frameDegree g := by
          rw [hsc, norm_mul, mul_pow]
          ring
      _ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ frameDegree g :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (abs_nonneg K)
  have hint := hBI ev.range _ (frameDegree g) s (ρ (X (Sum.inr f))) (ρ h) |K| hh0 hbound
  rw [Algebra.adjoin_range_eq_range_aeval] at hint
  obtain ⟨p, hpm, hp⟩ := hint
  have hlift : p ∈ Polynomial.lifts (aeval s).rangeRestrict.toRingHom :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => (aeval s).rangeRestrict_surjective (p.coeff n)
  obtain ⟨q, hqmap, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hpm
  have hq0 : q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f))) = 0 := by
    rw [← hqmap, Polynomial.eval₂_map] at hp
    exact hp
  refine ⟨q.map (rename e.symm).toRingHom, hqm.map _, fun τ hτ => ?_⟩
  let evτ : ev.range →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) ⟨τ, hτ⟩).comp ev.range.val
  have hcomp : (aeval (R := ℂ) (thetaConstant M τ)).comp (rename e.symm) = evτ.comp (aeval s) :=
    MvPolynomial.algHom_ext fun j => by
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact ((hρ (X (Sum.inl (e.symm j))) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
  calc ((q.map (rename e.symm).toRingHom).map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval
        (frameJacobian M τ f)
      = q.eval₂ (((aeval (R := ℂ) (thetaConstant M τ)).comp (rename e.symm)).toRingHom)
          (frameJacobian M τ f) := by
        rw [Polynomial.map_map, Polynomial.eval_map]
        rfl
    _ = q.eval₂ (evτ.toRingHom.comp (aeval s : _ →ₐ[ℂ] ev.range).toRingHom)
          (evτ (ρ (X (Sum.inr f)))) := by
        rw [hcomp]
        congr 1
        exact ((hρ (X (Sum.inr f)) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
    _ = evτ.toRingHom (q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f)))) :=
        (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [hq0, map_zero]


private def coeffApply {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ G.support, monomial d (ℓ (G.coeff d))

private theorem coeff_coeffApply {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (coeffApply ℓ G).coeff d = ℓ (G.coeff d) := by
  classical
  rw [coeffApply, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private def coeffApplyHom {ι : Type} (ℓ : ℂ →+ ℂ) : MvPolynomial ι ℂ →+ MvPolynomial ι ℂ where
  toFun := coeffApply ℓ
  map_zero' := by ext d; simp [coeff_coeffApply]
  map_add' G H := by ext d; simp [coeff_coeffApply]

private theorem coeffApplyHom_monomial {ι : Type} (ℓ : ℂ →+ ℂ) (u : ι →₀ ℕ) (a : ℂ) :
    coeffApplyHom ℓ (monomial u a) = monomial u (ℓ a) := by
  classical
  ext d
  simp only [coeffApplyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_coeffApply]
  rw [coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private theorem coeffApplyHom_rename_mul {ι κ : Type} (ℓ : ℂ →+ ℂ) (p : MvPolynomial ι ℂ)
    (b : κ) (i : ℕ) :
    coeffApplyHom ℓ (rename (Sum.inl : ι → ι ⊕ κ) p * X (Sum.inr b) ^ i) =
      rename Sum.inl (coeffApplyHom ℓ p) * X (Sum.inr b) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    simp only [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      coeffApplyHom_monomial]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private theorem functional_mul (φ : ℂ →ₗ[algebraicClosure ℚ ℂ] algebraicClosure ℚ ℂ)
    (c r : ℂ) (hr : r ∈ algebraicClosure ℚ ℂ) :
    ((φ (c * r) : algebraicClosure ℚ ℂ) : ℂ) = r * (φ c : ℂ) := by
  have h : c * r = (⟨r, hr⟩ : algebraicClosure ℚ ℂ) • c := by
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [h, map_smul, smul_eq_mul]
  rfl

private theorem aeval_eval₂_rename {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (Q : Polynomial (MvPolynomial (Characteristic g M) ℂ)) :
    aeval (thetaFrameValue M τ) (Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f))) =
      (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (thetaFrameValue M τ)).toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp [thetaFrameValue]
    · simp [thetaFrameValue]
  · simp [thetaFrameValue]

private theorem exists_monic_algebraic (hRA : RelationsAlgebraic) {g M : ℕ} (hM : 0 < M)
    (f : Frame g M) (Q : Polynomial (MvPolynomial (Characteristic g M) ℂ)) (hQ : Q.Monic)
    (hv : ∀ τ, Siegel τ →
      (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0) :
    ∃ Q' : Polynomial (MvPolynomial (Characteristic g M) ℂ), Q'.Monic ∧
      (∀ i d, IsAlgebraic ℚ ((Q'.coeff i).coeff d)) ∧
      ∀ τ, Siegel τ →
        (Q'.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (algebraicClosure ℚ ℂ) ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective)
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  let ℓ : ℂ →+ ℂ :=
    { toFun := fun z => ((φ z : algebraicClosure ℚ ℂ) : ℂ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hℓ : ∀ z, ℓ z = ((φ z : algebraicClosure ℚ ℂ) : ℂ) := fun _ => rfl
  have hℓ1 : ℓ 1 = 1 := by rw [hℓ, hφ1]; rfl
  set G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ :=
    Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) with hGdef
  have hG : ∀ τ, Siegel τ → aeval (thetaFrameValue M τ) G = 0 := fun τ hτ => by
    rw [hGdef, aeval_eval₂_rename]; exact hv τ hτ
  have key : ∀ x ∈ Submodule.span ℂ {G' : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ |
      (∀ τ, Siegel τ → aeval (thetaFrameValue M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}, ∀ c : ℂ, ∀ τ, Siegel τ →
      aeval (thetaFrameValue M τ) (coeffApplyHom ℓ (c • x)) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c τ hτ
      have hx' : coeffApplyHom ℓ (c • x) = ℓ c • x := by
        ext d
        simp only [coeffApplyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_coeffApply,
          coeff_smul, smul_eq_mul, hℓ]
        rw [functional_mul φ c _ (mem_algebraicClosure_iff.mpr (hx.2 d)), mul_comm]
      rw [hx', map_smul, hx.1 τ hτ, smul_zero]
    | zero => intro c τ hτ; simp
    | add x y _ _ hx hy =>
      intro c τ hτ
      rw [smul_add, map_add, map_add, hx c τ hτ, hy c τ hτ, add_zero]
    | smul a x _ hx =>
      intro c τ hτ
      rw [smul_smul]
      exact hx _ τ hτ
  set n := Q.natDegree
  let Q' : Polynomial (MvPolynomial (Characteristic g M) ℂ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (coeffApplyHom ℓ (Q.coeff i))
  have hcoeff : ∀ j, Q'.coeff j = coeffApplyHom ℓ (Q.coeff j) := by
    intro j
    simp only [Q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]
  have hdeg : Q'.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN, map_zero]
  have hone : coeffApplyHom ℓ (1 : MvPolynomial (Characteristic g M) ℂ) = 1 := by
    rw [← C_1, ← monomial_zero', coeffApplyHom_monomial, hℓ1]
  have hmonic : Q'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hdeg
      (by rw [hcoeff, hQ.coeff_natDegree, hone])
  refine ⟨Q', hmonic, fun i d => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff]
    simp only [coeffApplyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_coeffApply, hℓ]
    exact mem_algebraicClosure_iff.mp (SetLike.coe_mem _)
  · rw [← aeval_eval₂_rename]
    have hsum : Q'.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) = coeffApplyHom ℓ G := by
      rw [hGdef, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self n), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [coeffApplyHom_rename_mul, hcoeff]
    rw [hsum]
    simpa using key G (hRA g M hM G hG) 1 τ hτ


private theorem isIntegral_aeval_of_isAlgebraic {Y ι : Type} (θ : ι → Y → ℂ)
    (p : MvPolynomial ι ℂ) (halg : ∀ d, IsAlgebraic ℚ (p.coeff d)) :
    IsIntegral (aeval (R := ℚ) θ).range (aeval (R := ℂ) θ p) := by
  have hθ : ∀ i, IsIntegral (aeval (R := ℚ) θ).range (θ i) := fun i =>
    (isIntegral_algebraMap (R := (aeval (R := ℚ) θ).range)
      (x := (⟨θ i, ⟨X i, aeval_X _ _⟩⟩ : (aeval (R := ℚ) θ).range)))
  have hc : ∀ c : ℂ, IsAlgebraic ℚ c →
      IsIntegral (aeval (R := ℚ) θ).range (algebraMap ℂ (Y → ℂ) c) := by
    intro c hc
    have h1 : IsIntegral ℚ (algebraMap ℂ (Y → ℂ) c) :=
      (hc.isIntegral).map ((Algebra.ofId ℂ (Y → ℂ)).restrictScalars ℚ)
    exact h1.tower_top
  rw [p.as_sum, map_sum]
  refine IsIntegral.sum _ fun d _ => ?_
  rw [aeval_monomial]
  refine (hc _ (halg d)).mul ?_
  rw [Finsupp.prod]
  exact IsIntegral.prod _ fun i _ => (hθ i).pow _

private theorem isIntegral_of_monic_algebraic {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (Q : Polynomial (MvPolynomial ι ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0) :
    IsIntegral (aeval (R := ℚ) θ).range w := by
  set R₀ := (aeval (R := ℚ) θ).range
  set I := integralClosure R₀ (Y → ℂ)
  have hlift : Q.map (aeval (R := ℂ) θ).toRingHom ∈ Polynomial.lifts (algebraMap I (Y → ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, isIntegral_aeval_of_isAlgebraic θ _ (halg n)⟩, rfl⟩
  obtain ⟨p, hpmap, -, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hQ.map _)
  have hI : IsIntegral I w := ⟨p, hpm, by rw [← Polynomial.eval_map, hpmap, hw]⟩
  exact isIntegral_trans w hI

private theorem exists_monic_of_isIntegral_range {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (hw : IsIntegral (aeval (R := ℚ) θ).range w) :
    ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧
      q.eval₂ (aeval (R := ℚ) θ).toRingHom w = 0 := by
  obtain ⟨p, hpm, hpw⟩ := hw
  have hsurj : Function.Surjective (aeval (R := ℚ) θ).rangeRestrict.toRingHom :=
    AlgHom.rangeRestrict_surjective _
  have hlift : p ∈ Polynomial.lifts (aeval (R := ℚ) θ).rangeRestrict.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => hsurj _
  obtain ⟨q, hqmap, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hpm
  refine ⟨q, hqm, ?_⟩
  rw [← hqmap, Polynomial.eval₂_map] at hpw
  exact hpw

private theorem exists_monic_rational {g M : ℕ} (f : Frame g M)
    (Q : Polynomial (MvPolynomial (Characteristic g M) ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (hv : ∀ τ, Siegel τ →
      (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0) :
    ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0 := by
  set θ : Characteristic g M → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ :=
    fun c τ => thetaConstant M τ.1 c
  set w : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ := fun τ => frameJacobian M τ.1 f
  have hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0 := by
    funext τ
    have h := hv τ.1 τ.2
    rw [Polynomial.eval_map] at h ⊢
    rw [Pi.zero_apply, ← h]
    have := Polynomial.hom_eval₂ Q (aeval (R := ℂ) θ).toRingHom
      (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) τ) w
    refine this.trans ?_
    congr 1
    have hc := MvPolynomial.comp_aeval (R := ℂ) θ (Pi.evalAlgHom ℂ
      (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) τ)
    exact congrArg AlgHom.toRingHom hc
  obtain ⟨q, hqm, hq⟩ := exists_monic_of_isIntegral_range θ w
    (isIntegral_of_monic_algebraic θ w Q hQ halg hw)
  refine ⟨q, hqm, fun τ hτ => ?_⟩
  have h := congrFun hq ⟨τ, hτ⟩
  rw [Polynomial.eval_map]
  have := Polynomial.hom_eval₂ q (aeval (R := ℚ) θ).toRingHom
    (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) ⟨τ, hτ⟩) w
  rw [Pi.zero_apply] at h
  rw [← h]
  refine (this.trans ?_).symm
  congr 1
  have hc := MvPolynomial.comp_aeval (R := ℚ) θ (Pi.evalAlgHom ℚ
    (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) ⟨τ, hτ⟩)
  exact congrArg AlgHom.toRingHom hc


private lemma weight_mapDomain_inl_add_single {g M : ℕ} (f : Frame g M)
    (a : Characteristic g M →₀ ℕ) (i : ℕ) :
    Finsupp.weight (thetaFrameWeight g M)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) =
      a.degree + frameDegree g * i := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp [thetaFrameWeight, Finsupp.sum, Finsupp.degree_apply, smul_eq_mul, mul_comm]

private lemma weightedHomogeneousComponent_rename_mul_pow {g M : ℕ} (f : Frame g M)
    (p : MvPolynomial (Characteristic g M) ℚ) {i m : ℕ} (hi : frameDegree g * i ≤ m) :
    weightedHomogeneousComponent (thetaFrameWeight g M) m
        (rename Sum.inl p * X (Sum.inr f) ^ i) =
      rename Sum.inl (homogeneousComponent (m - frameDegree g * i) p) * X (Sum.inr f) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hw := weight_mapDomain_inl_add_single f a i
    have hL : IsWeightedHomogeneous (thetaFrameWeight g M)
        (monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) c)
        (a.degree + frameDegree g * i) := isWeightedHomogeneous_monomial _ _ _ hw
    have hR : IsHomogeneous (monomial a c) a.degree :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.degree_eq_weight_one]; rfl)
    rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    by_cases h : a.degree = m - frameDegree g * i
    · have hm : a.degree + frameDegree g * i = m := by omega
      rw [← h, homogeneousComponent_eq_self hR, rename_monomial, monomial_mul_monomial, mul_one]
      conv_lhs => rw [← hm]
      rw [hL.weightedHomogeneousComponent_same]
    · rw [hL.weightedHomogeneousComponent_ne _ (by omega), homogeneousComponent_of_mem hR]
      simp [Ne.symm h]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private lemma map_weightedHomogeneousComponent {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ R) :
    map φ (weightedHomogeneousComponent w m p) = weightedHomogeneousComponent w m (map φ p) := by
  classical
  ext d
  simp only [coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma aeval_eval₂_rename_rat {g M : ℕ} (f : Frame g M)
    (q : Polynomial (MvPolynomial (Characteristic g M) ℚ)) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aeval (R := ℚ) (thetaFrameValue M τ)
        (q.eval₂ (rename (R := ℚ)
          (Sum.inl : Characteristic g M → Characteristic g M ⊕ Frame g M)).toRingHom
          (X (Sum.inr f))) =
      (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (R := ℚ) (thetaFrameValue M τ)).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp
    · simp [thetaFrameValue]
  · simp [thetaFrameValue]

private theorem exists_monic_homogeneous (hWS : WeightSplitting) {g M : ℕ} (hg : 1 ≤ g) (h2 : 2 ∣ M)
    (hM : 0 < M) (f : Frame g M) (q : Polynomial (MvPolynomial (Characteristic g M) ℚ))
    (hq : q.Monic)
    (hv : ∀ τ, Siegel τ →
      (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0) :
    ∃ q' : Polynomial (MvPolynomial (Characteristic g M) ℚ), q'.Monic ∧
      (∀ i, (q'.coeff i).IsHomogeneous (frameDegree g * (q'.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q'.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0 := by
  set n := q.natDegree with hn
  set k := frameDegree g
  set q' : Polynomial (MvPolynomial (Characteristic g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.monomial i (homogeneousComponent (k * (n - i)) (q.coeff i))
  have hcoeff : ∀ i, q'.coeff i = homogeneousComponent (k * (n - i)) (q.coeff i) := by
    intro i
    simp only [q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hn1 : q'.coeff n = 1 := by
    rw [hcoeff, Nat.sub_self, mul_zero, homogeneousComponent_zero, hn, hq.coeff_natDegree]
    simp
  have hdeg : q'.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero]
  have hmon : q'.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hdeg hn1
  have hnat : q'.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hn1]; exact one_ne_zero)
  refine ⟨q', hmon, fun i => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff, hnat]
    exact homogeneousComponent_isHomogeneous _ _
  set ι := (rename (R := ℚ)
    (Sum.inl : Characteristic g M → Characteristic g M ⊕ Frame g M)).toRingHom
  have hcomp : weightedHomogeneousComponent (thetaFrameWeight g M) (k * n)
      (q.eval₂ ι (X (Sum.inr f))) = q'.eval₂ ι (X (Sum.inr f)) := by
    rw [Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range' ι (n := n + 1) (by omega), map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [weightedHomogeneousComponent_rename_mul_pow f _ (Nat.mul_le_mul_left k hin), hcoeff,
      mul_tsub]
  rw [← aeval_eval₂_rename_rat, ← hcomp, ← aeval_map_algebraMap (A := ℂ),
    map_weightedHomogeneousComponent]
  refine hWS g M hg h2 hM _ (fun τ' hτ' => ?_) _ τ hτ
  rw [aeval_map_algebraMap, aeval_eval₂_rename_rat]
  exact hv τ' hτ'

theorem frameJacobianIntegralOf_holds : FrameJacobianIntegralOf := by
  intro hJB hTJI hBI hWS hRA hSI hGR hSHP g hg
  obtain ⟨M₁, hM₁, h⟩ := exists_monic_complex hJB hTJI hBI hSI hGR hSHP g
  refine ⟨Nat.lcm M₁ 2, Nat.lcm_pos hM₁ two_pos, fun M hM hdvd f => ?_⟩
  obtain ⟨Q, hQ, hv⟩ := h M hM ((Nat.dvd_lcm_left _ _).trans hdvd) f
  obtain ⟨Q', hQ', halg, hv'⟩ := exists_monic_algebraic hRA hM f Q hQ hv
  obtain ⟨q, hq, hvq⟩ := exists_monic_rational f Q' hQ' halg hv'
  exact exists_monic_homogeneous hWS (by omega) ((Nat.dvd_lcm_right _ _).trans hdvd) hM f q hq hvq

end AbcNumberFields.ThetaHeights
