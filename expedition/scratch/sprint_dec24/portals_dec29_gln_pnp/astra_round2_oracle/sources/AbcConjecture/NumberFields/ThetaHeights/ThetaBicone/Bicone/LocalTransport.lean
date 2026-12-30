module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ExplicitTransformation
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionPreservesSpace

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex Filter Topology

variable {g : ℕ}

private def latticeShiftFactor (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem thetaFunction_add_smul_latticePoint {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : Characteristic g M) :
    thetaFunction M τ (w + (M : ℂ) • latticePoint τ a b) c =
      latticeShiftFactor M a τ w * thetaFunction M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • latticePoint τ a b = latticePoint τ (M • a) (M • b) := by
    simp only [latticePoint, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, thetaQuasiPeriodic_holds g M τ w _ _ c hτ, latticeShiftFactor, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem continuousAt_siegelAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ContinuousAt (siegelAction γ) τ := by
  have hden : Continuous (siegelActionDenom γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (siegelActionDenom γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (siegelActionSiegel_holds g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (siegelActionDenom γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem continuous_latticeShiftFactor (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      latticeShiftFactor M a x.1 x.2 := by
  unfold latticeShiftFactor
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem biconeLimitEquivalentOf_holds : BiconeLimitEquivalentOf := by
  intro hB hE hLift hPer hAff hInj hJ hX hC g
  obtain ⟨K, hK, hCg⟩ := nullMapCongruent_of_stages hB hE hLift hPer hAff hInj hJ g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hdiv τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨τs, zs, s, r⟩ := p
  change Siegel τs at hp
  have h2M : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ hdiv
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ hdiv
  have hK₂M : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ hdiv
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2M
  have hM0 : M ≠ 0 := hM.ne'
  have hfirst : ∀ c, s * thetaFunction M τs 0 c = thetaFunction M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [biconeScaled, biconeValue, thetaVector, thetaConstant] using this
  have hsecond : ∀ c, r * thetaFunction M τs zs c = thetaFunction M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [biconeScaled, biconeValue] using this
  let c₀ : Characteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM h2M hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [thetaConstant]
    rw [← hfirst c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← hsecond c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, hτγ⟩ := hCg M hM hKM τs τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, thetaConstant]
      rw [hfirst c]⟩
  obtain ⟨εc, A, h, hεc, hA, hh, hθ⟩ := hT M hM hK₂M h2M γ hγ hcong
  have hhne : ∀ τ', Siegel τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (τs, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (hhne τs hp 0)
  have key : ∀ c, εc c = e := by
    intro c
    obtain ⟨c', hsame, hne⟩ := hC g 2 M τs c le_rfl hM h2M hp
    rw [hεc c c' hsame, he, eq_div_iff (hhne τs hp 0)]
    simp only [thetaConstant] at hne
    apply mul_right_cancel₀ hne
    have := (hθ τs hp 0).2 c'
    rw [mulVec_zero, ← hτγ] at this
    rw [hfirst c', this]
    ring
  have hθs : ∀ c, thetaFunction M τ (A τs *ᵥ zs) c =
      h (τs, zs) * e / r * thetaFunction M τ z₀ c := by
    intro c
    have := (hθ τs hp zs).2 c
    rw [← hτγ, key c] at this
    rw [this, ← hsecond c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A τs *ᵥ zs) hM2 hτ
    ⟨h (τs, zs) * e / r, div_ne_zero (mul_ne_zero (hhne τs hp zs) he0) hr,
      funext fun c => by
        simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have hfactor : latticeShiftFactor M a τ z₀ = h (τs, zs) * e / r := by
    have h₁ := hθs c₂
    rw [hab, thetaFunction_add_smul_latticePoint hM0 hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨fτ, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => siegelAction γ q.1 := ⟨_, rfl⟩
  obtain ⟨fz, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • latticePoint (fτ q) a b := ⟨_, rfl⟩
  obtain ⟨fs, hfs⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * latticeShiftFactor M a (fτ q) (fz q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | Siegel q.1} with hSdef
  have hpS : (τs, zs, s, r) ∈ S := hp
  have vτ : fτ (τs, zs, s, r) = τ := by rw [hfτ, hτγ]
  have vz : fz (τs, zs, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← hτγ, hab, add_sub_cancel_right]
  have vs : fs (τs, zs, s, r) = 1 := by
    rw [hfs]
    simp only
    rw [he]
    field_simp [hhne τs hp 0]
  have vr : fr (τs, zs, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [vτ, vz, hfactor]
    field_simp [hhne τs hp zs]
  have cτ : ContinuousWithinAt fτ S (τs, zs, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (τs, zs, s, r)) (continuousAt_siegelAction hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have cA : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (τs, zs, s, r) :=
    (hA τs hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have cz : ContinuousWithinAt fz S (τs, zs, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (τs, zs, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (cA.prodMk continuous_snd.fst.continuousWithinAt)
    have hlat : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => latticePoint σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have hlat' : ContinuousWithinAt (fun q => latticePoint (fτ q) a b) S (τs, zs, s, r) :=
      hlat.continuousAt.comp_continuousWithinAt cτ
    exact hmul.sub (hlat'.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (τs, zs, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (τs, zs, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (τs, zs, s, r))
      (hh (τs, w (τs, zs, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (τs, zs, s, r) := by
    rw [hfs]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (hhne τs hp 0) he0)
  have cr : ContinuousWithinAt fr S (τs, zs, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((continuous_latticeShiftFactor M a).continuousAt.comp_continuousWithinAt
        (cτ.prodMk cz))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (hhne τs hp zs) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (τs, zs, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (τs, zs, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have hev : ∀ᶠ q in 𝓝[S] (τs, zs, s, r), (∀ i j, ‖fτ q i j - τ i j‖ < ε) ∧
      (∀ j, ‖fz q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs vs).and (hball cr vr)))
    · have t₁ : Tendsto fτ (𝓝[S] (τs, zs, s, r)) (𝓝 τ) := vτ ▸ cτ.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp cz) (by rw [vz])
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with q hq hqS
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq hqS
  have hsq := siegelActionSiegel_holds g γ q.1 hγ hqS
  have hqτ : fτ q = siegelAction γ q.1 := by rw [hfτ]
  refine ⟨fτ q, fz q, fs q, fr q, hqτ ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 hqS 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [biconeScaled, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaVector,
      thetaConstant]
    rw [hqτ, hc, hfs]
    field_simp [hhne q.1 hqS 0]
  · have hc := (hθ q.1 hqS q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = fz q + (M : ℂ) • latticePoint (fτ q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← hqτ, thetaFunction_add_smul_latticePoint hM0 (hqτ ▸ hsq.2).1] at hc
    simp only [biconeScaled, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * thetaFunction M (fτ q) (fz q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (latticeShiftFactor M a (fτ q) (fz q) * thetaFunction M (fτ q) (fz q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * thetaFunction M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * thetaFunction M q.1 q.2.1 c := by
          field_simp [hhne q.1 hqS q.2.1]

end AbcNumberFields.ThetaHeights
