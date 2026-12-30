import PCurvature.VectorBundles.CauchyRiemannEquation.Iteration

noncomputable section
namespace PCurvatureTheory
open scoped ContDiff

variable {P : Finset ℂ} {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem Solve.contDiffOn_of_coe {U : Set ℂ} (hU : IsOpen U) {V₀ : Submodule ℂ V} (cl : IsClosed (V₀ : Set V)) (n : ℕ) {f : ℂ → V₀}
    (h : ContDiffOn ℝ n (fun z => (f z : V)) U) : ContDiffOn ℝ n f U := by
  induction n generalizing f with
  | zero => exact contDiffOn_zero.2 (Topology.IsInducing.subtypeVal.continuousOn_iff.2 h.continuousOn)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply hU.uniqueDiffOn] at h ⊢
    have (z) (m : z ∈ U) : ∃ D : ℂ →L[ℝ] V₀, HasFDerivAt f D z ∧ ∀ y, (D y : V) = fderiv ℝ (fun z => (f z : V)) z y :=
      have d := (h.1.differentiableAt (hU.mem_nhds m)).hasFDerivAt
      ⟨(fderiv ℝ (fun z => (f z : V)) z).codRestrict (V₀.restrictScalars ℝ) fun y =>
        cl.mem_of_tendsto (d.lim_real y) (.of_forall fun c => (c • (f _ - f z)).2), .of_isLittleO (.of_norm_left d.isLittleO.norm_left), fun _ => rfl⟩
    choose D hD e using this
    refine ⟨fun z m => (hD z m).differentiableAt.differentiableWithinAt, by simp, fun y => ih ((h.2.2 y).congr fun z m => ?_)⟩
    rw [fderivWithin_of_isOpen hU m, fderivWithin_of_isOpen hU m, (hD z m).fderiv, e]

theorem Solve.exists_restrict [Monoid G] [DistribMulAction G V] [SMulCommClass G ℂ V] {e n : ℕ} {M : Cochain P G} (hM : IsRep e M)
    (b : NormLE V M (2 ^ n)) {V₀ : Submodule ℂ V} (st : ∀ i j, ∀ v ∈ V₀, M i j • v ∈ V₀) :
    ∃ N : Cochain P (V₀ →L[ℂ] V₀), IsRep e N ∧ (∀ i j, ‖N i j‖ ≤ 2 ^ n) ∧ ∀ i j v, (N i j v : V) = M i j • (v : V) := by
  have (i j : Chart P) : ∃ N : V₀ →L[ℂ] V₀, ‖N‖ ≤ 2 ^ n ∧ ∀ v, (N v : V) = M i j • (v : V) :=
    ⟨((DistribSMul.toLinearMap ℂ V (M i j)).restrict (st i j)).mkContinuous (2 ^ n) fun v => b i j v,
      LinearMap.mkContinuous_norm_le _ (by positivity) _, fun _ => rfl⟩
  choose N le h using this
  have hol γ v : (holonomy N γ v : V) = holonomy M γ • (v : V) := by induction γ <;> simp [*, mul_smul]
  have pow γ (m : ℕ) v : ((holonomy N γ ^ m) v : V) = holonomy M γ ^ m • (v : V) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', mul_smul, ← ih]; exact hol ..
  exact ⟨N, ⟨⟨fun i => by ext; simp [h, hM.refl], fun a b c => by ext; simp [h, smul_smul, hM.trans a b c]⟩,
    fun c => by ext; simp only [pow, hM.turn]; simp⟩, le, h⟩

theorem IsSmooth.correct {e : ℕ} (he : 0 < e) {K : Set ℂ} (hK : IsCompact K) (hP : Disjoint K P) : ∃ C : ℕ,
    ∀ (G V : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [DistribMulAction G V] [SMulCommClass G ℂ V]
      (M : Cochain P G) (n k : ℕ), IsRep e M → NormLE V M (2 ^ n) → 0 < n → C * n ≤ k →
    ∀ (f : Chart P → ℂ → V) (δ : ℝ), IsSmooth M f → 0 ≤ δ → AtMost (fun i => dbar (f i)) (K.indicator (δ * fubini · ^ k)) →
    ∀ V₀ : Submodule ℂ V, IsClosed (V₀ : Set V) → (∀ i j, ∀ v ∈ V₀, M i j • v ∈ V₀) → (∀ i : Chart P, ∀ z ∈ i.set, dbar (f i) z ∈ V₀) →
    ∃ u, IsSection M u ∧ AtMost (u - f) (2 ^ (C * n) * δ * fubini · ^ k) ∧ ∀ i : Chart P, ∀ z ∈ i.set, u i z - f i z ∈ V₀ := by
  obtain ⟨C, hC⟩ := Solve.solve he hK hP
  refine ⟨C, fun G V _ _ _ _ _ _ M n k hM bM hn le f δ hf hδ bf V₀ cl st mem => ?_⟩
  have : CompleteSpace V₀ := cl.completeSpace_coe
  obtain ⟨N, hN, bN, eN⟩ := Solve.exists_restrict hM bM st
  choose! w hw using fun (i : Chart P) z m => show ∃ v : V₀, (v : V) = dbar (f i) z from ⟨⟨_, mem i z m⟩, rfl⟩
  have df {i : Chart P} {z} (m : z ∈ i.set) := ((hf.smooth i).contDiffAt (Chart.mem_nhds m)).differentiableAt (by simp)
  have sw : IsSmooth N w := by
    refine ⟨fun i j z a b => Subtype.ext ?_, fun i => contDiffOn_infty.2 fun n =>
      Solve.contDiffOn_of_coe i.isOpen cl n (contDiffOn_infty.1 ((contDiffOn_dbar (hf.smooth i) i.isOpen).congr (hw i)) n)⟩
    rw [ContinuousLinearMap.smul_def, eN, hw i z a, hw j z b]
    exact (dbar_congr (Filter.mem_of_superset (Filter.inter_mem (Chart.mem_nhds a) (Chart.mem_nhds b)) fun t m => hf.glued m.1 m.2)).trans
      (dbar_map ((DistribSMul.toLinearMap ℂ V (M i j)).mkContinuous _ (bM i j)) (df b))
  obtain ⟨h, sh, bh, dh⟩ : ∃ h : Chart P → ℂ → V₀, IsSmooth N h ∧ _ :=
    hC ⟨V₀, N, n, hN, bN, hn⟩ k w δ le hδ sw fun i z m => (congrArg norm (hw i z m)).trans_le (bf i z m)
  refine ⟨fun i z => f i z - V₀.subtypeL (h i z), ⟨fun i j z a b => by simp [hf.glued a b, sh.glued a b, eN, smul_sub], fun i z m => ?_⟩,
    fun i z m => ?_, by simp⟩
  · have d : DifferentiableAt ℝ (fun z => V₀.subtypeL (h i z)) z := (V₀.subtypeL.restrictScalars ℝ).differentiableAt.comp z (Solve.diff sh m)
    refine (differentiableAt_iff_dbar.2 ⟨(df m).sub d, (dbar_sub (df m) d).trans ?_⟩).differentiableWithinAt
    rw [dbar_map _ (Solve.diff sh m), dh i z m, ← hw i z m]; exact sub_self _
  · simpa [mul_left_comm δ, mul_assoc] using bh i z m

end PCurvatureTheory
