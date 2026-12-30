import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma kap_le_five {u : ℂ} (hre : |u.re| ≤ 1) (him : 1 ≤ u.im) :
    0 ≤ kap u ∧ kap u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have hre2 : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp hre
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [kap, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 him) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma actV_inv_actV (j2g : J2g) {g : ℕ} {γ : Sp g} {v : SymmetricCoordinateSpace g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : actV γ⁻¹ (actV γ v) = v := by
  have h := (((j2g g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (j2g g v).1] at h
  exact h.symm

private lemma actV_actV_inv (j2g : J2g) {g : ℕ} {γ : Sp g} {v : SymmetricCoordinateSpace g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : actV γ (actV γ⁻¹ v) = v := by
  have h := actV_inv_actV j2g (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem logarithmicGrowthImplication_holds : LogarithmicGrowthImplication := by
  intro j2g c2e k3 g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨Cφ, hCφ0, hCφ⟩ := hφ.grow
  have hI : I ∈ UpperHalfPlaneSet₃ := by simp [UpperHalfPlaneSet₃]
  obtain ⟨r, hr, 𝓑, h𝓑fin, h𝓑, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! Ck hCk using k3 g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ h𝓑fin.toFinset, |Ck (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ h𝓑fin.toFinset, |Ck (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨Cφ * Real.log A + 3 * Cφ, fun u hre him q hq => ?_⟩
  have hu : u ∈ UpperHalfPlaneSet₃ := show 0 < u.im by linarith
  obtain ⟨β, hβan, hβu, hβS⟩ := c2e g d e h S Γ hS f hf hfh u hu q hq
  subst hβu
  have descentField1 : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, hσI⟩ := hcov _ (hβS I hI) descentField1
  have hσI' : β I = actF γ (σ (f I)) := hσI
  have hγi : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ UpperHalfPlaneSet₃, (f v, actF γ⁻¹ (β v)) ∈ S := fun v hv => hS.stable _ hγi _ (hβS v hv)
  have hσS : (f I, σ (f I)) ∈ S := (h𝓑 σ hσ).2 _ descentField1
  have hbase : actV γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [hσI']
    exact actV_inv_actV j2g ((hS.mem _ hσS).2 γ hγ)
  let α : ℂ → SymmetricCoordinateSpace g' := fun v => X.pr (actV γ⁻¹ (β v).1)
  have hαan : AnalyticOnNhd ℂ α UpperHalfPlaneSet₃ := by
    intro v hv
    have hden := (hS.mem _ (hβS v hv)).2 _ hγi
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (hβan v hv)
    have ha : AnalyticAt ℂ (actV γ⁻¹) (β v).1 := ((j2g g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => actV γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (actV γ⁻¹ (β v).1) := (X.an _ (hS' v hv)).1
    exact hp.comp (f := fun y => actV γ⁻¹ (β y).1) hc
  have hαmaps : Set.MapsTo α UpperHalfPlaneSet₃ (HS g') := fun v hv => (X.an _ (hS' v hv)).2
  have hv0 : X.pr (σ (f I)).1 ∈ HS g' := (X.an _ hσS).2
  have hαI : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have hJ := hCk _ hv0 α hαan hαmaps hαI u hu
  have hφq : φ (X.pr (β u).1) = φ (α u) := by
    have hq1 : actV γ (actV γ⁻¹ (β u).1) = (β u).1 :=
      actV_actV_inv j2g ((hS.mem _ hq).2 _ hγi)
    have he := X.equi ⟨γ, hγ⟩ (f u, actF γ⁻¹ (β u)) (hS' u hu)
    dsimp only [actF] at he
    rw [hq1] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (hαmaps hu)
  obtain ⟨hk0, hk5⟩ := kap_le_five hre him
  have hy : 0 < u.im := hu
  have hCσ : |Ck (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ h𝓑fin.toFinset, |Ck (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |Ck (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (h𝓑fin.mem_toFinset.2 hσ)
  have hy3 : 1 ≤ u.im ^ 3 := one_le_pow₀ him
  have hbound : ∀ i j, |SiegelComplexStructureOfCoords (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have hk3 : kap u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ hk0 hk5 3
    have h1 : Ck (X.pr (σ (f I)).1) * kap u ^ 3 ≤ |Ck (X.pr (σ (f I)).1)| * kap u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hk0 3)
    have h2 : |Ck (X.pr (σ (f I)).1)| * kap u ^ 3 ≤ |Ck (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left hk3 (abs_nonneg _)
    have h3 : |Ck (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ h𝓑fin.toFinset, |Ck (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |SiegelComplexStructureOfCoords (α u) i j| ≤ Ck (X.pr (σ (f I)).1) * kap u ^ 3 := hJ i j
      _ ≤ |Ck (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have hφα := hCφ (α u) (hαmaps hu) _ hX2 hbound
  have hlog : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlogy : 0 ≤ Real.log u.im := Real.log_nonneg him
  rw [hφq]
  rw [hlog] at hφα
  nlinarith [mul_nonneg (mul_nonneg hCφ0 hlogA) hlogy]

end SiegelZilberPink.AxSchanuelOnArc
