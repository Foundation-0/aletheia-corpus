import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.SpanTaylorDomination

open Metric Filter Topology
open scoped Pointwise

noncomputable section

def SpanTaylorCoeff {N : ℕ} (g : Fin N → ℂ → ℂ) (l : ℕ) (p : ℂ × (Fin N → ℂ)) : ℂ :=
  ∑ j, p.2 j * aC l (g j) p.1

def TaylorCoeffNormSum {N : ℕ} (g : Fin N → ℂ → ℂ) (μ : ℕ) (p : ℂ × (Fin N → ℂ)) : ℝ :=
  ∑ l ∈ Finset.range (μ + 1), ‖SpanTaylorCoeff g l p‖

theorem diff_comb {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (v : Fin N → ℂ) :
    DifferentiableOn ℂ (fun u => ∑ j, v j * g j u) Ω :=
  DifferentiableOn.fun_sum (fun j _ => (hg j).const_mul (v j))

theorem aC_lin {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (v : Fin N → ℂ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    aC l (fun u => ∑ j, v j * g j u) ζ = ∑ j, v j * aC l (g j) ζ := by
  have hc : ∀ j, ContDiffAt ℂ l (g j) ζ := fun j =>
    ((hg j).contDiffOn hΩ).contDiffAt (hΩ.mem_nhds hζ)
  unfold aC
  rw [iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hc j))]
  simp only [iteratedDeriv_const_mul (v _) (hc _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem cont_aC {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (j : Fin N) :
    ContinuousOn (fun ζ => aC l (g j) ζ) Ω := by
  have h := ((hg j).analyticOnNhd hΩ).iterated_deriv l
  simp only [aC, iteratedDeriv_eq_iterate, smul_eq_mul]
  exact continuousOn_const.mul h.continuousOn

theorem continuousOn_spanTaylorCoeff {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) :
    ContinuousOn (SpanTaylorCoeff g l) (Ω ×ˢ Set.univ) := by
  unfold SpanTaylorCoeff
  apply continuousOn_finsetSum
  intro j _
  refine ((continuous_apply j).comp continuous_snd).continuousOn.mul ?_
  exact (cont_aC g Ω hΩ hg l j).comp continuousOn_fst (fun p hp => hp.1)

theorem cont_Hf {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (μ : ℕ) :
    ContinuousOn (TaylorCoeffNormSum g μ) (Ω ×ˢ Set.univ) := by
  unfold TaylorCoeffNormSum
  apply continuousOn_finsetSum
  intro l _
  exact (continuousOn_spanTaylorCoeff g Ω hΩ hg l).norm

theorem exists_aC_ne {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (hne : ∃ u ∈ Ω, f u ≠ 0) {ζ : ℂ} {r : ℝ}
    (hb : ball ζ r ⊆ Ω) (hr : 0 < r) : ∃ l, aC l f ζ ≠ 0 := by
  by_contra h
  push_neg at h
  have hd : ∀ n, iteratedDeriv n f ζ = 0 := by
    intro n
    have h1 := h n
    unfold aC at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    · exact h2
  have hz : ∀ z ∈ ball ζ r, f z = 0 := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono hb)]
    simp [hd]
  have hev : f =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [ball_mem_nhds ζ hr] with z hz' using hz z hz'
  have h0 := (hf.analyticOnNhd hΩ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected (hb (mem_ball_self hr)) hev
  obtain ⟨u, hu, hfu⟩ := hne
  exact hfu (h0 hu)

theorem core {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (S : Set (Fin N → ℂ)) (hS : IsCompact S)
    (hSn : ∀ v ∈ S, ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) :
    ∃ (μ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ζ ∈ K, ∀ v ∈ S, ∃ l ≤ μ, δ ≤ ‖SpanTaylorCoeff g l (ζ, v)‖ := by
  have hKΩ : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let O : ℕ → Set (ℂ × (Fin N → ℂ)) := fun μ => (Ω ×ˢ Set.univ) ∩ TaylorCoeffNormSum g μ ⁻¹' Set.Ioi 0
  have hO : ∀ μ, IsOpen (O μ) := fun μ =>
    (cont_Hf g Ω hΩ hg μ).isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
  have hmono : Monotone O := by
    intro a b hab p hp
    refine ⟨hp.1, ?_⟩
    have h1 : TaylorCoeffNormSum g a p ≤ TaylorCoeffNormSum g b p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => norm_nonneg _)
    exact lt_of_lt_of_le hp.2 h1
  have hcov : K ×ˢ S ⊆ ⋃ μ, O μ := by
    rintro ⟨ζ, v⟩ ⟨hζ, hv⟩
    obtain ⟨l, hl⟩ := exists_aC_ne hΩ hc (diff_comb g Ω hg v) (hSn v hv) (hb ζ hζ)
      (by linarith)
    rw [aC_lin g Ω hΩ hg l v (hKΩ hζ)] at hl
    refine Set.mem_iUnion.2 ⟨l, ⟨hKΩ hζ, trivial⟩, ?_⟩
    show 0 < TaylorCoeffNormSum g l (ζ, v)
    have h2 : 0 < ‖SpanTaylorCoeff g l (ζ, v)‖ := norm_pos_iff.2 hl
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l' => ‖SpanTaylorCoeff g l' (ζ, v)‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ l))
  obtain ⟨μ, hμ⟩ := (hK.prod hS).elim_directed_cover O hO hcov hmono.directed_le
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | hne
  · refine ⟨μ, 1, one_pos, fun ζ hζ v hv => ?_⟩
    have h3 : (ζ, v) ∈ K ×ˢ S := Set.mk_mem_prod hζ hv
    rw [he] at h3
    exact absurd h3 (Set.notMem_empty _)
  obtain ⟨p0, hp0, hmin⟩ := (hK.prod hS).exists_isMinOn hne
    ((cont_Hf g Ω hΩ hg μ).mono (Set.prod_mono hKΩ (Set.subset_univ _)))
  have hpos : 0 < TaylorCoeffNormSum g μ p0 := (hμ hp0).2
  refine ⟨μ, TaylorCoeffNormSum g μ p0 / (μ + 1), by positivity, fun ζ hζ v hv => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : TaylorCoeffNormSum g μ (ζ, v) < TaylorCoeffNormSum g μ p0 := by
    calc TaylorCoeffNormSum g μ (ζ, v) = ∑ l ∈ Finset.range (μ + 1), ‖SpanTaylorCoeff g l (ζ, v)‖ := rfl
      _ < ∑ _l ∈ Finset.range (μ + 1), TaylorCoeffNormSum g μ p0 / (μ + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
            (fun l hl => hcon l (by simp at hl; omega))
      _ = TaylorCoeffNormSum g μ p0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  exact absurd (isMinOn_iff.1 hmin _ (Set.mk_mem_prod hζ hv)) (not_le.2 h1)

theorem bound_exists {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ K, ∀ t ∈ closedBall ζ ρ, ∀ v : Fin N → ℂ,
      ‖∑ j, v j * g j t‖ ≤ ‖v‖ * B := by
  have hK' : IsCompact (K + closedBall (0 : ℂ) ρ) := hK.add (isCompact_closedBall 0 ρ)
  have hK'Ω : K + closedBall (0 : ℂ) ρ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, w, hw, rfl⟩
    apply hb ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => ∑ j, ‖g j x‖)
    (continuousOn_finsetSum _ (fun j _ => ((hg j).continuousOn.mono hK'Ω).norm))
  refine ⟨max C 0, le_max_right _ _, fun ζ hζ t ht v => ?_⟩
  have htK : t ∈ K + closedBall (0 : ℂ) ρ := by
    refine ⟨ζ, hζ, t - ζ, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact ht
  have h1 := hC t htK
  rw [Real.norm_eq_abs] at h1
  calc ‖∑ j, v j * g j t‖ ≤ ∑ j, ‖v j * g j t‖ := norm_sum_le _ _
    _ = ∑ j, ‖v j‖ * ‖g j t‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖v‖ * ‖g j t‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _))
    _ = ‖v‖ * ∑ j, ‖g j t‖ := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h1.trans (le_max_left _ _))) (norm_nonneg _)

theorem taylor_domination_on_subspace {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (C : Submodule ℂ (Fin N → ℂ))
    (hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0) :
    ∃ (μ : ℕ) (κ : ℝ), 1 ≤ κ ∧ ∀ c ∈ C, c ≠ 0 → ∀ ζ ∈ K, ∃ l ≤ μ,
      aC l (fun u => ∑ j, c j * g j u) ζ ≠ 0 ∧
      (∀ t ∈ closedBall ζ ρ,
        ‖∑ j, c j * g j t‖ ≤ κ * ‖aC l (fun u => ∑ j, c j * g j u) ζ‖ * ρ ^ l) ∧
      ‖c‖ ≤ κ * ‖aC l (fun u => ∑ j, c j * g j u) ζ‖ := by
  have hKΩ : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  have hS : IsCompact (sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ))) :=
    (isCompact_sphere 0 1).inter_right C.closed_of_finiteDimensional
  have hSn : ∀ v ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)),
      ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0 := by
    rintro v ⟨hv1, hv2⟩
    refine hC v hv2 ?_
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨μ, δ, hδ, hμ⟩ := core g Ω K ρ hΩ hc hg hK hρ hb _ hS hSn
  obtain ⟨B, hB0, hB⟩ := bound_exists g Ω K ρ hg hK hρ hb
  have hρμ : 0 < ρ ^ μ := pow_pos hρ μ
  have hk1 : 0 ≤ 1 / δ := by positivity
  have hk2 : 0 ≤ B / (δ * ρ ^ μ) := by positivity
  refine ⟨μ, 1 + 1 / δ + B / (δ * ρ ^ μ), by linarith, ?_⟩
  intro c hcC hc0 ζ hζ
  have hlam : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hlamC : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℂ, c' = ((‖c‖ : ℝ) : ℂ)⁻¹ • c := ⟨_, rfl⟩
  have hc'S : c' ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)) := by
    refine ⟨?_, hc' ▸ C.smul_mem _ hcC⟩
    rw [mem_sphere_zero_iff_norm, hc', norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlam]
    field_simp
  have hcc' : c = ((‖c‖ : ℝ) : ℂ) • c' := by rw [hc', smul_inv_smul₀ hlamC]
  obtain ⟨l, hlμ, hl⟩ := hμ ζ hζ c' hc'S
  have haC : aC l (fun u => ∑ j, c j * g j u) ζ =
      ((‖c‖ : ℝ) : ℂ) * ∑ j, c' j * aC l (g j) ζ := by
    rw [aC_lin g Ω hΩ hg l c (hKΩ hζ)]
    conv_lhs => rw [hcc']
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : ‖aC l (fun u => ∑ j, c j * g j u) ζ‖ = ‖c‖ * ‖SpanTaylorCoeff g l (ζ, c')‖ := by
    rw [haC, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    rfl
  have ha : 0 < ‖SpanTaylorCoeff g l (ζ, c')‖ := lt_of_lt_of_le hδ hl
  refine ⟨l, hlμ, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    have : 0 < ‖c‖ * ‖SpanTaylorCoeff g l (ζ, c')‖ := mul_pos hlam ha
    linarith
  · intro t ht
    have h1 := hB ζ hζ t ht c
    rw [hnorm]
    have hρl : ρ ^ μ ≤ ρ ^ l := pow_le_pow_of_le_one hρ.le hρ1 hlμ
    have hkB : B / (δ * ρ ^ μ) ≤ 1 + 1 / δ + B / (δ * ρ ^ μ) := by linarith
    have h2 : B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ = ‖c‖ * B := by
      field_simp
    calc ‖∑ j, c j * g j t‖ ≤ ‖c‖ * B := h1
      _ = B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ := h2.symm
      _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * (‖c‖ * ‖SpanTaylorCoeff g l (ζ, c')‖) * ρ ^ l := by
          apply mul_le_mul _ hρl hρμ.le (by positivity)
          exact mul_le_mul hkB (mul_le_mul_of_nonneg_left hl hlam.le) (by positivity)
            (by linarith)
  · rw [hnorm]
    have h3 : 1 ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖SpanTaylorCoeff g l (ζ, c')‖ := by
      calc (1 : ℝ) = 1 / δ * δ := by field_simp
        _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖SpanTaylorCoeff g l (ζ, c')‖ :=
            mul_le_mul (by linarith) hl hδ.le (by linarith)
    nlinarith

end

end ZilberPinkModularCurves.A.SpanTaylorDomination

namespace ZilberPinkModularCurves.A

open Metric Filter Topology

theorem taylorDominationCompact_holds : TaylorDominationCompact := by
  intro N g Ω K ρ hΩ hc hg hK hρ hρ1 hb
  have hKΩ : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let T : (Fin N → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v u => ∑ j, v j * g j u
      map_add' := fun v w => by
        funext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c hcC hc0
    by_contra h
    push_neg at h
    have hker : c ∈ LinearMap.ker T := LinearMap.mem_ker.2 (funext fun u => h u.1 u.2)
    have h5 : c ∈ LinearMap.ker T ⊓ C := ⟨hker, hcC⟩
    rw [hWC.inf_eq_bot, Submodule.mem_bot] at h5
    exact hc0 h5
  obtain ⟨μ, κ, hκ, hmain⟩ := SpanTaylorDomination.taylor_domination_on_subspace g Ω K ρ hΩ hc hg hK hρ hρ1 hb C hC
  refine ⟨μ, κ, fun v hv ζ hζ => ?_⟩
  obtain ⟨w, hw, c, hcC, hwc⟩ : ∃ w ∈ LinearMap.ker T, ∃ c ∈ C, w + c = v :=
    Submodule.mem_sup.1 (by rw [hWC.sup_eq_top]; exact Submodule.mem_top)
  have hfw : ∀ u ∈ Ω, ∑ j, w j * g j u = 0 := fun u hu =>
    congrFun (LinearMap.mem_ker.1 hw) ⟨u, hu⟩
  have heq : ∀ u ∈ Ω, ∑ j, v j * g j u = ∑ j, c j * g j u := by
    intro u hu
    rw [← hwc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hfw u hu, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu, hne⟩ := hv
    apply hne
    rw [heq u hu]
    simp
  obtain ⟨l, hlμ, hne, hbd, -⟩ := hmain c hcC hc0 ζ hζ
  have hev : (fun u => ∑ j, v j * g j u) =ᶠ[𝓝 ζ] (fun u => ∑ j, c j * g j u) := by
    filter_upwards [hΩ.mem_nhds (hKΩ hζ)] with u hu using heq u hu
  have haeq : aC l (fun u => ∑ j, v j * g j u) ζ = aC l (fun u => ∑ j, c j * g j u) ζ := by
    unfold aC
    rw [hev.iteratedDeriv_eq l]
  refine ⟨hκ, (SpanTaylorDomination.diff_comb g Ω hg v).mono (hb ζ hζ), l, hlμ, haeq ▸ hne, fun t ht => ?_⟩
  show ‖∑ j, v j * g j t‖ ≤ _
  rw [haeq, heq t (hb ζ hζ (closedBall_subset_ball (by linarith) ht))]
  exact hbd t ht

theorem taylorDominationSpan_holds : A1b := by
  intro N g Ω K ρ hΩ hc hg hK hρ hρ1 hb hli
  have hC : ∀ c ∈ (⊤ : Submodule ℂ (Fin N → ℂ)), c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c _ hc0
    by_contra h
    push_neg at h
    apply hc0
    have h6 := Fintype.linearIndependent_iff.1 hli c (by
      funext u
      rw [Finset.sum_apply]
      simpa using h u u.2)
    funext j
    exact h6 j
  obtain ⟨μ, κ, hκ, hmain⟩ := SpanTaylorDomination.taylor_domination_on_subspace g Ω K ρ hΩ hc hg hK hρ hρ1 hb ⊤ hC
  refine ⟨μ, κ, fun v ζ hζ => ?_⟩
  by_cases hv : v = 0
  · refine ⟨fun h => absurd hv h, 0, Nat.zero_le _, ?_⟩
    rw [hv, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · obtain ⟨l, hlμ, hne, hbd, hn⟩ := hmain v Submodule.mem_top hv ζ hζ
    exact ⟨fun _ => ⟨hκ, (SpanTaylorDomination.diff_comb g Ω hg v).mono (hb ζ hζ), l, hlμ, hne, hbd⟩,
      l, hlμ, hn⟩

end ZilberPinkModularCurves.A
