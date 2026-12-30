import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements
import ZilberPink.ModularCurves.Analysis.CoverGrouping
import ZilberPink.ModularCurves.Analysis.TaylorEstimates
import ZilberPink.ModularCurves.Analysis.DominantTerm
import ZilberPink.ModularCurves.Analysis.ZeroCount
import ZilberPink.ModularCurves.Analysis.MinimumModulus
import ZilberPink.ModularCurves.Analysis.GridCover
import ZilberPink.ModularCurves.Analysis.FlatEstimate
import ZilberPink.ModularCurves.Analysis.ZeroSet
import ZilberPink.ModularCurves.Analysis.DyadicShellCount
import ZilberPink.ModularCurves.Analysis.DyadicShell

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.FlatTaylorEstimate

open Metric

set_option maxHeartbeats 400000 in
theorem exists_cover_ball_log_bound (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (ζ0 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball ζ0 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball ζ0 (theta μ κ * ρ), TaylorDomination μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball ζ0 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov c r η (ball ζ0 (theta μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have hσ0 := sig_pos μ
  have hσ2 := sig_le μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set Zc : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set Kc : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set Bc : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set Q0 : ℝ := 100 / sig μ ^ 2 with hQ0
  have hZc1 : 1 ≤ Zc := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have hKc0 : 0 ≤ Kc := by positivity
  have hBc0 : 0 ≤ Bc := by positivity
  have hQ00 : 0 ≤ Q0 := by positivity
  refine ⟨Zc * (1 + Kc + Bc * Q0), ?_⟩
  intro ι _ J _ c ζ0 ρ r η hp hm hρ hent hnz hr hr4 hη hη4
  have hθ : 0 < theta μ κ := theta_pos μ κ hκ
  have hθ1 : theta μ κ ≤ 1 / (16 * κ) := theta_le μ κ hκ
  have hθ16 : theta μ κ ≤ 1 / 16 := hθ1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := theta μ κ with hθdef
  have hX := one_le_log_inv hη hη4
  have hR := sixteen_le_inv_sq hr hr4
  set X := Real.log (1 / η) with hXdef
  set R2 := r⁻¹ ^ 2 with hR2
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball ζ0 (3 * ρ), c a z α = 0
  have hTDP : ∀ a α, P a α → ∀ ζ ∈ ball ζ0 (θ * ρ), TaylorDomination μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (hent a α).resolve_left h
  have hzero : ∀ a α, ¬ P a α → ∀ z ∈ ball ζ0 (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have hsub3 : ball ζ0 (θ * ρ) ⊆ ball ζ0 (3 * ρ) := ball_subset_ball (by nlinarith)
  have hsubB : ball ζ0 (θ * ρ / 2) ⊆ ball ζ0 (θ * ρ) := ball_subset_ball (by nlinarith)
  have hnzP : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨ZF, hζ0Z, hZball, hZcard, hZzero⟩ := zero_finset c P μ κ ρ ζ0 hρ
    (fun a α h => hTDP a α h ζ0 (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have hZc' : (ZF.card : ℝ) ≤ Zc := by
    refine hZcard.trans ?_
    rw [hZc]
    nlinarith
  have hne : ZF.Nonempty := ⟨ζ0, hζ0Z⟩
  choose near hnearZ hnearmin using fun u : ℂ => ZF.exists_min_image (fun z => ‖u - z‖) hne
  have hdd : ∀ u ∈ ball ζ0 (θ * ρ / 2), u ∉ ZF →
      0 < ‖u - near u‖ ∧ ‖u - near u‖ < θ * ρ / 2 := by
    intro u hu hZ
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => hZ (h ▸ hnearZ u)), ?_⟩
    refine lt_of_le_of_lt (hnearmin u ζ0 hζ0Z) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have hL8 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have hL1 : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have hNf : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let bb : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖taylorCoeffTuple (c a) (P a) l ζ‖
  let Gd : ℂ → Prop := fun u => ∀ a, Good (bb (near u) a) Nf L (Real.log ‖u - near u‖)
  let Flat : Set ℂ := {u | u ∈ ball ζ0 (θ * ρ / 2) ∧ u ∉ ZF ∧ 4 * κ * ‖u - near u‖ ≤ η * ρ ∧ Gd u}
  let Shell : Set ℂ :=
    {u | u ∈ ball ζ0 (θ * ρ / 2) ∧ u ∉ ZF ∧ ¬ (4 * κ * ‖u - near u‖ ≤ η * ρ ∧ Gd u)}
  have hcov : ball ζ0 (θ * ρ / 2) ⊆ ((↑ZF : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases hZ : u ∈ ZF
    · exact Or.inl (Or.inl hZ)
    by_cases hF : 4 * κ * ‖u - near u‖ ≤ η * ρ ∧ Gd u
    · exact Or.inl (Or.inr ⟨hu, hZ, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, hZ, hF⟩
  have cZ : Cov c r η (↑ZF : Set ℂ) Zc := by
    refine cov_of_fintype c r η (K := ZF) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact hZc'
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : Good (bb (near u) a) Nf L (Real.log ‖u - near u‖) then Classical.choose h else 0
  have hflat : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - near u) ^ (kf u a : ℕ) • taylorCoeffTuple (c a) (P a) (kf u a) (near u)‖ ≤
        η * (‖taylorCoeffTuple (c a) (P a) (kf u a) (near u)‖ * ‖u - near u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖taylorCoeffTuple (c a) (P a) (kf u a) (near u)‖ := by
    rintro u ⟨hu, hZ, hdη, hG⟩ a
    obtain ⟨hd0, hdθ⟩ := hdd u hu hZ
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖taylorCoeffTuple (c a) (P a) l (near u)‖ * ‖u - near u‖ ^ (l : ℕ) ≤
          ‖taylorCoeffTuple (c a) (P a) (kf u a) (near u)‖ * ‖u - near u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [bb, Nf, exp_natCast_log _ hd0] at this
      exact this
    have hnear := hZball _ (hnearZ u)
    have hdρ : ‖u - near u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨flat_estimate_taylorCoeffTuple (c a) (P a) μ κ ρ L η (near u) u (kf u a) hρ hη hL1 hLμ hd0 hdρ hdη hκ
      (fun α hP => hTDP a α hP (near u) hnear)
      (fun α hP => hzero a α hP u (hsub3 (hsubB hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := hnzP a
    obtain ⟨-, -, l0, hl0, hne0, -⟩ := hTDP a α hP (near u) hnear
    have hT0 : 0 < ‖taylorCoeffTuple (c a) (P a) l0 (near u)‖ := by
      refine norm_pos_iff.2 fun h => hne0 ?_
      rw [← taylorCoeffTuple_of (c a) (P a) l0 (near u) α hP, h]
      rfl
    by_cases hlk : (⟨l0, Nat.lt_succ_of_le hl0⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact hT0
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖taylorCoeffTuple (c a) (P a) l0 (near u)‖ * ‖u - near u‖ ^ l0 := by positivity
      by_contra hT
      have : ‖taylorCoeffTuple (c a) (P a) (kf u a) (near u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : Cov c r η Flat (Zc * Kc * 1) := by
    refine cov_group c r η Flat (fun u => (near u, kf u)) (ZF ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨hnearZ u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul hZc' _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply cov_one
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (near u, kf u) = (ζ, k)} with he | ⟨u1, hu1, hu1f⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at hu1f
    let T : ∀ a, J a → ℂ := fun a => taylorCoeffTuple (c a) (P a) (k a) ζ
    have hParameterPos : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (hflat u1 hu1 a).2
      rw [hu1f.1, hu1f.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hParameterPos a),
        inv_mul_cancel₀ (hParameterPos a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hParameterPos a),
        inv_mul_cancel₀ (hParameterPos a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (hflat u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨hd0, -⟩ := hdd u huF.1 huF.2.1
      rw [huf.1] at hd0
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hd0)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hParameterPos a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hParameterPos a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos hd0 _) (hParameterPos a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose cen descentField1 using fun (ζ : ℂ) (a : ι) =>
    dominanceExceptionalIntervals_holds (Fin (μ + 1)) (bb ζ a) Nf L (fun i => norm_nonneg _) hNf (by linarith)
  obtain ⟨I0, hI0, hI0m⟩ := int_count (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) hlog2
  choose Ij hIj hIjm using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    int_count (Real.log 2) (cen ζ x.1 x.2 - Real.log L) (cen ζ x.1 x.2 + Real.log L) hlog2
  let Snu : ℂ → Finset ℤ := fun ζ => I0 ∪ Finset.univ.biUnion (Ij ζ)
  have hSnu : ∀ ζ, ((Snu ζ).card : ℝ) ≤ Bc * X := by
    intro ζ
    have hA := num_A θ κ ρ η hκ hθ hθ1 hρ hη hX
    have hB : ∀ x, ((Ij ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (hIj ζ x).trans (num_B μ η L _ hη hL1 hL hX)
    have h := card_union_biUnion_le I0 (Ij ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have h8 : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have h9 := mul_le_mul_of_nonneg_right hcard h8
    show ((I0 ∪ Finset.univ.biUnion (Ij ζ)).card : ℝ) ≤ Bc * X
    rw [hBc]
    nlinarith
  let fS : ℂ → ℂ × ℤ := fun u => (near u, ⌊Real.log ‖u - near u‖ / Real.log 2⌋)
  have cS : Cov c r η Shell (Zc * (Bc * X) * (100 / sig μ ^ 2 * R2)) := by
    refine cov_group c r η Shell fS (ZF.biUnion fun ζ => (Snu ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, hZ, hnot⟩
      obtain ⟨hd0, hdθ⟩ := hdd u hu hZ
      refine Finset.mem_biUnion.2 ⟨near u, hnearZ u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - near u‖ ≤ η * ρ
      · have hG : ¬ Gd u := fun hG => hnot ⟨hA, hG⟩
        simp only [Gd, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := descentField1 (near u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          hIjm (near u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have hκ0 : 0 < κ := by linarith
        refine Finset.mem_union_left _ (hI0m _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log hd0 hdθ.le
    · have h1 : (ZF.biUnion fun ζ => (Snu ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ ZF, (Snu ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((ZF.biUnion fun ζ => (Snu ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ ZF, ((Snu ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => hSnu ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hZc' (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine shell_fibre c P μ κ ρ r η (Real.exp (ν * Real.log 2)) ζ0 ζ ZF near _ hρ hθ hθ16 hr
        hr4 hη (Real.exp_pos _) hTDP hzero hnzP hZzero hnearmin ?_
      rintro u ⟨⟨hu, hZ, -⟩, huf⟩
      simp only [fS, Prod.mk.injEq] at huf
      obtain ⟨hd0, hdθ⟩ := hdd u hu hZ
      have h1 := Int.floor_le (Real.log ‖u - near u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - near u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 hd0 hdθ
      rw [le_div_iff₀ hlog2] at h1
      rw [div_lt_iff₀ hlog2] at h2
      refine ⟨hu, huf.1, ?_, ?_, hdθ⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log hd0
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log hd0).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have hall := cov_union_two c r η (cov_union_two c r η cZ cF) cS
  refine cov_mono_set c r η hall hcov ?_
  have hRX : 1 ≤ R2 * X := by nlinarith
  have e1 : Zc + Zc * Kc * 1 + Zc * (Bc * X) * (100 / sig μ ^ 2 * R2) =
      Zc * (1 + Kc) + Zc * Bc * Q0 * (R2 * X) := by
    rw [hQ0]
    ring
  rw [e1]
  have h1 : Zc * (1 + Kc) ≤ Zc * (1 + Kc) * (R2 * X) :=
    le_mul_of_one_le_right (by positivity) hRX
  calc _ ≤ Zc * (1 + Kc) * (R2 * X) + Zc * Bc * Q0 * (R2 * X) := by linarith
    _ = Zc * (1 + Kc + Bc * Q0) * R2 * X := by ring

end ZilberPinkModularCurves.A.FlatTaylorEstimate

namespace ZilberPinkModularCurves.A

open Metric ZilberPinkModularCurves.A.FlatTaylorEstimate

theorem localCover_holds : ZilberPinkModularCurves.A.A6 := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact exists_cover_ball_log_bound μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c ζ0 ρ r η hp hm hρ hent hnz hr hr4 hη hη4
  have hX := one_le_log_inv hη hη4
  have hR := sixteen_le_inv_sq hr hr4
  by_cases hθ : 0 < theta μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases hent a α with h | h
      · exact hc (h z hz)
      · exact hκ (h ζ0 (mem_ball_self (mul_pos hθ hρ))).1⟩
    have hcl : Class c r η (ball ζ0 (theta μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine cov_mono_set c r η (cov_one c r η (Or.inl hcl)) le_rfl ?_
    nlinarith
  · have he : ball ζ0 (theta μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have hθ' := not_lt.1 hθ
      nlinarith
    rw [he]
    refine cov_mono_set c r η (cov_empty c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end ZilberPinkModularCurves.A
