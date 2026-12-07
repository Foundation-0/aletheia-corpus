import Solution.AppendixA1_IlluminationEquiv
import Solution.Section3_1_CurveCovering
import Solution.Section3_2_ShadowBoundary
import Solution.Section3_3_JohnMeanWidth
import Solution.Section3_4_PolyhedralCrofton

open Set Metric Finset Filter
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

/-!
# Subsection 3.5: Putting Everything Together (`03/`, pp. 14–15)

Formalizes Subsection 3.5 (`\seclab{main-proof}`, lines 947–990) of
Aiger–Har-Peled–Žužić (`03/hadwiger_3d.tex`), assembling **Theorem 1.1**
(`hadwiger_main_theorem`) by routing directly through every mathematical component of the paper:
1. **Affine-cube case (`IsAffineCube K`, lines 951–954)**:
   - **Observation 2.17** (`obs_affineCube_coveringNumber_eq_eight`) gives `c(K) = 8`, and
   - **Proposition 2.15** (`prop_equiv_illumination` `(i) ↔ (ii)`) upgrades `c(K) = 8` to a single
     uniform homothety ratio `λ ∈ (0, 1)`.
2. **Non-affine-cube case (`¬ IsAffineCube K`, lines 956–989)**:
   - **Fact 2.16** (`fact_coveringNumber_affine_invariant`, `prop215_ii_affine_iff`) and
     `exists_john_position` normalize `K` by an invertible affine transformation so that
     `0 ∈ int(K̃)` and `Δ̃ = ½(K̃ - K̃)` is in John's position (`B³ ⊆ Δ̃`).
   - **Theorem 3.6** (`theorem_mean_width_john_rigidity`) gives `w̄(Δ̃) < 3`.
   - **Theorem 3.11** (`theorem_short_shadow_boundary`) gives `ξ ∈ F(K̃)` with
     `L = |sh(K̃, ξ)|_{Δ̃} < 12`.
   - **Observation 3.3** (`obs_shadow_curve_and_length`) gives the polar simple closed
     parameterization `γ_ξ : [0, 2π] → sh(K̃, ξ)` (bijective on `[0, 2π)`, so `γ_ξ(0) ≠ γ_ξ(π)` and
     `0 < L < 12`).
   - Continuity and additivity of cumulative `Δ̃`-length `V(θ) = |γ_ξ[0, θ]|_{Δ̃}`
     (`cLength_continuousOn`, `cLength_add`) and the Intermediate Value Theorem yield
     `0 = s₀ < s₁ < s₂ < s₃ < s₄ < s₅ < s₆ = 2π` with `V(s_i) = i L / 6` and
     `|γ_ξ[s_{i-1}, s_i]|_{Δ̃} = L / 6 < 2` for each `i ∈ [6]`.
   - **Lemma 3.1** (`lemma_curve_covering_short` — Helly-free polygonal chord proof) yields
     six nonzero vectors `u₁, …, u₆ ∈ ℝ³ \ {0}` illuminating `sh(K̃, ξ)`.
   - **Observation 3.2** (`obs_outside_shadow`) shows `u₇ = +ξ` and `u₈ = -ξ` illuminate
     `∂K̃ \ sh(K̃, ξ)`, so `u₁, …, u₈` illuminate `∂K̃`.
   - **Proposition 2.15** (`prop_equiv_illumination` `(iv) ↔ (ii)` and `(iv) ↔ CoveredByHomothets`)
     yields `c(K̃) ≤ 8` and a uniform-ratio covering by `8` homothets, pulled back to `K` by
     **Fact 2.16**.
-/

/-- **Theorem 1.1 (`\thmlab{main}`, Subsection 3.5, lines 950–990)**:
Every convex body `K ⊂ ℝ³` has covering number `c(K) ≤ 8` and can be covered by `8` smaller
positive homothets `λ K + v_1, …, λ K + v_8` with a single uniform ratio `λ ∈ (0, 1)`. -/
theorem hadwiger_main_theorem {K : Set R3} (hK : IsConvexBody K) :
    coveringNumber K ≤ 8 ∧ Prop215_ii K 8 := by
  by_cases hCube : IsAffineCube K
  · -- Case 1 (`IsAffineCube K`, lines 951–954): Observation 2.17 + Proposition 2.15.
    obtain ⟨_, hc_eq8, _⟩ := obs_affineCube_coveringNumber_eq_eight hCube
    have hcov8 : CoveredByHomothets K 8 := ((coveringNumber_eq_iff hK).mp hc_eq8).1
    have hprop_ii : Prop215_ii K 8 :=
      (prop_equiv_illumination hK (by omega : 1 ≤ 8)).1.mp hcov8.2
    exact ⟨hc_eq8.le, hprop_ii⟩
  · -- Case 2 (`¬ IsAffineCube K`, lines 956–989):
    -- Step 1: Affine normalization so `0 ∈ int(K̃)` and `Δ̃ = ½(K̃ - K̃)` is in John's position.
    obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
    obtain ⟨M, hJohn_raw⟩ := exists_john_position
      (centralSymmetral_isConvexBody hK) (zero_mem_interior_centralSymmetral hK)
    let b : R3 := -M.symm p₀
    let Ktilde : Set R3 := (fun x => M.symm x + b) '' K
    have hKtilde : IsConvexBody Ktilde := isConvexBody_image_affine hK M.symm b
    have h0_Ktilde : (0 : R3) ∈ interior Ktilde := by
      let φHomeo : R3 ≃ₜ R3 := M.symm.toHomeomorph.trans (Homeomorph.addRight b)
      have hint : interior Ktilde = φHomeo '' interior K := by
        change interior (φHomeo '' K) = φHomeo '' interior K
        exact (φHomeo.image_interior K).symm
      rw [hint]
      refine ⟨p₀, hp₀, ?_⟩
      change M.symm p₀ + (-M.symm p₀) = 0
      abel
    have hJohn : IsInJohnPosition (centralSymmetral Ktilde) := by
      rwa [centralSymmetral_image_affine K M.symm b]
    have hNotCube_tilde : ¬ IsAffineCube Ktilde :=
      fun h => hCube ((isAffineCube_image_affine_iff K M.symm b).mp h)
    -- Step 2: Theorem 3.6 gives `w̄(Δ̃) < 3`.
    have hmw_lt3 : meanWidth (centralSymmetral Ktilde) < 3 :=
      (theorem_mean_width_john_rigidity hKtilde hJohn).2.2.2 hNotCube_tilde
    -- Step 3: Theorem 3.11 gives `ξ ∈ F(K̃)` with `|sh(K̃, ξ)|_{Δ̃} < 12`.
    let Δtilde : Set R3 := centralSymmetral Ktilde
    have hΔtilde : IsConvexBody Δtilde := centralSymmetral_isConvexBody hKtilde
    have h0_Δtilde : (0 : R3) ∈ interior Δtilde := zero_mem_interior_centralSymmetral hKtilde
    obtain ⟨ξ, hξ, hlen_lt12⟩ :=
      theorem_short_shadow_boundary hKtilde h0_Ktilde hJohn.1 hmw_lt3
    -- Step 4: Polar parameterization `γ_ξ : [0, 2π] → sh(K̃, ξ)` from Observation 3.3,
    -- with `0 < L < 12` (`L = |sh(K̃, ξ)|_{Δ̃}`).
    let γ : ℝ → R3 := canonicalShadowCurve Ktilde ξ
    obtain ⟨hγ_cont, hγ_param, _, hγ_sb⟩ :=
      (obs_shadow_curve_and_length hKtilde h0_Ktilde hξ).2.2.2.1
        (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
    have hlen_cLength : cLength Δtilde γ 0 (2 * Real.pi) < 12 := hlen_lt12
    have hfin : cLength Δtilde γ 0 (2 * Real.pi) < ⊤ :=
      hlen_cLength.trans (by norm_num : (12 : ℝ≥0∞) < ⊤)
    let L : ℝ := (cLength Δtilde γ 0 (2 * Real.pi)).toReal
    have hL_ofReal : ENNReal.ofReal L = cLength Δtilde γ 0 (2 * Real.pi) :=
      ENNReal.ofReal_toReal hfin.ne
    have hL_lt12 : L < 12 := by
      have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
      have hlt := hlen_cLength
      rw [← hL_ofReal, h12] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 12)).mp hlt
    have hL_pos : 0 < L := by
      have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
      have hpi_mem : Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      have hγ_ne : γ 0 ≠ γ Real.pi := fun heq =>
        Real.pi_pos.ne (hγ_param.2.2.2.injOn h0_mem hpi_mem heq)
      have hdiff_ne : γ Real.pi - γ 0 ≠ 0 := sub_ne_zero.mpr hγ_ne.symm
      have hg_pos : 0 < gauge Δtilde (γ Real.pi - γ 0) :=
        gauge_pos_of_ne_zero hΔtilde h0_Δtilde hdiff_ne
      let t2 : Fin 2 → ℝ := ![0, Real.pi]
      have ht2_mono : Monotone t2 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [t2, Real.pi_pos.le] at hij ⊢
      have ht2_mem : ∀ i : Fin 2, t2 i ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        intro i
        fin_cases i
        · simp only [t2, Fin.zero_eta, Matrix.cons_val_zero]
          exact ⟨le_rfl, by positivity⟩
        · simp only [t2, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      have hsum_le := cLength_sum_le Δtilde γ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        ht2_mono ht2_mem
      simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, t2,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hsum_le
      have hle_L : gauge Δtilde (γ Real.pi - γ 0) ≤ L :=
        (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hsum_le
      exact lt_of_lt_of_le hg_pos hle_L
    -- Step 5: Cumulative `Δ̃`-length `V(θ) = |γ_ξ[0, θ]|_{Δ̃}` on `[0, 2π]` and IVT subdivision
    -- `0 = s₀ < s₁ < s₂ < s₃ < s₄ < s₅ < s₆ = 2π` with `V(s_i) = i L / 6` (lines 966–976).
    let V : ℝ → ℝ := fun θ => (cLength Δtilde γ 0 θ).toReal
    obtain ⟨hV_cont, hV_mono⟩ := cLength_continuousOn hΔtilde h0_Δtilde
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hγ_cont.continuousOn hfin
    have hV0 : V 0 = 0 := by simp [V, cLength_self]
    have hV2pi : V (2 * Real.pi) = L := rfl
    have hex_s : ∀ k : Fin 7,
        if k.val = 0 then ∃ θ : ℝ, θ = 0 ∧ θ ∈ Set.Icc 0 (2 * Real.pi) ∧ V θ = (k.val : ℝ) * L / 6
        else if k.val = 6 then
          ∃ θ : ℝ, θ = 2 * Real.pi ∧ θ ∈ Set.Icc 0 (2 * Real.pi) ∧ V θ = (k.val : ℝ) * L / 6
        else ∃ θ : ℝ, θ ∈ Set.Icc 0 (2 * Real.pi) ∧ V θ = (k.val : ℝ) * L / 6 := by
      intro k
      split_ifs with hk0 hk6
      · refine ⟨0, rfl, ⟨le_rfl, by positivity⟩, ?_⟩
        rw [hV0, hk0]; norm_num
      · refine ⟨2 * Real.pi, rfl, ⟨by positivity, le_rfl⟩, ?_⟩
        rw [hV2pi, hk6]; push_cast; ring
      · have hk_le6 : (k.val : ℝ) ≤ 6 := by
          have : k.val ≤ 6 := by omega
          exact_mod_cast this
        have htarget : (k.val : ℝ) * L / 6 ∈ Set.Icc (V 0) (V (2 * Real.pi)) := by
          rw [hV0, hV2pi]
          refine ⟨by positivity, ?_⟩
          have : (k.val : ℝ) * L ≤ 6 * L := mul_le_mul_of_nonneg_right hk_le6 hL_pos.le
          linarith
        obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hV_cont htarget
        exact ⟨θ, hθ_mem, hθ_eq⟩
    let s : Fin 7 → ℝ := fun k =>
      if hk0 : k.val = 0 then 0
      else if hk6 : k.val = 6 then 2 * Real.pi
      else Classical.choose (by
        have h := hex_s k
        simp only [hk0, hk6, ↓reduceIte] at h
        exact h)
    have hs0 : s 0 = 0 := by simp [s]
    have hs6 : s 6 = 2 * Real.pi := by simp [s]
    have hs_spec : ∀ k : Fin 7, s k ∈ Set.Icc 0 (2 * Real.pi) ∧ V (s k) = (k.val : ℝ) * L / 6 := by
      intro k
      dsimp only [s]
      split_ifs with hk0 hk6
      · refine ⟨⟨le_rfl, by positivity⟩, ?_⟩
        rw [hV0, hk0]; norm_num
      · refine ⟨⟨by positivity, le_rfl⟩, ?_⟩
        rw [hV2pi, hk6]; push_cast; ring
      · exact Classical.choose_spec (by
          have h := hex_s k
          simp only [hk0, hk6, ↓reduceIte] at h
          exact h)
    have hs_strict : StrictMono s := by
      intro i j hij
      by_contra hnot
      push Not at hnot
      have hV_le : V (s j) ≤ V (s i) := hV_mono (hs_spec j).1 (hs_spec i).1 hnot
      rw [(hs_spec j).2, (hs_spec i).2] at hV_le
      have hij_r : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      have hlt_mul : (i.val : ℝ) * L < (j.val : ℝ) * L := mul_lt_mul_of_pos_right hij_r hL_pos
      linarith
    -- Subcurve additivity gives `|γ_ξ[s_{i-1}, s_i]|_{Δ̃} = L / 6 < 2` for each `i ∈ [6]`.
    have harc_len_lt2 : ∀ i : Fin 6,
        cLength Δtilde γ (s i.castSucc) (s i.succ) < 2 := by
      intro i
      have hs_le0 : 0 ≤ s i.castSucc := (hs_spec i.castSucc).1.1
      have hs_lt_i : s i.castSucc < s i.succ := hs_strict Fin.castSucc_lt_succ
      have hs_le2pi : s i.succ ≤ 2 * Real.pi := (hs_spec i.succ).1.2
      have hadd_total := cLength_add hΔtilde h0_Δtilde γ
        (hs_le0.trans hs_lt_i.le) hs_le2pi
      have hfin_succ : cLength Δtilde γ 0 (s i.succ) < ⊤ := by
        calc cLength Δtilde γ 0 (s i.succ)
            ≤ cLength Δtilde γ 0 (s i.succ) + cLength Δtilde γ (s i.succ) (2 * Real.pi) :=
              le_self_add
          _ = cLength Δtilde γ 0 (2 * Real.pi) := hadd_total.symm
          _ < ⊤ := hfin
      have hadd_i := cLength_add hΔtilde h0_Δtilde γ hs_le0 hs_lt_i.le
      have hfin_cast : cLength Δtilde γ 0 (s i.castSucc) < ⊤ := by
        calc cLength Δtilde γ 0 (s i.castSucc)
            ≤ cLength Δtilde γ 0 (s i.castSucc) + cLength Δtilde γ (s i.castSucc) (s i.succ) :=
              le_self_add
          _ = cLength Δtilde γ 0 (s i.succ) := hadd_i.symm
          _ < ⊤ := hfin_succ
      have hfin_arc : cLength Δtilde γ (s i.castSucc) (s i.succ) < ⊤ := by
        calc cLength Δtilde γ (s i.castSucc) (s i.succ)
            ≤ cLength Δtilde γ 0 (s i.castSucc) + cLength Δtilde γ (s i.castSucc) (s i.succ) :=
              le_add_self
          _ = cLength Δtilde γ 0 (s i.succ) := hadd_i.symm
          _ < ⊤ := hfin_succ
      have hV_add : V (s i.succ) =
          V (s i.castSucc) + (cLength Δtilde γ (s i.castSucc) (s i.succ)).toReal := by
        dsimp only [V]
        rw [hadd_i, ENNReal.toReal_add hfin_cast.ne hfin_arc.ne]
      have harc_toReal : (cLength Δtilde γ (s i.castSucc) (s i.succ)).toReal = L / 6 := by
        have h1 := (hs_spec i.succ).2
        have h2 := (hs_spec i.castSucc).2
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h1 h2
        linarith
      have harc_eq : cLength Δtilde γ (s i.castSucc) (s i.succ) = ENNReal.ofReal (L / 6) := by
        rw [← harc_toReal, ENNReal.ofReal_toReal hfin_arc.ne]
      rw [harc_eq]
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    -- Step 6: Apply Lemma 3.1 (`lemma_curve_covering_short`) to each of the `6` boundary arcs.
    have harc_illum : ∀ i : Fin 6, ∃ u_i : R3, u_i ≠ 0 ∧
        ∀ x ∈ γ '' Set.Icc (s i.castSucc) (s i.succ), IlluminatesPoint Ktilde u_i x := by
      intro i
      have hs_lt_i : s i.castSucc < s i.succ := hs_strict Fin.castSucc_lt_succ
      have harc_fr : γ '' Set.Icc (s i.castSucc) (s i.succ) ⊆ frontier Ktilde := by
        rintro _ ⟨θ, _, rfl⟩
        exact (shadowBoundary_eq_frontier_inter_preimage hKtilde ξ ▸ (hγ_sb θ).1).1
      obtain ⟨_, v_i, _, hv_fr⟩ := lemma_curve_covering_short hKtilde h0_Ktilde hs_lt_i
        hγ_cont.continuousOn (harc_len_lt2 i)
      obtain ⟨hv_ne, hillum⟩ := hv_fr harc_fr
      exact ⟨-v_i, neg_ne_zero.mpr hv_ne, hillum⟩
    choose u_arc hu_arc_ne hu_arc_illum using harc_illum
    -- The `6` arcs cover `[0, 2π]` and hence illuminate all of `sh(K̃, ξ)`.
    have hIcc_cover : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∃ i : Fin 6, θ ∈ Set.Icc (s i.castSucc) (s i.succ) := by
      intro θ hθ
      by_cases h1 : θ ≤ s 1
      · refine ⟨0, ?_⟩; change θ ∈ Set.Icc (s 0) (s 1); exact ⟨hs0 ▸ hθ.1, h1⟩
      · by_cases h2 : θ ≤ s 2
        · refine ⟨1, ?_⟩; change θ ∈ Set.Icc (s 1) (s 2); exact ⟨by linarith, h2⟩
        · by_cases h3 : θ ≤ s 3
          · refine ⟨2, ?_⟩; change θ ∈ Set.Icc (s 2) (s 3); exact ⟨by linarith, h3⟩
          · by_cases h4 : θ ≤ s 4
            · refine ⟨3, ?_⟩; change θ ∈ Set.Icc (s 3) (s 4); exact ⟨by linarith, h4⟩
            · by_cases h5 : θ ≤ s 5
              · refine ⟨4, ?_⟩; change θ ∈ Set.Icc (s 4) (s 5); exact ⟨by linarith, h5⟩
              · refine ⟨5, ?_⟩; change θ ∈ Set.Icc (s 5) (s 6); exact ⟨by linarith, hs6 ▸ hθ.2⟩
    have hsb_illum : ∀ x ∈ shadowBoundary Ktilde ξ.1,
        ∃ i : Fin 6, IlluminatesPoint Ktilde (u_arc i) x := by
      intro x hx
      obtain ⟨θ, hθ_Ico, rfl⟩ := hγ_param.2.2.2.surjOn hx
      obtain ⟨i, hθ_arc⟩ := hIcc_cover θ (Set.Ico_subset_Icc_self hθ_Ico)
      exact ⟨i, hu_arc_illum i (γ θ) ⟨θ, hθ_arc, rfl⟩⟩
    -- Step 7: Adjoin `u₇ = +ξ` and `u₈ = -ξ` (Observation 3.2) to illuminate all of `∂K̃`.
    have hξ_ne : ξ.1 ≠ 0 := by
      intro h0
      have h1 : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      rw [h0, norm_zero] at h1
      norm_num at h1
    let u8 : Fin 8 → R3 := fun j =>
      if hj : j.val < 6 then u_arc ⟨j.val, hj⟩
      else if j.val = 6 then ξ.1
      else -ξ.1
    have hu8_ne : ∀ j : Fin 8, u8 j ≠ 0 := by
      intro j
      dsimp only [u8]
      split_ifs with hj6
      · exact hu_arc_ne ⟨j.val, hj6⟩
      · exact hξ_ne
      · exact neg_ne_zero.mpr hξ_ne
    have hillum_all : IlluminatesBoundary Ktilde u8 := by
      refine ⟨hu8_ne, fun x hx_fr => ?_⟩
      by_cases hxsb : x ∈ shadowBoundary Ktilde ξ.1
      · obtain ⟨i, hi_illum⟩ := hsb_illum x hxsb
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        have hi_lt6 : i.val < 6 := i.isLt
        dsimp only [u8]
        simp only [hi_lt6, ↓reduceDIte]
        exact hi_illum
      · have hx_out : x ∈ frontier Ktilde \ shadowBoundary Ktilde ξ.1 := ⟨hx_fr, hxsb⟩
        have hout_iff := ((obs_outside_shadow hKtilde ξ).2.2.2.2.2.1 x hx_fr).2
        rcases hout_iff.mp hx_out with hpos | hneg
        · refine ⟨6, ?_⟩
          change IlluminatesPoint Ktilde ξ.1 x
          exact hpos
        · refine ⟨7, ?_⟩
          change IlluminatesPoint Ktilde (-ξ.1) x
          exact hneg
    -- Step 8: Proposition 2.15 + Fact 2.16 give `c(K) ≤ 8` and `Prop215_ii K 8`.
    have hprop_iv : Prop215_iv Ktilde 8 := ⟨u8, hillum_all⟩
    obtain ⟨_, _, _, h42, h4cov⟩ := prop_equiv_illumination hKtilde (by omega : 1 ≤ 8)
    have hcov_tilde : CoveredByHomothets Ktilde 8 := h4cov.mp hprop_iv
    have hc_tilde_le8 : coveringNumber Ktilde ≤ 8 :=
      (coveringNumber_spec hKtilde).2 8 hcov_tilde
    have hc_le8 : coveringNumber K ≤ 8 := by
      rwa [← fact_coveringNumber_affine_invariant K M.symm b]
    have hprop_ii_tilde : Prop215_ii Ktilde 8 := h42.mp hprop_iv
    have hprop_ii : Prop215_ii K 8 :=
      (prop215_ii_affine_iff K M.symm b 8).mp hprop_ii_tilde
    exact ⟨hc_le8, hprop_ii⟩

end

end Hadwiger3D
