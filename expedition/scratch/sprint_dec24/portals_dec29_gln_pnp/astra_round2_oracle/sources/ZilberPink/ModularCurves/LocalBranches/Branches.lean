import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Coordinates
import ZilberPink.ModularCurves.LocalBranches.SplitRoots
import ZilberPink.ModularCurves.JInvariant.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P.LocalBranches

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem exists_moebius_of_jInvariant_eq (hJ3c : J3c) {w z : ℂ} (hw : w ∈ UpperHalfPlaneSet₅) (hz : z ∈ UpperHalfPlaneSet₅) (h : modularJComplex₂ z = modularJComplex₂ w) :
    ∃ g : SL(2, ℤ), z = moebiusActionComplex g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : modularJ τ = modularJ τ' := by
    rw [← jC_coe_eq_jF, ← jC_coe_eq_jF]
    exact h.symm
  obtain ⟨g, hg⟩ := hJ3c τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← moebius_coe_eq_smul] at h2
  exact h2

theorem core (hJ3c : J3c) {n : ℕ} (V : Curve n) (i : Fin n) (hi : i ∈ V.S) (A B : O)
    (hND : IsNondegenerateQuotient A B) :
    ∃ (M : ℕ+) (Ymin : ℝ), 0 ≤ Ymin ∧ ∀ y1 : ℝ, Ymin ≤ y1 →
      ∀ (ei : ℕ) (φi : ℂ → ℂ), DifferentiableOn ℂ φi (ball 0 1) →
        (∃ Bd : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φi q‖ ≤ Bd) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φi q).im) →
      ∃ BB : Finset (Piece n),
        (∀ β ∈ BB, β.e i = ei ∧ β.φ i = φi ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ UpperHalfPlaneSet₅) → modularJTuple₂ z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          fn B (ee (u + Complex.I * y1) ^ (M : ℕ)) ≠ 0 →
          modularJComplex₂ (z i) = fn A (ee (u + Complex.I * y1) ^ (M : ℕ)) /
            fn B (ee (u + Complex.I * y1) ^ (M : ℕ)) →
          ∃ β ∈ BB, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = moebiusActionComplex g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ UpperHalfPlaneSet₅ ∧ modularJComplex₂ w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := ZilberPinkModularCurves.J.J2_holds (V.c k)
    exact ⟨τ, τ.im_pos, by rw [jC_coe_eq_jF, hτ]⟩
  choose w hwH hwj using hw
  set F : Fin n → Polynomial O := fun k => homogenisedPolynomial (V.Gik i k) A B with hFdef
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => homogenisedPolynomial_ne_zero hND (V.Gik_ne i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset O), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (evaluationAux (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = fn y s / fn (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := roots_after_ramification_finite (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose eP mP hP using h2
  set bk : Fin n → O := fun k => ram (eP k) (F k).leadingCoeff with hbkdef
  have hbk : ∀ k ∈ V.S, bk k ≠ 0 := fun k hk =>
    ram_ne_zero _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : O), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : O),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ Y0 : ℝ, ∀ u : ℂ, Y0 ≤ u.im →
        fn y (ee u ^ ((f * m : ℕ+) : ℕ)) / fn (bk k) (ee u ^ ((f * m : ℕ+) : ℕ)) =
          modularJComplex₂ ((e' : ℂ) * u + fn φ (ee u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := local_branch_lifting y (bk k) (hbk k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL hfL using h3
  have h4 : ∀ k (y : O) (m : ℕ+), ∃ (e' : ℕ) (φ : O) (Y0 : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, Y0 ≤ u.im →
        fn y (ee u ^ ((fL k y * m : ℕ+) : ℕ)) / fn (bk k) (ee u ^ ((fL k y * m : ℕ+) : ℕ)) =
          modularJComplex₂ ((e' : ℂ) * u + fn φ (ee u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, Y0, h2⟩ := hfL k y hk m
      exact ⟨e', φ, Y0, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL φL YL hL using h4
  obtain ⟨Mn, hMndef⟩ : ∃ Mn : ℕ, Mn = (∏ k ∈ V.S, (eP k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (mP k).toFinset, ((eP k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have hMn : 0 < Mn := by
    rw [hMndef]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have hdvd1 : ∀ k ∈ V.S, (eP k : ℕ) ∣ Mn := fun k hk => by
    rw [hMndef]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (eP k : ℕ)) hk) _
  have hdvd2 : ∀ k ∈ V.S, ∀ y ∈ (mP k).toFinset, (eP k : ℕ) * (fL k y : ℕ) ∣ Mn :=
    fun k hk y hy => by
      rw [hMndef]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (eP k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (mP k).toFinset, (eP k : ℕ) * (fL k y : ℕ)) hk)) _
  set dk : Fin n → ℕ := fun k => Mn / (eP k : ℕ) with hdkdef
  have hdk : ∀ k ∈ V.S, dk k * (eP k : ℕ) = Mn := fun k hk => Nat.div_mul_cancel (hdvd1 k hk)
  have hdk0 : ∀ k ∈ V.S, dk k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → O → ℕ+ := fun k y => Nat.toPNat' (Mn / ((eP k : ℕ) * (fL k y : ℕ)))
    with hmultdef
  have hmult : ∀ k ∈ V.S, ∀ y ∈ (mP k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = dk k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := hdvd2 k hk y hy
    have he : 0 < (eP k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : Mn / ((eP k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : dk k = (fL k y : ℕ) * c := by
      simp only [hdkdef]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [hmultdef, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have hEv : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (evaluationAux (F k) ((q ^ dk k) ^ (eP k : ℕ))).IsRoot x →
        ∃ y ∈ mP k, x = fn y (q ^ dk k) / fn (F k).leadingCoeff ((q ^ dk k) ^ (eP k : ℕ))) ∧
      (∀ x y : ℂ, fn B (q ^ Mn) ≠ 0 → x = fn A (q ^ Mn) / fn B (q ^ Mn) →
        evalEval x y (V.Gik i k) = 0 → (evaluationAux (F k) (q ^ Mn)).IsRoot y) ∧
      fn (bk k) (q ^ dk k) = fn (F k).leadingCoeff ((q ^ dk k) ^ (eP k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((JInvariantLift.tendsto_pow_punct (dk k) (hdk0 k hk)).eventually (hP k hk)).and
      (((JInvariantLift.tendsto_pow_nhds_zero_complex Mn hMn.ne').eventually (isRoot_pev_homogenisedPolynomial (V.Gik i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((JInvariantLift.tendsto_pow_nhds_zero_complex (dk k) (hdk0 k hk)).eventually
      (JInvariantLift.fn_ram (eP k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hEv)
  obtain ⟨Yε, hYε0, hYε⟩ := exists_norm_expTwoPiI_lt hε
  have h5 : ∀ k (y : O), ∃ Ym : ℝ, k ∈ V.S → ∀ y1 : ℝ, Ym ≤ y1 →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * y1) +
        fn (φL k y (mult k y)) ((Real.exp (-2 * Real.pi * y1) : ℂ) * q)) (ball 0 1) ∧
      (∃ Bd : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * y1) +
        fn (φL k y (mult k y)) ((Real.exp (-2 * Real.pi * y1) : ℂ) * q)‖ ≤ Bd) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * y1) +
        fn (φL k y (mult k y)) ((Real.exp (-2 * Real.pi * y1) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨Ym, hYm⟩ := coord_lift (φL k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨Ym, fun _ => hYm⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose Yc hYc using h5
  set Ys : Finset O := V.S.biUnion (fun k => (mP k).toFinset) with hYsdef
  obtain ⟨Yb, hYb⟩ := finite_upper (V.S ×ˢ Ys)
    (fun p => max (Yc p.1 p.2) (YL p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨Mn, hMn⟩, max (max Yε 0) Yb, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro y1 hy1 ei φi hφid hφib hφic
  have hy1ε : Yε ≤ y1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have hy10 : 0 ≤ y1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have hpair : ∀ k ∈ V.S, ∀ y ∈ (mP k).toFinset, Yc k y ≤ y1 ∧ YL k y (mult k y) ≤ y1 := by
    intro k hk y hy
    have h := hYb (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set ρ1 : ℝ := Real.exp (-2 * Real.pi * y1) with hρ1def
  set T : Fin n → Finset O := fun k => if k ∈ V.S ∧ k ≠ i then (mP k).toFinset else {0}
    with hTdef
  set eσ : (Fin n → O) → Fin n → ℕ := fun σ k =>
    if k = i then ei else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with heσdef
  set φσ : (Fin n → O) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then φi else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * y1) + fn (φL k (σ k) (mult k (σ k))) ((ρ1 : ℂ) * q)) else fun _ => w k
    with hφσdef
  have hprops : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (φσ σ k) (ball 0 1) ∧
      (∃ Bd : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φσ σ k q‖ ≤ Bd) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φσ σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [hφσdef, if_pos hki]
      exact ⟨hφid, hφib, hφic⟩
    · by_cases hk : k ∈ V.S
      · have hσk : σ k ∈ (mP k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [hTdef, if_pos (And.intro hk hki)] using this
        simp only [hφσdef, if_neg hki, if_pos hk]
        exact hYc k (σ k) hk y1 (hpair k hk (σ k) hσk).1
      · simp only [hφσdef, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → O) → σ ∈ Fintype.piFinset T → Piece n := fun σ hσ =>
    pieceOf (eσ σ) (φσ σ) (fun k => (hprops σ hσ k).1)
      (exists_bounds _ (fun k => (hprops σ hσ k).2.1) (fun k => (hprops σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, pieceOf, heσdef], by simp [mk, pieceOf, hφσdef], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, pieceOf, heσdef, hki, hk], w k, fun q => by
      simp [mk, pieceOf, hφσdef, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := ee (u + Complex.I * y1) with hyp470
    have hq0 : q0 ≠ 0 := expTwoPiI_ne_zero₂ _
    have hq0ε : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact hYε _ (by simp; linarith)
    have hE := hball hq0ε (Set.mem_compl_singleton_iff.mpr hq0)
    change fn B (q0 ^ Mn) ≠ 0 at hB
    change modularJComplex₂ (z i) = fn A (q0 ^ Mn) / fn B (q0 ^ Mn) at hA
    have hex : ∀ k, ∃ y : O, k ∈ V.S → k ≠ i → y ∈ mP k ∧
        modularJComplex₂ (z k) = fn y (q0 ^ dk k) / fn (F k).leadingCoeff ((q0 ^ dk k) ^ (eP k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have hroot := (hE k hk).2.1 (modularJComplex₂ (z i)) (modularJComplex₂ (z k)) hB hA (V.Gik_zero i hi k hk (modularJTuple₂ z) hV)
        rw [← hdk k hk, pow_mul] at hroot
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (modularJComplex₂ (z k)) hroot
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose σ0 hσ0 using hex
    set σ : Fin n → O := fun k => if k ∈ V.S ∧ k ≠ i then σ0 k else 0 with hσdef
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [hσdef, hTdef, if_pos h]
        exact Multiset.mem_toFinset.mpr (hσ0 k h.1 h.2).1
      · simp [hσdef, hTdef, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have hβH : (mk σ hσ).β u k ∈ UpperHalfPlaneSet₅ := beta_mem_Hc _ hu k
    apply exists_moebius_of_jInvariant_eq hJ3c hβH (hz k)
    by_cases hk : k ∈ V.S
    · have hσk : σ k = σ0 k := by simp [hσdef, hk, hki]
      obtain ⟨hy, hx⟩ := hσ0 k hk hki
      have hyF : σ0 k ∈ (mP k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (σ0 k) (mult k (σ0 k)) hk).2 (u + Complex.I * y1) (by
        have := (hpair k hk (σ0 k) hyF).2
        simp
        linarith)
      rw [hmult k hk (σ0 k) hyF, ← hyp470, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, pieceOf, Piece.β, heσdef, hφσdef, if_neg hki, if_pos hk, hσk]
      rw [← expTwoPiI_add_I_mul, ← hyp470]
      ring
    · rw [show modularJComplex₂ (z k) = V.c k from V.const k hk (modularJTuple₂ z) hV, ← hwj k]
      congr 1
      simp [mk, pieceOf, Piece.β, heσdef, hφσdef, hki, hk]

end

end ZilberPinkModularCurves.P.LocalBranches
