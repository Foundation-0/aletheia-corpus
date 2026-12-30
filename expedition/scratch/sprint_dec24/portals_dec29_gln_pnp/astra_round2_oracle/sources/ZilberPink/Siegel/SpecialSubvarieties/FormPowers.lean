import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section

namespace SiegelZilberPink.WeaklySpecialDomains

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def thetaExp (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (LevelCharacteristic g M)).factorial

private theorem thetaExp_pos {M : ℕ} (hM : 0 < M) : 0 < thetaExp g M := by
  unfold thetaExp; have := Nat.factorial_pos (Fintype.card (LevelCharacteristic g M)); positivity

private theorem thetaExp_even (g M : ℕ) : Even (thetaExp g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (LevelCharacteristic g M)).factorial, by unfold thetaExp; ring⟩

private theorem act_mul (hL2 : L2) (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) := by
  obtain ⟨hact, hsp, -, hQ⟩ := hL2 g
  have hmul : toQ (γ * δ).1 = toQ γ.1 * toQ δ.1 := by
    ext i j; simp [toQ, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (hsp δ).1).2 τ hτ).2.2 _ (hsp γ).1]

private theorem act_mem (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act γ.1 τ ∈ siegel g := by
  obtain ⟨hact, hsp, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (hsp γ).1).2 τ hτ).1

private theorem act_neg (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act (-γ.1) τ = act γ.1 τ := by
  obtain ⟨hact, hsp, h1, hQ⟩ := hL2 g
  have hneg : toQ (-γ.1) = -1 * toQ γ.1 := by ext i j; simp [toQ]
  have hm1 : (-1 : Mat g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (hsp γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem den_neg (γ : Mat g ℤ) (τ : Pt g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem pow_two_mul_eq {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hB : Base g M c 𝒯) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) (hne : thetaNull₂ M τ ≠ 0) {s : ℂ}
    (hs : thetaNull₂ M (act γ.1 τ) = s • thetaNull₂ M τ) :
    s ^ (2 * thetaExp g M) = (den γ.1 τ).det ^ thetaExp g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * thetaNull₂ M τ (π i) = t * ζ i * thetaNull₂ M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, thetaNull₂ M τ i ≠ 0 := by
    by_contra! h0; exact hne (funext h0)
  have hiter : ∀ m : ℕ, s ^ m * thetaNull₂ M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * thetaNull₂ M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (LevelCharacteristic g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have hZ : (∏ j ∈ Finset.range (Fintype.card (LevelCharacteristic g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := hiter (Fintype.card (LevelCharacteristic g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show thetaExp g M = 8 * M ^ 2 * (Fintype.card (LevelCharacteristic g M)).factorial from rfl]
  generalize (Fintype.card (LevelCharacteristic g M)).factorial = n at hsn' hZ ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' hZ
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, hZ]; ring

private theorem form_stab (hL2 : L2) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (Sp g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : Over Γ M) (hf : IsForm Γ k f)
    {γ : Sp g} (hγ : γ ∈ stab g M) {τ : Pt g} (hτ : τ ∈ siegel g) :
    f (act γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (act γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.cong γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : Sp g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', act_neg hL2 γ hτ, den_neg, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem posSemidef_of_reduced {c : ℝ} (hc : 0 < c) {τ : Pt g} (hτ : Reduced c τ) :
    (τ.map im - (c ^ 2) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun m => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, hτ.1.1.apply i j, eq_comm]
  · have h4 := hτ.2.2.2.1 m
    have hle : c ^ 2 * (m ⬝ᵥ m) ≤ c * ∑ i, (τ i i).im * m i ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hτ.2.1 i)) (sq_nonneg (m i))) hc.le]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

private theorem norm_form_le (hL2 : L2) (hS7 : S7) (hA2 : A2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : Over Γ M) (hf : IsForm Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ siegel g, ‖f τ‖ ≤ C * ‖thetaNull₂ M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, hred, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, hdec⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (Sp g ⧸ stab g M) := Fintype.ofFinite _
  choose C hC using fun q : Sp g ⧸ stab g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := hred τ hτ
  have hh : ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ ∈ stab g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : act γ.1 τ ∈ siegel g := hγ.1
  have hX := act_mul hL2 ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ γ hτ
  have h1 : ‖f (act (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases form_stab hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (posSemidef_of_reduced hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (hdec _ ((hS7 g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖thetaNull₂ M (act γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have hCq : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have hE0 := norm_nonneg (den ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹.1 (act γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹.1 (act γ.1 τ)).det‖ = E at h2 h4 hE0
  have hE : E * δ ^ 2 ≤ D * ‖thetaNull₂ M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖thetaNull₂ M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (act ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹.1
          (act γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖thetaNull₂ M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖thetaNull₂ M τ‖ ^ (2 * k)) := by ring
  have key' := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact key'

private theorem norm_thetaNull_le (hTH1 : ThetaUpperBound) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ siegel g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖thetaNull₂ M τ‖ ≤ B := by
  choose C hC using fun i : LevelCharacteristic g M => hTH1 g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem aForm_pow (hL2 : L2) (hS7 : S7) (hA2 : A2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : Over Γ M) (hf : IsForm Γ k f) :
    IsThetaLikeForm M (2 * thetaExp g M * k) fun τ => f τ ^ thetaExp g M := by
  obtain ⟨C, hC⟩ := norm_form_le hL2 hS7 hA2 hl hΓ hf
  obtain ⟨-, -, -, hnul, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ thetaExp g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact hnul τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have hkey := pow_two_mul_eq hB γ hτ (hnul τ hτ) hs
    show f (act γ.1 τ) ^ thetaExp g M = s ^ (2 * thetaExp g M * k) * f τ ^ thetaExp g M
    rw [pow_mul s (2 * _) k, hkey]
    rcases form_stab hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(thetaExp_even g M).neg_pow]; ring
  · calc ‖f τ ^ thetaExp g M‖ = ‖f τ‖ ^ thetaExp g M := norm_pow _ _
      _ ≤ (|C| * ‖thetaNull₂ M τ‖ ^ (2 * k)) ^ thetaExp g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ thetaExp g M * ‖thetaNull₂ M τ‖ ^ (2 * thetaExp g M * k) := by ring

private theorem isForm_pow (hL2 : L2) (hA2 : A2) (hTH1 : ThetaUpperBound) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) (k : ℕ) (P : MvPolynomial (LevelCharacteristic g M) ℂ) (hP : P.IsHomogeneous k) :
    IsForm (stab g M) (thetaExp g M * k) fun τ => eval (thetaNull₂ M τ) P ^ (2 * thetaExp g M) := by
  obtain ⟨hstab, -, -, hnul, -, -, hnorm, hform⟩ := hA2 g M 𝒯 hl
  have hu := hform k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.hol.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have hkey := pow_two_mul_eq hB γ hτ (hnul τ hτ) hs
    have hinv := hu.inv τ hτ (act γ.1 τ) (act_mem hL2 γ hτ) s hs
    show eval (thetaNull₂ M (act γ.1 τ)) P ^ (2 * thetaExp g M) =
      (den γ.1 τ).det ^ (thetaExp g M * k) * eval (thetaNull₂ M τ) P ^ (2 * thetaExp g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, hkey]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, hBd⟩ := norm_thetaNull_le hTH1 M hc
    refine ⟨|C₀| ^ (2 * thetaExp g M) * B ^ (2 * thetaExp g M * k), fun τ hτ hpos => ?_⟩
    have hX := act_mem hL2 γ hτ
    calc ‖eval (thetaNull₂ M (act γ.1 τ)) P ^ (2 * thetaExp g M)‖
        = ‖eval (thetaNull₂ M (act γ.1 τ)) P‖ ^ (2 * thetaExp g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖thetaNull₂ M (act γ.1 τ)‖ ^ k) ^ (2 * thetaExp g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * thetaExp g M) * (‖thetaNull₂ M (act γ.1 τ)‖ ^ 2) ^ (thetaExp g M * k) := by ring
      _ = |C₀| ^ (2 * thetaExp g M) * (‖(den γ.1 τ).det‖ * ‖thetaNull₂ M τ‖ ^ 2) ^ (thetaExp g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * thetaExp g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (thetaExp g M * k) := by
          gcongr; exact hBd τ hτ hpos
      _ = |C₀| ^ (2 * thetaExp g M) * B ^ (2 * thetaExp g M * k) * ‖(den γ.1 τ).det‖ ^ (thetaExp g M * k) := by
          ring

end SiegelZilberPink.WeaklySpecialDomains

open SiegelZilberPink.WeaklySpecialDomains in
theorem SiegelZilberPink.WeaklySpecialDomains.formPowerStabiliserInvariant_of : SiegelZilberPink.L2 → SiegelZilberPink.S7 → SiegelZilberPink.A2 → SiegelZilberPink.ThetaUpperBound → SiegelZilberPink.FormPowerStabiliserInvariant := by
  intro hL2 hS7 hA2 hTH1 g M 𝒯 hl
  exact ⟨thetaExp g M, thetaExp_pos hl.1, fun Γ k f hΓ hf => aForm_pow hL2 hS7 hA2 hl hΓ hf,
    fun k P hP => isForm_pow hL2 hA2 hTH1 hl k P hP⟩
