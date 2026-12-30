module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorLevelTwo
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaNullFactor.ThetaSquare

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma congruentOne_iff_map {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : CongruentOne n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma congruentOne_mul {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : CongruentOne n γ) (hδ : CongruentOne n δ) :
    CongruentOne n (γ * δ) := by
  rw [congruentOne_iff_map] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma congruentOne_fromBlocks {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : CongruentOne 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : CongruentOne 2 D) : CongruentOne 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma toBlocks₂₂_mul_int (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks₂₁_mul_complex (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks₂₂_mul_complex (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma siegelDenom_mul (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (siegelActionDenom γ₂ τ).det) :
    siegelActionDenom (γ₁ * γ₂) τ = siegelActionDenom γ₁ (siegelAction γ₂ τ) * siegelActionDenom γ₂ τ := by
  have hmap : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := siegelAction γ₂ τ with hτ₂
  set Q₂ := siegelActionDenom γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, siegelAction, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hQ₁e : siegelActionDenom γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have hQ₂e : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [siegelActionDenom, hmap, toBlocks₂₁_mul_complex, toBlocks₂₂_mul_complex, hQ₁e, h2, h1, hQ₂e]
  noncomm_ring

private def residueSign (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma thetaNullSign_eq (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    thetaNullSign γ = residueSign ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma residueSign_mul {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    residueSign (a * b) = residueSign a * residueSign b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [residueSign, e, n]

private lemma congruentOne_toBlocks₂₂ {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CongruentOne n γ) : CongruentOne n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma det_cast_of_congruentOne {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : CongruentOne n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [congruentOne_iff_map] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma det_toBlocks₂₂_odd {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CongruentOne 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := det_cast_of_congruentOne (congruentOne_toBlocks₂₂ h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have e4 : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [e4, h4] <;> simp

private lemma four_dvd_mul_apply {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma thetaNullSign_mul {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : CongruentOne 2 γ) (hδ : CongruentOne 2 δ) :
    thetaNullSign (γ * δ) = thetaNullSign γ * thetaNullSign δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have hzero : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast four_dvd_mul_apply hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have hdet : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [hdet, hdet, hdet, toBlocks₂₂_mul_int, Matrix.map_add _ Int.cast_add, hzero, zero_add, hmul, det_mul]
  rw [thetaNullSign_eq, thetaNullSign_eq, thetaNullSign_eq, key,
    residueSign_mul (det_toBlocks₂₂_odd hγ) (det_toBlocks₂₂_odd hδ)]

private lemma thetaNullSign_of_four {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CongruentOne 4 γ) : thetaNullSign γ = 1 := by
  rw [thetaNullSign_eq, det_cast_of_congruentOne (congruentOne_toBlocks₂₂ h)]
  simp [residueSign]

private lemma congruentOne_of_dvd {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : CongruentOne m γ) : CongruentOne n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma congruentOne_inv {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : CongruentOne 2 U) : CongruentOne 2 (U⁻¹)ᵀ := by
  rw [congruentOne_iff_map] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma levelTwoGenerator_mem {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : LevelTwoGenerator δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ CongruentOne 2 δ := by
  have h1 : CongruentOne 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, hU2, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      congruentOne_fromBlocks h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      congruentOne_fromBlocks h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      congruentOne_fromBlocks hU2 h0 h0 (congruentOne_inv hU hU2)⟩

private lemma levelTwoGenerator_value (hT : ThetaNullFactorTranslationValue)
    (hL : ThetaNullFactorLowerValue) (hU : ThetaNullFactorUnimodularValue)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : LevelTwoGenerator δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ, IsThetaNullFactor δ τ s ∧
      s ^ 2 = thetaNullSign δ * (siegelActionDenom δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hdet, hU2, rfl⟩
  · obtain ⟨τ, hτ, s, hs, hv⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hv, thetaNullSign_eq, toBlocks_fromBlocks₂₂, det_one]
    simp [residueSign]
  · obtain ⟨τ, hτ, s, hs, hv⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hv, thetaNullSign_eq, toBlocks_fromBlocks₂₂, det_one]
    simp [residueSign]
  · obtain ⟨τ, hτ, s, hs, hv⟩ := hU g U hdet hU2
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [hv, thetaNullSign_eq, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ hdet, det_one]
    congr 1
    rcases Int.isUnit_iff.1 hdet with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [residueSign]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [residueSign, n]

private lemma siegel_I_smul_one (g : ℕ) : Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem thetaNullFactorValueOf_holds : ThetaNullFactorValueOf := by
  intro hC hCo hGen hT hL hU g
  have genQ : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, LevelTwoGenerator δ →
      ∀ τ, Siegel τ → ∀ s, IsThetaNullFactor δ τ s →
        s ^ 2 = thetaNullSign δ * (siegelActionDenom δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨hsp, h2⟩ := levelTwoGenerator_mem hδ
    obtain ⟨c, hc⟩ := hC g δ hsp h2
    obtain ⟨τ₀, hτ₀, s₀, hs₀, hv⟩ := levelTwoGenerator_value hT hL hU hδ
    have hdet0 : (siegelActionDenom δ τ₀).det ≠ 0 :=
      (symplecticActionSiegel_holds g δ hsp τ₀ hτ₀).1.ne_zero
    have hc0 : c = thetaNullSign δ := by
      have h := hc τ₀ hτ₀ s₀ hs₀
      rw [hv] at h
      exact (mul_right_cancel₀ hdet0 h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      LevelTwoGenerator δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ CongruentOne 2 δ ∧
        ∀ τ, Siegel τ → ∀ s, IsThetaNullFactor δ τ s →
          s ^ 2 = thetaNullSign δ * (siegelActionDenom δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : LevelTwoGenerator (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(levelTwoGenerator_mem h1).1, (levelTwoGenerator_mem h1).2, genQ 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨hysp, hy2, hyQ⟩ := ih
      obtain ⟨hxsp, hx2⟩ := levelTwoGenerator_mem hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem hxsp hysp
      have hxy2 : CongruentOne 2 (x * y) := congruentOne_mul hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨hyu', hyS', -⟩ := symplecticActionSiegel_holds g y hysp τ hτ
      have hyu : IsUnit (siegelActionDenom y τ).det := hyu'
      have hyS : Siegel (siegelAction y τ) := hyS'
      obtain ⟨s₂, -, hs₂⟩ := exists_isThetaNullFactor hysp hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := exists_isThetaNullFactor hxsp hx2 hyS
      have h12 := hCo g x y hxsp hysp τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, genQ x hx _ hyS s₁ hs₁, hyQ τ hτ s₂ hs₂, siegelDenom_mul x y τ hyu,
        det_mul, thetaNullSign_mul hx2 hy2]
      ring
  refine ⟨4, by norm_num, fun γ hγ h4 => ?_⟩
  have h2 : CongruentOne 2 γ := congruentOne_of_dvd (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (hGen g γ hγ h2)
  have hτ := siegel_I_smul_one g
  obtain ⟨s, -, hs⟩ := exists_isThetaNullFactor hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, thetaNullSign_of_four h4, one_mul]

end AbcNumberFields.ThetaHeights
