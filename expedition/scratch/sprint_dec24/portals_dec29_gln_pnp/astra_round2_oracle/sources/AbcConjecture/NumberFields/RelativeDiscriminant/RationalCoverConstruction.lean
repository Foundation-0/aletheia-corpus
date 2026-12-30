import AbcConjecture.NumberFields.RelativeDiscriminant.RationalProductFormula
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.Assembly

noncomputable section
namespace AbcNumberFields.Relative
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.SharpDiscriminant.Rat
open UniformInequality
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.Rational (specialize Family HasForm Free Dependent Presents)
open Fintype (card)

open AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.BoundedAssemblyReduction AbcNumberFields.V.Rational.ProductFormulaHeightLemmas in
theorem rationalConclusion : RationalConclusion := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    himpl hinput hmerge hmaster hquot hB' hBB' hKk' hkk' hNk' hCk' hγk' hδk' hρ0 hρ1 hρρ' hNρδ
  classical
  have house := AbcNumberFields.V.Rational.houseLaws
  intro F _ _ J c t ϑ a b hloss hI hc htt hϑ hD hroot hβ hfin hinf horder
  have hs1 : 1 ≤ scaleLoss B' F := ((scale F).2 B').1
  have hfE : fieldError F ≤ scaleLoss B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : scaleLoss B F ≤ scaleLoss B' F := ((scale F).2 B).2.2 _ hBB'
  have hJ0 : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0.le (not_lt.mp h)
    linarith only [this, hloss, hs1]
  have hρJ : ρ * J ≤ J := mul_le_of_le_one_left hJ0.le hρ1
  have hJ1 : 1 ≤ J := by linarith only [hρJ, hloss, hs1]
  have hfEρ : fieldError F ≤ ρ * J := hfE.trans hloss
  have hfEJ : fieldError F ≤ J := hfEρ.trans hρJ
  have hd0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hk0 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hγR : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast hγk'
  have hNR : (N : ℝ) ≤ k' := by exact_mod_cast hNk'
  have hρρ : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [hρρ', this]
  have hinvk : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hk0 two_pos]
    nlinarith only [hδk']
  obtain ⟨hz, hβh⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans hρJ) htt hϑ
  have hβF : ∀ f, evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D ≠ 0 ∧
      ht (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hβh f⟩
  obtain ⟨mc, yc, hmc0, hmcl, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, yt, hmt0, hmtl, hyt⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => htt l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcB : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldError F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right hρρ' hJ0.le
    nlinarith only [hSc, hfEρ, this]
  have hcB' : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldError F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right hγR hJ0.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left hρJ (Nat.cast_nonneg _)
    nlinarith only [hSc, hfEJ, h1, h2]
  have htB : ∑ l ∈ Finset.univ, ht (t l) + 2 * fieldError F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right hCk' hJ0.le
    nlinarith only [hSt, hfEJ, this]
  obtain ⟨nn, ww, yy, gg, U, M, μ, νm, νm', hnw, hyg, hνN, hν'N, hU0, hUh, hM0, hMh, hμh, hS0, hid,
      hnorm⟩ :=
    hmerge F J (fun f i => evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D)
      (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b hfEJ hz hβF hfin hinf
  obtain ⟨f0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have lh0 : ∀ x : 𝓞 F, 0 ≤ lh x := fun x => ((house F).2 x 0).2.2.2.1
  have hν0 : 0 ≤ νm := (lh0 _).trans (hnw f0 true).2.1
  let x : Free (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt yt)
    (Sum.elim (fun q => if q.2 = 2 then yy q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : Dependent ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zz : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim mc yc
  let τ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then νm' / J else if q.2 = 3 then (k' : ℝ) else νm / J)
        (fun j => if j = 0 then (k' : ℝ) else lh M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => νm / J)
  have hxd : ∀ f s, x (Free.denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = yy f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hyt l (Finset.mem_univ _)).1) hroot
  dsimp only at hP
  obtain ⟨hunitIff, -, hrelIff⟩ := hP
  have hWS := fun j s => weightedSum_eq (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (evalAt c t 𝒜.D) (fun f => evalRoot c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (Free.denominator f true)) ^ (n * k) /
        (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) =
      ∑ f, (yy f : F) * nn f true ^ (n * k) / (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hS3 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (Free.denominator f false)) ^ (n * k) /
        (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprod : ∏ f, evalRoot c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hne : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evalAt (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hunitIff.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hne hmc0)
    · exact isUnit_iff_ne_zero.mpr (hne hmt0)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hne (hnw f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hne hU0)
      · exact isUnit_iff_ne_zero.mpr (hne hM0)
    · rw [hWS, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprod hS0)
  have hden : algebraMap (𝓞 F) F (evalAt c' x den) =
      evalAt (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebraMap_evalAt _ _ _
  have hrel := (hrelIff hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change evalAt c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D) := ((hnw f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hWS, hWS, hS, hS3]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalRoot c t ϑ (𝒜.β f)) * hid⟩
  have hkNJ : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right hNR hJ0.le
  have hpt : SystemPoint den num k' B ρ' J c' zz τ mc := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (hloss.trans (mul_le_mul_of_nonneg_right hρρ hJ0.le))
    · intro o
      cases o with
      | none => exact hmcl.trans hcB
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hcB
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hmtl.trans htB, le_rfl⟩
        | some l => exact ⟨(hyt l (Finset.mem_univ _)).2.trans htB, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change lh (nn f false) ≤ νm / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact (hnw f false).2.1
          · change νm / J ≤ k'
            rw [div_le_iff₀ hJ0]; exact hνN.trans hkNJ
        · refine ⟨?_, ?_⟩
          · change lh (nn f true) ≤ νm / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact (hnw f true).2.1
          · change νm / J ≤ k'
            rw [div_le_iff₀ hJ0]; exact hνN.trans hkNJ
        · refine ⟨?_, ?_⟩
          · change lh (yy f) ≤ νm' / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact (hyg f).1
          · change νm' / J ≤ k'
            rw [div_le_iff₀ hJ0]; exact hν'N.trans hkNJ
        · refine ⟨?_, le_rfl⟩
          change lh (gg f) ≤ k' * J
          exact (hyg f).2.trans hkNJ
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change lh U ≤ k' * J
          exact hUh.trans hkNJ
        · refine ⟨?_, ?_⟩
          · change lh M ≤ lh M / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']
          · change lh M / J ≤ k'
            rw [div_le_iff₀ hJ0]
            exact (hMh.trans (mul_le_mul_of_nonneg_left hfEJ (Nat.cast_nonneg N))).trans hkNJ
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change lh μ ≤ k' * J
          exact hμh.trans hkNJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change lh (ww f s i) ≤ νm / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact ((hnw f s).2.2 i).2
          · change νm / J ≤ k'
            rw [div_le_iff₀ hJ0]; exact hνN.trans hkNJ
    · intro h0
      have h0' : evalAt c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0', map_zero])
    · intro l
      change evalAt c' x den * w' l = evalAt c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMap_evalAt]
      exact hrel l
    · exact ⟨hmc0, (logNorm_le_logHouse₃ mc).trans (hmcl.trans hcB')⟩
  have hγ'0 : 0 ≤ lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J) := by
    have := lh0 M
    have := (lh0 _).trans (hyg f0).1
    positivity
  have hnormU : (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J) + 1 / k') * J ≤
      logNorm (zz (.inl (.inr (.inr 0)))) := by
    change _ ≤ logNorm U
    have expand : (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J) + 1 / k') * J =
        lh M + (νm' + ((n * k : ℕ) : ℝ) * νm) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have hod : δ * J ≤
        orderSum (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hd0]; linarith only [horder]
    have h_a : (N : ℝ) * fieldError F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left hfEρ (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right hNρδ hJ0.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hinvk hJ0.le
    nlinarith only [hnorm, hod, hMh, h_a, h_c, h_e]
  have hfam : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k' < p → IsUnit (s mc) →
      Family p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) Free.coordinate
        (.inr (.inr 0)) τ (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J)) e k' := by
    intro p _ s hp hsN
    have hu : s mc * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsat := satisfies_of_denominator hI mc yc (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := himpl p (by omega) _ hsat
    have hcW : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (yc g)) := fun g => by
      change s (yc g) = s mc * (↑hsN.unit⁻¹ * s (yc g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (Free.denominator f true)) ≤ νm / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ νm' / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ νm / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hinput ⟨f0⟩ p (s ∘ c') _ hcW himp τ (νm / J) (νm' / J) (div_nonneg hν0 hJ0.le) hτ k' hKk'
  have hform := hmaster F J _ c' zz τ mc hpt hγ'0 hnormU hfam
  exact hasRelation_of_hasForm house _ mt hmt0 (fun l => yt (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (hyt (.inl l) (Finset.mem_univ _)).1) hform

end AbcNumberFields.Relative
