import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm Form

private def formWeight (q r : ℕ) (h o A J c : ℝ) (x : FormLetter r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem formWeight_comp (q r : ℕ) (h o A J c : ℝ) :
    formWeight q r h o A J c ∘ letterEmb r = glueWeight q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [formWeight, glueWeight, letterEmb]
  · simp [formWeight, glueWeight, letterEmb]

private theorem formWeight_facts {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : FormLetter r → ℝ} (ho : 0 ≤ o)
    (hoh : o ≤ h) (hA : 0 ≤ A) (hAq : A ≤ q * h + o) (hJ0 : 0 < J) (hJ : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (hall : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : FormLetter r) :
    ℓ x ≤ formWeight q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      formWeight q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ formWeight q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans hoh
  have hqh : 0 ≤ q * h := mul_nonneg hq hh
  have hKh : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold formWeight
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ hJ0]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') hJ0.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0.ne']
      exact hc
    · rw [div_le_iff₀ hJ0]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ hJ0.ne']; exact hall x, ?_, by positivity⟩
    rw [div_le_iff₀ hJ0]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem formPolylogAt {e₀ : ℕ} (he : 1 ≤ e₀) (hFD : FormDataExists) (B : ℕ → ℕ) (s : ℕ) (mf kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (hcert : RootCertificateWith q s mf kf) (hB : HoldsBelow (fun F _ _ ι κ _ _ => CalcOne F ι κ) e₀ (mf (lenParam s q n) + 1)
      (max (maxOrder q n ^ 2 + 11) (mf (lenParam s q n) + 1)) B) :
    FormPolylogAt q (1 / (n + 1)) e₀ (formBound B s mf kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy hth
  by_contra hcon
  unfold formBound formSize at hth
  obtain ⟨hgk, -, hk5, hk2, hmk, hdeg, hr2, hl5, hkJ⟩ :=
    sizeFacts s (mf (lenParam s q n)) (kf (lenParam s q n)) 1 q n le_rfl hq
  set l := lenParam s q n
  set m := mf l
  set κ := kf l
  set r := maxOrder q n
  set k := calcSize s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * aExp q s l m + 9 + Q) + Q with hΦ
  set hgt := AbcVojtaHyperbolicity.ht ((a : F) / b)
  set N := formRadical q G a b
  set o := formError q r F H
  obtain ⟨hR0, hmono, -, hpow, -⟩ := levelLaws e₀ F
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg hd1]
  have hLR : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + logRootDisc F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have hoe : o = 100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (Module.finrank ℚ F) + logRootDisc F)) := rfl
  have ho1 : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + logRootDisc F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [hoe]
    linarith
  have hthr := hpow Φ 1 he
  have hΦr : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * aExp q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have haE : (0 : ℝ) ≤ aExp q s l m := Nat.cast_nonneg _
  have hXo : (3 * (aExp q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + logRootDisc F) =
        (3 * (aExp q s l m : ℝ) + 9 + Q) * o + Q * (H + (1 + Real.log (Module.finrank ℚ F) + logRootDisc F)) := by
      rw [hΦr, hoe]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + logRootDisc F)) :=
      mul_nonneg hQ0 (by linarith)
    linarith
  have hQthr : level e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have ho0 : 0 ≤ o := by linarith
  have hoh : o ≤ hgt := (le_mul_of_one_le_left ho0 (by linarith)).trans hXo
  have h3K : (3 * (aExp q s l m : ℝ) + 8) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) ho0).trans hXo
  have hQo : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) ho0).trans hXo
  have hh0 : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := hFD F q r (leadPow q m) G H a b hr2 hG hH hHG hb hy hoh
  set G' := shearForm j G
  replace fd : FormData q r (leadPow q m) G' hgt N A o z s₀ n₀ M := fd
  have hGh : G'.IsHomogeneous q := (shearAlgebra (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨Δ₀, u₀, w₀, hΔ₀, hbez, hΔ₀le⟩ := shearDiscData F q j G o (by omega) hG hsq fd.lead ho0 fd.slow.2.2.2
  set J := scaleOf 1 q m hgt with hJ
  have hJe : J = 10 * (2 * (leadPow q m : ℝ) + 9 * q) * hgt := by
    rw [hJ, scaleOf]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ leadPow q m := Nat.cast_nonneg _
  have hKh : 0 ≤ (leadPow q m : ℝ) * hgt := mul_nonneg hK0 hh0.le
  have hqh : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' hh0.le
  have hJ0 : 0 < J := by rw [hJe]; positivity
  have hJ8 : 8 * (((leadPow q m : ℝ) + q + 1) * hgt) ≤ J := by rw [hJe]; linarith
  have hJ90 : 90 * q * hgt ≤ J := by rw [hJe]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((leadPow q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := formWeight q r hgt o A J c
  have hwt := formWeight_facts (K := leadPow q m) (ℓ := fun x => lh (z x)) (by omega : 1 ≤ r) ho0 hoh
    fd.range.1 fd.range.2 hJ0 hJ8 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have hτe : τ ∘ letterEmb r = glueWeight q r hgt o A J (fun _ => c) := formWeight_comp q r hgt o A J c
  set γ := stageSize 1 q r s l m κ (τ ∘ letterEmb r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨g0, g1⟩ := gapLead 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq hh0 ho0
    (by rw [Nat.cast_one, mul_one]; exact h3K) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, g3⟩ := sizeGapAtPositiveStage_holds 1 q n s m κ hgt o A (fun _ => c) le_rfl hq hh0 ho0
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) ho0).trans hXo)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← hτe] at g0 g1 g2 g3
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr2 hr2
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at hdeg
    omega
  have hC := hB F (FormLetter r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard hmk)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hτJ : ∀ x, lh (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have hslow : ∀ i, SlowOver k Q J (formRelation r (leadPow q m) G' s₀ n₀ M i) ∧
      eval z (formRelation r (leadPow q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := relationSize F q r (leadPow q m) G' s₀ n₀ M o hr2 hGh ho0 fd.slow.2.2.2 fd.slow.1 fd.slow.2.1
      fd.slow.2.2.1 i
    refine ⟨⟨d1.trans hdeg, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) hQ0
    linarith
  have hstage : ∀ i < 2, formExp q s l m κ i ≤ k ∧ z (formPlace r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ formExp q s l m κ i * (logNorm (z (formPlace r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((leadPow q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          logNorm (z (formPlace r 0)) := by
        have hgain : (leadPow q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤ logNorm (z (.inl 7)) :=
          fd.gain
        show _ ≤ logNorm (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, g0,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0.le) (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ logNorm (z (formPlace r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        g3.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0.le) (Nat.cast_nonneg _))⟩
  have hΔne : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * Δ₀ ≠ 0 := by
    obtain ⟨e1, e2, e3, e4, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) e3) e4) fd.lead) hΔ₀
  have hΔle : logNorm (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * Δ₀) ≤ k * J := by
    have e0 := (houseFacts F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * Δ₀) 1).2
    have e1 := (houseFacts F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') Δ₀).1
    have e2 := (houseFacts F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have e3 := (houseFacts F (s₀ * n₀ * M) (z (.inl 0))).1
    have e4 := (houseFacts F (s₀ * n₀) M).1
    have e5 := (houseFacts F s₀ n₀).1
    have hs0 : lh s₀ ≤ o := (le_mul_of_one_le_left (logHouse_nonneg₆ _) hr1).trans fd.slow.1
    have h01 : lh (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff (Finsupp.single 1 q) from SizesBasic.formEval_zero_one hGh]
      exact fd.slow.2.2.2 _
    have hk90 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have hq2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right hk90 hJ0.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left hJ90 (by positivity)
    have t3 : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right hq2 hh0.le
    have t4 : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.slow.2.1, fd.slow.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, hσΔ, hkp, hkill⟩ := hC z (formRelation r (leadPow q m) G' s₀ n₀ M) (formPlace r)
    (formExp q s l m κ) τ γ _ hτJ hslow hstage hΔne hΔle
  simp only [map_mul, IsUnit.mul_iff] at hσΔ
  obtain ⟨⟨⟨⟨⟨us, un⟩, uM⟩, ua⟩, u01⟩, uΔ₀⟩ := hσΔ
  obtain ⟨θ, hθ, hmapG⟩ := rootsOne F p σ q G' Δ₀ u₀ w₀ (by omega) hGh hbez u01 uΔ₀
  obtain ⟨E, hE⟩ := FormLocalAlgebra.oneCopyAlg q s l m κ r k (hcert l) (by omega) hr2 hl5 le_rfl p hkp (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) u01 hθ us un uM τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (formRelation r (leadPow q m) G' s₀ n₀ M i)) =
      formRelation r (leadPow q m) (rootForm (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [relationMap, hmapG]
  rw [← hρ] at hE
  exact barPowerNe p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) ua (hkill _ hE)

end AbcNumberFields.DegreeFree.Two
