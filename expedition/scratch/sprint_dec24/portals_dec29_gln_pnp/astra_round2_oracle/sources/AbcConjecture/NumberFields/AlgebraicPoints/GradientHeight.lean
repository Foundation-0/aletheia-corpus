import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints.GradientBound.Slice

noncomputable section
namespace AbcNumberFields.Points
open NumberField Height MvPolynomial Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcNumberFields.V.Gauss GaussHyp
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open System
open AbcNumberFields.V.Four.GradientSlice
open Fintype (card)

private def chart {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem chart_injective {n : ℕ} : Function.Injective (chart (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [chart]

private def chartPoint {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem chartPoint_comp_chart {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    chartPoint y ∘ chart = y := by
  funext o
  cases o <;> rfl

private theorem logHeight_chartPoint {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (chartPoint y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : chartPoint y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← chartPoint_comp_chart y]
    exact logHeight_comp_le _ _

private theorem isWeightedHomogeneous_unit_iff {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def hypersurfaceSystem {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename chart Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (isWeightedHomogeneous_unit_iff _ _).mpr hΦ.rename_isHomogeneous⟩

private def tangentVector {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def chartColumns {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem det_tangentVector {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => tangentVector w s (chartColumns o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => tangentVector w s (chartColumns none t)) = 1 := by
      ext s t; simp [tangentVector, chartColumns, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => tangentVector w s' (chartColumns (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [tangentVector, chartColumns, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [tangentVector, chartColumns, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem hypersurface_hyp {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (hypersurfaceSystem Φ hΦ).Hyp (chartPoint y)
      (tangentVector fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have hder : ∀ o, aeval (chartPoint y) (pderiv (chart o) (rename chart Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename chart_injective, aeval_rename, chartPoint_comp_chart]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (chartPoint y) (rename chart Φ) = 0
    rw [aeval_rename, chartPoint_comp_chart, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (chartPoint y) (pderiv (Sum.inr ()) (rename chart Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (hder none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, tangentVector _ s l *
      aeval (chartPoint y) (pderiv l (rename chart Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [tangentVector, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = chart (some s) from rfl, hder,
      show (Sum.inr default : Fin n ⊕ Unit) = chart none from rfl, hder]
    field_simp
    ring

private theorem logHeight_sign {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem aeval_smul_of_isHomogeneous_field {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem threshold_nonneg (laws : ScaleLossLaws) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ threshold B F := by
  obtain ⟨h1, h2, -⟩ := (laws F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem threshold_add_le (laws : ScaleLossLaws) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : threshold A F + B ≤ threshold (A + B + 1) F := by
  obtain ⟨hA1, hA, hAm⟩ := (laws F).2 A
  obtain ⟨hC1, hC, -⟩ := (laws F).2 (A + B + 1)
  have hmono := hAm (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * scaleLoss A F ≤ A * scaleLoss (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * scaleLoss (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hC1 (by positivity)
  nlinarith

theorem gradientBoundOf : GradientBoundOf := by
  intro laws E G hG places quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      Bounded (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * threshold (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have hh0 := logHeight_nonneg x
  have hC0 : (0 : ℝ) ≤ finrank ℚ F * threshold (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (threshold_nonneg laws _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at hC0 ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, bounded_X (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have ht0 : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, aeval_smul_of_isHomogeneous_field hΦ, hx, mul_zero]
  have hdery : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    aeval_smul_of_isHomogeneous_field hΦ.pderiv t x
  have h0y : aeval y (pderiv none Φ) ≠ 0 := by
    rw [hdery]
    exact mul_ne_zero (pow_ne_zero _ ht0) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero ht0 (hz s)
  have hgrad : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [hdery, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ht0)]
  have hlogy : logHeight y = logHeight x := logHeight_smul_eq_logHeight x ht0
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := hypersurfaceSystem Φ hΦ with hS
  set x' := chartPoint y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.IsLead lead := fun _ => rfl
  have hyp : S.Hyp x' (tangentVector w) := hypersurface_hyp hΦ y hyΦ h0y
  have hN : S.NormalAt lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have hcardS : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', hpl⟩ := places S lead hl F x' (tangentVector w) hyp hN
  have hup : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.plucker (tangentVector w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => tangentVector w s (chartColumns o t)).det) := by
      funext o
      cases o with
      | none => simp [det_tangentVector, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, det_tangentVector, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ h0y]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_sign, zero_add]
    exact logHeight_comp_le (fun o => (⟨chartColumns o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.plucker (tangentVector w))
  have hblock : ∀ β', blockHeight S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have hone : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have hx'h : logHeight x' = logHeight x := (logHeight_chartPoint y).trans hlogy
  set e := sliceEquiv S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.Free lead ⊕ (LeadVar S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcardS]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, Bounded (2 ^ 2 ^ g') (sliceEq S lead i) := by
    rintro (s | i)
    · exact bounded_X_sub_one Nat.one_le_two_pow _
    · exact bounded_rename e.injective (bounded_rename chart_injective (bounded_mono hb hgg))
  rcases quot g' (S.Free lead) (LeadVar S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (sliceEq S lead) (frameNum e x') (frameDen e x') hcard hρ (bounded_frame hg2 e x') F
    (x' ∘ e.symm) (fun s => tangentVector w s.1 ∘ e.symm) (frameQuot x')
    (frameDeriv x' fun s => tangentVector w s.1)
    (tangent_slice S lead x' (tangentVector w) hyp hN) (frame_quot_eq e x')
    (fun s => frame_deriv_eq e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, hH0, hHb, hHx⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have hPh := isHomogeneous_homogenizeAt s₀ P
    refine ⟨homogenizeAt s₀ P, P.totalDegree,
      homogenizeAt_rename_ne_zero s₀ (fun s hs h => hs h.symm) hH0, hPh, ?_, ?_⟩
    · refine ⟨hPh.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (hHb.1.trans hE)), ?_⟩
      exact (sum_natAbs_coeff_homogenizeAt_le s₀ P).trans
        ((sum_natAbs_coeff_rename Subtype.val_injective H').le.trans
          (hHb.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (homogenizeAt s₀ P) = 0 := by
        rw [aeval_homogenizeAt s₀ P _ hy1, hP, aeval_rename]
        have hfree : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (sliceEquiv_symm_inl S lead s)).symm
        rw [hfree]
        exact hHx
      have hsc := aeval_smul_of_isHomogeneous_field hPh t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at hsc
      exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero _ ht0)
  · right
    let idx : S.Frame → S.Free lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have hfs : frameSum (S.frameJac lead x' (tangentVector w)) (S.frameU lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * threshold (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => hone l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, hcardS, nsmul_eq_mul]
            push_cast
            ring
    have hx'0 : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ hx'0
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hblocks : ∑ s, blockHeight S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [hblock, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have hG1 : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [hcardS]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have hthr : (finrank ℚ F : ℝ) * threshold (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * threshold (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (threshold_add_le laws (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [hgrad]
    rw [hblocks, hx'h] at hpl
    rw [hx'h] at hε
    linarith

end AbcNumberFields.Points
