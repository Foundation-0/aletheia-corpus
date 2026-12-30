import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

noncomputable section

theorem psi_x {l : ℂ} (Λ : Lat l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.psi z (Fin.castAdd 4 i) = Λ.xz i (z i) := by
  rw [Lat.psi, Fin.addCases_left]

theorem psi_y {l : ℂ} (Λ : Lat l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.psi z (Fin.natAdd 4 i) = Λ.yz i (z i) := by
  rw [Lat.psi, Fin.addCases_right]

theorem cubic_eval_weierstrassP_eq_sq (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (shiftedWeierstrassCubic L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [shiftedWeierstrassCubic, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem latticeCubic_monic (L : PeriodPair) (c : ℂ) : (shiftedWeierstrassCubic L c).Monic := by
  unfold shiftedWeierstrassCubic
  monicity!

theorem latticeCubic_natDegree_le (L : PeriodPair) (c : ℂ) : (shiftedWeierstrassCubic L c).natDegree ≤ 3 := by
  unfold shiftedWeierstrassCubic
  compute_degree

theorem sep_of_three (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 r3 : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval r3 = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) : P.Separable := by
  have hne : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {r3} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {r3} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots hne]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {r3} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits hne (IsAlgClosed.splits P), ← heq]
  exact hnd

def half (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem half_mem (L : PeriodPair) (a b : ℚ) :
    half L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem half_sub (L : PeriodPair) (a b a' b' : ℚ) :
    half L a b - half L a' b' = half L (a - a') (b - b') := by
  simp only [half]
  push_cast
  ring

theorem derivWeierstrassP_half_eq_zero (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (half L a b) = 0 := by
  have h2 : half L (2 * a) (2 * b) ∈ L.lattice := (half_mem L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (half L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (half L a b) ⟨_, h2⟩
  have e : half L a b - half L (2 * a) (2 * b) = -half L a b := by
    simp only [half]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (half L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem latticeCubic_separable (hinj : WeierstrassPairInjective) (L : PeriodPair) (c : ℂ) : (shiftedWeierstrassCubic L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (shiftedWeierstrassCubic L c).eval (PeriodPair.weierstrassP L (half L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [cubic_eval_weierstrassP_eq_sq L c _ (fun h => hn ((half_mem L a b).1 h)), derivWeierstrassP_half_eq_zero L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (half L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (half L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (half L a b) (half L a' b') (fun h => hn ((half_mem L a b).1 h))
      (fun h => hn' ((half_mem L a' b').1 h)) (by linear_combination heq)
      (by rw [derivWeierstrassP_half_eq_zero L a b ha hb, derivWeierstrassP_half_eq_zero L a' b' ha' hb'])
    rw [half_sub, half_mem] at h
    exact hd h
  exact sep_of_three _ (latticeCubic_monic L c) (latticeCubic_natDegree_le L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem directionalDerivation_abscissa {l : ℂ} (Λ : Lat l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.dv v (xv i) = v i • (2 * yv i) := by
  simp only [Lat.dv, Lat.dI, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, xv,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem dv_yv_eq_smul_aeval_derivative {l : ℂ} (Λ : Lat l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.dv v (yv i) = v i • Polynomial.aeval (xv i) (Polynomial.derivative (Λ.fc i)) := by
  simp only [Lat.dv, Lat.dI, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, yv,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain IsogenyEstimate.TranscendenceArgument.Z

theorem Z1b_holds : IsogenyEstimate.TranscendenceArgument.Z.Z1b := by
  intro l Λ z hz b hb
  have hle : productCurveIdeal Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.psi z)).toRingHom := by
    rw [productCurveIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.blk i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [xv, yv, MvPolynomial.aeval_X, psi_x, psi_y, Polynomial.coe_aeval_eq_eval,
      Lat.fc, Lat.xz, Lat.yz]
    rw [cubic_eval_weierstrassP_eq_sq _ _ _ hzi]
    ring
  exact hle hb

theorem Z1s_holds : IsogenyEstimate.TranscendenceArgument.Z.Z1s := by
  intro hinj l Λ i
  exact latticeCubic_separable hinj _ _

theorem Z1c_holds : IsogenyEstimate.TranscendenceArgument.Z.Z1c := by
  intro hinj l Λ p hp hcurv i c hxc v hv
  by_contra hvi
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have hinjQ : Function.Injective (algebraMap ℂ (Pol ⧸ p)) := (algebraMap ℂ (Pol ⧸ p)).injective
  have hx : π (xv i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.dv v (xv i) ∈ p := by
    have := hv _ hxc
    simpa using this
  have hy : yv i ∈ p := by
    rw [directionalDerivation_abscissa] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : Pol ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (hinjQ (h.trans (map_zero _).symm)) (mul_ne_zero hvi two_ne_zero)
    · exact h
  have hev : ∀ P : Polynomial ℂ, π (Polynomial.aeval (xv i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.fc i).eval c = 0 := by
    have hc : yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i) ∈ p := hcurv (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, hev] at hc
    apply hinjQ
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.fc i)).eval c = 0 := by
    have hd := hv _ hy
    rw [dv_yv_eq_smul_aeval_derivative, hπ, map_smul, hev, Algebra.smul_def, ← map_mul] at hd
    have := hinjQ (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hvi
    · exact h
  have hs := (Z1s_holds hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end IsogenyEstimate.TranscendenceArgument
