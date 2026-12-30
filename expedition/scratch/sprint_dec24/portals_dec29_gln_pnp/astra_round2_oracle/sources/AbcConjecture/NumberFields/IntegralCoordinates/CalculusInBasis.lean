module
public import AbcConjecture.NumberFields.IntegralCoordinates.Statements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

namespace CalcAppliesInBasisAux

theorem lp_zero : lp 0 = 0 := by simp [lp]

theorem lp_mul_le (x y : ℤ) : lp (x * y) ≤ lp x + lp y := by
  unfold lp
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem lp_mono {x y : ℤ} (h : |x| ≤ |y|) : lp x ≤ lp y := by
  unfold lp
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem lp_abs (x : ℤ) : lp |x| = lp x := by
  unfold lp
  rw [Int.cast_abs, abs_abs]

theorem lp_pow_le (x : ℤ) (n : ℕ) : lp (x ^ n) ≤ n * lp x := by
  induction n with
  | zero => simp [lp]
  | succ n ih =>
    rw [pow_succ]
    have := lp_mul_le (x ^ n) x
    push_cast
    linarith

theorem lp_sign (b : Prop) [Decidable b] (r : ℤ) : lp ((if b then 1 else -1) * r) = lp r := by
  split_ifs
  · rw [one_mul]
  · unfold lp
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem one_le_cTh (k : ℕ) : 1 ≤ cTh k := Nat.succ_le_of_lt (by unfold cTh; positivity)

theorem cTh_mono {d k : ℕ} (h : d ≤ k) : cTh d ≤ cTh k := by
  unfold cTh
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem cNf_mono {d k : ℕ} (h : d ≤ k) : normFormCoeffConst d ≤ normFormCoeffConst k := by
  unfold normFormCoeffConst
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem cRel_mono {d k : ℕ} (h : d ≤ k) : cRel d k ≤ cRel k k := by
  unfold cRel
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem mul_cTh_le_integralCoordDegreeBound (k : ℕ) : 32 * (k + 1) ^ 2 * cTh k ≤ integralCoordDegreeBound k := by
  unfold integralCoordDegreeBound
  exact Nat.mul_le_mul_left _ (by omega)

theorem cRel_add_cTh_le_integralCoordDegreeBound (k : ℕ) : cRel k k + cTh k ≤ integralCoordDegreeBound k := by
  unfold integralCoordDegreeBound
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc cRel k k + cTh k ≤ 1 * (cRel k k + normFormCoeffConst k + cTh k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (cRel k k + normFormCoeffConst k + cTh k) := Nat.mul_le_mul_right _ h1

theorem normFormCoeffConst_le_integralCoordDegreeBound (k : ℕ) : normFormCoeffConst k ≤ integralCoordDegreeBound k := by
  unfold integralCoordDegreeBound
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc normFormCoeffConst k ≤ 1 * (cRel k k + normFormCoeffConst k + cTh k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (cRel k k + normFormCoeffConst k + cTh k) := Nat.mul_le_mul_right _ h1

theorem integralCoordDegreeBound_lower_bounds {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * cTh d ≤ integralCoordDegreeBound k ∧ cRel d k + 1 ≤ integralCoordDegreeBound k ∧ normFormCoeffConst d ≤ integralCoordDegreeBound k ∧ 20 * d * cTh d ≤ integralCoordDegreeBound k ∧
      2 * k + 2 ≤ integralCoordDegreeBound k ∧ cTh d ≤ integralCoordDegreeBound k := by
  have b := mul_cTh_le_integralCoordDegreeBound k
  have c1 := cTh_mono hdk
  have t1 := one_le_cTh k
  have kk : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * cTh d ≤ 32 * (k + 1) ^ 2 * cTh k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (cNf_mono hdk).trans (normFormCoeffConst_le_integralCoordDegreeBound k), ?_, ?_, ?_⟩
  · have := cRel_mono (k := k) hdk
    have := cRel_add_cTh_le_integralCoordDegreeBound k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans kk))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * cTh k := Nat.mul_le_mul_left _ t1
    have e3 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : cTh d ≤ 20 * k ^ 2 * cTh d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem cast_eval {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_aeval_eq {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_homog {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (homog Δ e P) = Δ ^ e * eval x P := by
  unfold homog
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hdeg : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  rw [this]
  ring

theorem normInt {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end CalcAppliesInBasisAux

open CalcAppliesInBasisAux in
theorem calc_applies_in_basis : CalcAppliesInBasis := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk hn0 hnk _ hNdeg hNcoef hNf hρ'deg hρ'coef hρ'id hC hJ₀ hJ hz hρ hst hM hMJ
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := integralCoordDegreeBound_lower_bounds hdk hk
  have hD : 1 ≤ discrSize F := one_le_discrSize F
  have hD0 : 0 ≤ discrSize F := by linarith only [hD]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (integralCoordDegreeBound k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (integralCoordDegreeBound_pos k)
  have hWdef : (((Q + 1) * integralCoordDegreeBound k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (integralCoordDegreeBound k : ℝ) := by push_cast; ring
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hWD : (((Q + 1) * integralCoordDegreeBound k : ℕ) : ℝ) * discrSize F ≤ J := hJ
  have hSD : (integralCoordDegreeBound k : ℝ) * discrSize F ≤ J := by
    have : (integralCoordDegreeBound k : ℝ) ≤ (((Q + 1) * integralCoordDegreeBound k : ℕ) : ℝ) := by
      rw [hWdef]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [hQ0])
    exact (mul_le_mul_of_nonneg_right this hD0).trans hWD
  have hJ0 : 0 < J := by nlinarith only [hSD, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ integralCoordDegreeBound k → (c : ℝ) * discrSize F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans hSD
  have hQ : ∀ y : ℝ, y ≤ (integralCoordDegreeBound k : ℝ) * discrSize F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((integralCoordDegreeBound k : ℝ) * discrSize F) := mul_le_mul_of_nonneg_left hy hQ0
    have h2 : 0 ≤ (integralCoordDegreeBound k : ℝ) * discrSize F := mul_nonneg (by positivity) hD0
    rw [hWdef] at hWD
    linarith only [h1, h2, hWD]
  generalize hWg : (((Q + 1) * integralCoordDegreeBound k : ℕ) : ℝ) = W at hWdef hWD hρ'coef
  have hdO : weightShift k * J = J / (20 * (k : ℝ) ^ 2) := by unfold weightShift; ring
  have hdO1 : weightShift k ≤ 1 / 20 := by
    unfold weightShift
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hkR]
  have hdO0 : 0 ≤ weightShift k := by unfold weightShift; positivity
  have hzC : ∀ q : ι × Fin d, lp (co (z q.1) q.2) ≤ (τ q.1 + weightShift k) * J ∧ τ q.1 + weightShift k ≤ 1 / 4 := by
    intro q
    have h1 := hT.logSizeCoordinateLe (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (cTh d : ℝ) * discrSize F ≤ weightShift k * J := by
      rw [hdO, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, hdO1]⟩
  have hρC : ∀ q : κ × Fin d, Slow (integralCoordDegreeBound k) Q J (ρ' q) := by
    intro q
    refine ⟨(hρ'deg q).trans (by omega), fun m => ?_⟩
    have h1 := hρ'coef q m
    have hWpos : 0 < W := by rw [hWdef]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg hJ0.le hWpos.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J hWpos.ne'
    have hDx : discrSize F ≤ J / W := by rw [le_div_iff₀ hWpos]; linarith only [hWD]
    have c2 : (1 : ℝ) + cRel d k ≤ integralCoordDegreeBound k := by exact_mod_cast (by omega : 1 + cRel d k ≤ integralCoordDegreeBound k)
    have h2 : (cRel d k : ℝ) * discrSize F ≤ cRel d k * (J / W) :=
      mul_le_mul_of_nonneg_left hDx (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + cRel d k) * (J / W) ≤ integralCoordDegreeBound k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : lp ((ρ' q).coeff m) ≤ integralCoordDegreeBound k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * lp ((ρ' q).coeff m) ≤ Q * (integralCoordDegreeBound k * (J / W)) := mul_le_mul_of_nonneg_left h4 hQ0
    have hxW' : ((Q : ℝ) + 1) * integralCoordDegreeBound k * (J / W) = J := by rw [← hWdef]; exact hxW
    have h6 : 0 ≤ (integralCoordDegreeBound k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, hxW', h6]
  have hzero : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (hρ'id i)
    rw [eval_aeval_eq] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, eval_homog _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, cast_eval]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [hNf, ← hT.coord x, map_mul, normInt, hT.rank]
  have huO : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (basisPlace co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold basisPlace
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hstC : ∀ j < s, (∀ _f : Unit, Slow (integralCoordDegreeBound k) Q J (basisPlace co Nf z u j) ∧ g j ≤ integralCoordDegreeBound k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (basisPlace co Nf z u j) ∧
        lp (eval (fun q : ι × Fin d => co (z q.1) q.2) (basisPlace co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (basisPlace co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (basisPlace co Nf z u j))) ∧
      0 ≤ γ j + weightShift k * k ∧
      γ j + weightShift k * k + 1 / (integralCoordDegreeBound k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (lp (eval (fun q : ι × Fin d => co (z q.1) q.2) (basisPlace co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, hNJ, hγ0, hgap⟩ := hst j hj
    have hN0 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, lp_zero, zero_div, mul_zero] at hgap
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [hgap, hγ0, this]
    have hv0 : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) hN0
    have hlow : lp (Algebra.norm ℤ (z (u j))) ≤ lp (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply lp_mono
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have hup : lp (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := lp_mul_le (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := lp_pow_le Δ d
      have e3 : (d : ℝ) * lp Δ ≤ d * (cTh d * discrSize F) :=
        mul_le_mul_of_nonneg_left hT.lpΔ (Nat.cast_nonneg _)
      have e4 := hA _ f4
      push_cast at e4
      linarith only [e1, e2, e3, e4, hNJ]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg hγ0 (mul_nonneg hdO0 (Nat.cast_nonneg _)), ?_⟩
    · unfold basisPlace
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold basisPlace
      rw [coeff_C_mul, lp_sign]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : lp ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ normFormCoeffConst d * discrSize F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact hNcoef b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), lp_zero]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (normFormCoeffConst d : ℝ) ≤ integralCoordDegreeBound k := by exact_mod_cast f3
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [huO]
      exact abs_pos.mpr hv0
    · rw [huO, lp_abs]
      exact hup
    · rw [Fintype.sum_unique, huO, lp_abs]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have e1 : weightShift k * k = 1 / 20 * (1 / k) := by
        unfold weightShift
        field_simp
      have h2k : (2 * k : ℝ) ≤ integralCoordDegreeBound k := by exact_mod_cast (by omega : 2 * k ≤ integralCoordDegreeBound k)
      have e2 : 1 / (integralCoordDegreeBound k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) h2k
      have e3 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (lp (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (lp (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlow hJ0.le) (Nat.cast_nonneg _)
      have hk1 : (0 : ℝ) < 1 / k := by positivity
      linarith only [hgap, e1, e2, e3, hmono, hk1]
  have hMC : lp (M * Δ) ≤ (integralCoordDegreeBound k : ℝ) * J := by
    have e1 := lp_mul_le M Δ
    have e2 := hT.lpΔ
    have e3 := hA _ f6
    have e4 : ((k : ℝ) + 1) * J ≤ integralCoordDegreeBound k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ integralCoordDegreeBound k)) hJ0.le
    linarith only [e1, e2, e3, e4, hMJ]
  obtain ⟨p, hp, hpM, hpk, hv⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => basisPlace co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + weightShift k) (fun j => γ j + weightShift k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨hρC q, hzero q⟩) hstC (mul_ne_zero hM hT.ne) hMC
  exact ⟨p, hp, hpM, hpk, fun G hG => hv G hG⟩

end AbcNumberFields
