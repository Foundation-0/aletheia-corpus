import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BetaSideDegrees
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BarDivisionDegree

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (formClass aExp betaExp leadExp leadPow degBound sizeBound clearExp stageExp frameOrd PartialFractions)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (InverseTower WittDegree LowSumDegree levelWeight oneCap lowSum twist)

namespace BetaSide
open BetaSideDegrees

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem deg_one_eq (a : Mon (constDepth 2 (m + 1))) :
    deg p 1 a = (Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, levelWeight, dv, Pi.one_apply, one_mul, smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [constDepth]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem weight_bounds {P : O K (constDepth 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (levelWeight p (constDepth 2 (m + 1))) N₀) :
    P ∈ weightedDegreeLE p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ weightedDegreeLE p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hdeg : ∀ a ∈ P.support, deg p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [deg_one_eq, hP (mem_support_iff.1 ha)]
  refine ⟨mem_dLe.2 fun a ha => (hdeg a ha).le, fun D hne hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hne (support_eq_empty.1 h)
  have h := mem_dLe.1 hD a ha
  rw [hdeg a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem barVar_dLe (ω : Letter r → ℝ) (y : Letter r) : barVar p K r m y ∈ weightedDegreeLE p (depOne r m) K ω (ω y) := by
  have h := BarDivDegree.barVar_pow_eq_monomial p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine mem_dLe.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), BarDivDegree.deg_single_bottom]
  simp

theorem bar_form_dLe {q : ℕ} {τ : Letter r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] h) ∈
      weightedDegreeLE p (depOne r m) K τ (n * pointWeight q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine dLe_mono (dLe_mul (dLe_pow (barVar_dLe τ Letter.numer) (d 0))
    (dLe_pow (barVar_dLe τ Letter.denom) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [numer_le_pointWeight (q := q) (τ := τ), denom_le_pointWeight (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem mul_mem_rel {I : Submodule K (O K (depOne r m))} {a b : ℝ} {x H : O K (depOne r m)}
    (hx : x ∈ I * weightedDegreeLE p (depOne r m) K 1 a) (hH : H ∈ weightedDegreeLE p (depOne r m) K 1 b) :
    H * x ∈ I * weightedDegreeLE p (depOne r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact dLe_mul hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section Numbers

theorem clear_le_aExp {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * clearExp s l m ≤ aExp q s l m := by
  unfold clearExp degBound aExp leadPow leadExp
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * TT m * (l + s))) = q * (m + 1) * TT m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * TT m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (TT m * (l - (2 * s + 1))) := by ring

theorem betaExp_le {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (betaExp r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold betaExp TT
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem pointWeight_one_le {q r : ℕ} (hq : 1 ≤ q) : pointWeight q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold pointWeight
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem cap_bound {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (clearExp s l m + aExp q s l m) ≤ oneCap q r s l m κ := by
  unfold oneCap
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold sizeBound
  have hle : clearExp s l m + aExp q s l m ≤
      leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (clearExp s l m + aExp q s l m) * 16
      = q * (48 * (r + 1)) * (clearExp s l m + aExp q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1)) := by
      ring

end Numbers

section UniversalConstants

theorem total_le {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r 1 + m * (((q : ℝ) - 1) * pointWeight q r 1) + (m + 1) * q) *
          (degBound s l m : ℝ) +
        ((aExp q s l m - (q - 1) * clearExp s l m : ℕ) : ℝ) * pointWeight q r 1 ≤ oneCap q r s l m κ ∧
      (aExp q s l m + degBound s l m : ℝ) * pointWeight q r 1 ≤ oneCap q r s l m κ := by
  have hχ : pointWeight q r 1 ≤ r + 1 := pointWeight_one_le hq
  have hχ0 : 0 ≤ pointWeight q r 1 := pointWeight_nonneg fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (clearExp s l m + aExp q s l m) : ℕ) : ℝ) ≤ oneCap q r s l m κ := by
    exact_mod_cast cap_bound hr
  have hK : ((aExp q s l m - (q - 1) * clearExp s l m : ℕ) : ℝ) ≤ aExp q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (clearExp s l m : ℝ) = (m + 1) * degBound s l m := by
    unfold clearExp
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ degBound s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ aExp q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * pointWeight q r 1 := mul_le_mul_of_nonneg_right h hχ0
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * pointWeight q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * pointWeight q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have e3 : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have e4 : ((aExp q s l m - (q - 1) * clearExp s l m : ℕ) : ℝ) * pointWeight q r 1 ≤ aExp q s l m * (r + 1) :=
    mul_le_mul hK hχ hχ0 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (degBound s l m : ℝ) + aExp q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) e4
      _ ≤ 3 * q * (r + 1) * ((m + 1) * degBound s l m + aExp q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1)) (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ oneCap q r s l m κ := hcap
  · calc (aExp q s l m + degBound s l m : ℝ) * pointWeight q r 1 ≤ (aExp q s l m + degBound s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * degBound s l m + aExp q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1)) (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ oneCap q r s l m κ := hcap

theorem degBound_le {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) (hk : sizeBound 1 q r s l m κ ≤ k) :
    degBound s l m ≤ k := by
  have h1 := cap_bound (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : oneCap q r s l m κ ≤ sizeBound 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : degBound s l m ≤ clearExp s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : clearExp s l m + aExp q s l m ≤ 3 * q * (r + 1) * (clearExp s l m + aExp q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end UniversalConstants

end BetaSide

open BetaSide BetaSideDegrees in
theorem betaSide : BetaSide := by
  intro hInv hW hRoot hLow hLSD hBDD hPF q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ weightedDegreeLE p _ K 1 ((degBound s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((degBound s l m : ℕ) : ℝ) := by
      unfold degBound TT
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ frameOrd p K m (θ v) r (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨hPw, hPD⟩ := weight_bounds hhom
  have hN : N₀ ≤ p ^ m * degBound s l m := hPD _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (O K (depOne r m)),
      Y = WittVector.map C c' * uni p (depOne r m) K Letter.beta ^ r * uni p (depOne r m) K Letter.core := ⟨_, rfl⟩
  have hYle : ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) → CoeffLe p K r m τ (q * pointWeight q r τ) Y := fun τ hτ => by
    rw [hY]
    exact core_coeffLe hW hτ hq c'
  have hsplit : formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * relPointOne p K r m (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* O K (depOne r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [relPointOne_zero, hY]
    linear_combination (-formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 hw2 hw3 using fun v => exists_tower (r := r) (m := m) hInv (coLinearWitt p K r m g₀ θ v)
  have hyfree : ∀ v, coLinearWitt p K r m g₀ θ v ∈ BetaBottomFree p K r m := fun v =>
    Subring.mul_mem _ (const_mem_betaBottomFree g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (universalPoint_mem_betaBottomFree (by simp)) (Subring.mul_mem _ (const_mem_betaBottomFree _) (universalPoint_mem_betaBottomFree (by simp))))
  have hdiv : ∀ v, ∃ R, lowSum p K m P
      ![WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer,
        WittVector.map C (θ v) * (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          uni p (depOne r m) K Letter.numer) + Y * w v]
      ![0, WittVector.map C c' * relPointOne p K r m (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 0 * w v] =
        barVar p K r m Letter.beta ^ betaExp r s l m * R := by
    intro v
    have hYw : Y * w v = uni p (depOne r m) K Letter.beta ^ r *
        (WittVector.map C c' * uni p (depOne r m) K Letter.core * w v) := by
      rw [hY]
      ring
    rw [hYw]
    have hc : (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : Var (depOne r m) | x ≠ betaBottom r m} :=
      Subalgebra.pow_mem _ (mem_betaBottomFree.1 (hyfree v) 0) _
    have hL := Subring.mul_mem _ (teichmuller_mem_betaBottomFree hc) (universalPoint_mem_betaBottomFree (p := p) (K := K) (r := r) (m := m)
      (l := Letter.numer) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (const_mem_betaBottomFree c') (universalPoint_mem_betaBottomFree (p := p) (K := K)
      (r := r) (m := m) (l := Letter.core) (by simp))) (hw3 v (hyfree v))
    exact hLow p K r m (θ v) r _ P Letter.beta _ _ _ (betaExp r s l m) (hframe v) (betaExp_le hr hl)
      fun j _ => ⟨notMem_vars_of_mem_betaBottomFree hL j, notMem_vars_of_mem_betaBottomFree hU j⟩
  choose R hR using hdiv
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hRdeg : ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * degBound s l m - N₀) * R v ∈
        weightedDegreeLE p (depOne r m) K τ ((((q : ℝ) - 1) * ((m + 1) * (degBound s l m : ℝ)) + degBound s l m) *
          pointWeight q r τ - betaExp r s l m * τ Letter.beta) := by
    intro τ hτ v
    have hy := coLinearWitt_coeffLe (m := m) hW hτ hq g₀ θ v
    have hdeg := root_degree hW hLSD hτ hq (θ v) hy
      (hw2 v τ _ (mul_nonneg hq1 (pointWeight_nonneg hτ)) hτ hy)
      (hYle τ hτ) (relPointOne_coeffLe hW hτ hq (leadPow q m) c' g₀ θ s₀ n₀ M)
      P N₀ (degBound s l m) hPw hN
    refine hBDD p K r m Letter.beta (betaExp r s l m) _ _ τ _ ?_ hdeg
    rw [hR v]
    ring
  have hg' : twist p K m g₀ ≠ 0 := (hg₀.map (twist p K m)).ne_zero
  have hθ' : Function.Injective fun v => twist p K m (θ v) := fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, hhh, hsum⟩ := hPF K q (clearExp s l m) (aExp q s l m) (twist p K m g₀)
    (fun v => twist p K m (θ v)) hq hg' hθ' (clear_le_aExp hl) (X 0 ^ aExp q s l m) (isHomogeneous_X_pow _ _)
  have hbar : barVar p K r m Letter.numer ^ aExp q s l m = ∑ v, bar p (depOne r m) K
      (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
        (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * degBound s l m)) := by
    have h := congrArg (fun f => bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, bar_coLinear] at h
    rw [barVar, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, clearExp]
  obtain ⟨htot, htot'⟩ := total_le (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * clearExp s l m ≤ aExp q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (clear_le_aExp hl)
  have hKcast : ((aExp q s l m - (q - 1) * clearExp s l m : ℕ) : ℝ) =
      aExp q s l m - ((q : ℝ) - 1) * ((m + 1) * degBound s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold clearExp
    push_cast
    ring
  have hτdeg : ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
          (((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * degBound s l m - N₀) * R v) ∈
        weightedDegreeLE p (depOne r m) K τ ((aExp q s l m + degBound s l m) * pointWeight q r τ -
          betaExp r s l m * τ Letter.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ => dLe_mono (dLe_mul (bar_form_dLe (q := q) (hhh v)) (hRdeg τ hτ v)) ?_
    rw [hKcast]
    nlinarith
  refine ⟨_, ?_, dLe_mono (hτdeg 1 fun _ => zero_le_one) ?_, hτdeg⟩
  · rw [hbar, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : Letter r, (0 : ℝ) ≤ (1 : Letter r → ℝ) l := fun _ => zero_le_one
    have hy := coLinearWitt_coeffLe (m := m) hW hτ1 hq g₀ θ v
    have hw := hw2 v 1 _ (mul_nonneg hq1 (pointWeight_nonneg hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := point_coeffLe hW hτ1 hq (θ v) hy hw (hYle 1 hτ1)
      (relPointOne_coeffLe hW hτ1 hq (leadPow q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 0 c' Y (w v) P N₀
      (degBound s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast degBound_le hq hr hk)
      (mul_nonneg (by nlinarith) (pointWeight_nonneg hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hq1 (pointWeight_nonneg hτ1))) hL hx1 hw
    have h2 := mul_mem_rel h1 (bar_form_dLe (q := q) (τ := 1) (hhh v))
    have h3 : bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
        (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * degBound s l m)) *
          ev K (constDepth 2 (m + 1)) (pointAB p K r m) P -
        barVar p K r m Letter.beta ^ betaExp r s l m *
          (bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
            (((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * degBound s l m - N₀) * R v)) =
        bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
          ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * degBound s l m)) *
            ev K (constDepth 2 (m + 1)) (pointAB p K r m) P -
          ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * degBound s l m - N₀) *
            lowSum p K m P
              ![WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  uni p (depOne r m) K Letter.numer,
                WittVector.map C (θ v) * (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  uni p (depOne r m) K Letter.numer) + Y * w v]
              ![0, WittVector.map C c' * relPointOne p K r m (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => dLe_mono hx htot
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ betaExp r s l m := Nat.cast_nonneg _
    linarith

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
