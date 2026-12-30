import PCurvature.Basic.FundamentalMatrix
import PCurvature.TraceFormula.Nuclear.Slope
import Mathlib.RingTheory.PowerSeries.Expand

namespace PCurvatureTheory.Trace

open PowerSeries Matrix

section Ring

variable {R ι κ : Type*} [CommRing R] [Fintype ι] {Q Q' a a' : ℕ}

theorem coeff_stretch (Q k : ℕ) (f : R⟦X⟧) : coeff k (stretch Q f) = if Q ∣ k then coeff (k / Q) f else 0 := coeff_mk ..

theorem stretch_eq_expand (hQ : Q ≠ 0) : stretch (R := R) Q = expand Q hQ := by
  ext f k
  rw [coeff_stretch, coeff_expand]

theorem stretch_stretch (hQ : Q ≠ 0) (hQ' : Q' ≠ 0) (f : R⟦X⟧) : stretch Q (stretch Q' f) = stretch (Q * Q') f := by
  rw [stretch_eq_expand hQ, stretch_eq_expand hQ', stretch_eq_expand (mul_ne_zero hQ hQ'), expand_mul]

theorem cartier_mul_stretch (ha : a < Q) (f g : R⟦X⟧) : cartier Q a (f * stretch Q g) = cartier Q a f * g := by
  ext k
  simp only [coeff_cartier, coeff_mul, coeff_stretch]
  refine (Finset.sum_of_injOn (fun x => (Q * x.1 + a, Q * x.2)) ?_ ?_ ?_ ?_).symm
  · intro x _ y _
    simp [Prod.ext_iff, ha.pos.ne']
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hx ⊢
    rw [← hx]
    ring
  · rintro ⟨x, y⟩ hx h
    rw [Finset.mem_antidiagonal] at hx
    rw [ite_eq_right, mul_zero]
    rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ k by by_contra! h; nlinarith)
    exact h ⟨(i, j), by simp, Prod.ext (by linarith) rfl⟩
  · simp [ha.pos]

theorem cartier_cartier (f : R⟦X⟧) : cartier Q' a' (cartier Q a f) = cartier (Q * Q') (Q * a' + a) f := by
  ext k
  simp only [coeff_cartier, mul_add, mul_assoc, add_assoc]

theorem cartier_derivative (hQ : Q ≠ 0) (f : R⟦X⟧) : cartier Q (Q - 1) (derivative f) = (Q : R) • derivative (cartier Q 0 f) := by
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hQ
  ext k
  simp only [coeff_cartier, coeff_derivative, coeff_smul, Nat.add_sub_cancel, smul_eq_mul]
  rw [show (Q + 1) * (k + 1) + 0 = (Q + 1) * k + Q + 1 by ring]
  push_cast
  ring

theorem dwork_vecMul (ha : a < Q) (g : Matrix ι ι R⟦X⟧) (M : Matrix ι κ R⟦X⟧) (h : ι → R⟦X⟧) (j : κ) :
    (dwork Q a g h ᵥ* M) j = cartier Q a ((h ᵥ* (g * M.map (stretch Q))) j) := by
  rw [← vecMul_vecMul]
  exact ((map_sum ..).trans (Finset.sum_congr rfl fun i _ => cartier_mul_stretch ha ..)).symm

theorem dwork_mul_dwork (ha : a < Q) (g g' : Matrix ι ι R⟦X⟧) :
    dwork Q' a' g' * dwork Q a g = dwork (Q * Q') (Q * a' + a) (g * g'.map (stretch Q)) :=
  LinearMap.ext fun h => funext fun j => by rw [Module.End.mul_apply, dwork_apply, dwork_vecMul ha, cartier_cartier, dwork_apply]

end Ring

section Field

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

theorem nabla_vecMul_fund (S : Sys K ι) (h : ι → K⟦X⟧) (j : ι) : (nabla S h ᵥ* S.fund) j = derivative ((h ᵥ* S.fund) j) := by
  have e (i : ι) : derivative (S.fund i j) = (S.q : K⟦X⟧)⁻¹ * ∑ k, (S.A i k : K⟦X⟧) * S.fund k j := by
    rw [← Sys.solves_iff.1 S.solves_fund, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simpa using S.unit.ne_zero), one_mul]
  simp only [vecMul, dotProduct, nabla_apply, map_sum, Derivation.leibniz, e, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [add_comm, Finset.sum_comm]
  simp only [mul_comm]

theorem vecMul_fund_injective (S : Sys K ι) : Function.Injective fun h : ι → K⟦X⟧ => h ᵥ* S.fund :=
  vecMul_injective_of_isUnit S.isUnit_fund

end Field

variable {K ι : Type*} [NormedField K] [Fintype ι] {S : Sys K ι} {Q a : ℕ} {g : Matrix ι ι K⟦X⟧} {f : ι → K⟦X⟧}

theorem nabla_mem_rows [IsUltrametricDist K] (hq : Unital S.q) (hf : f ∈ rows S.q ι) : nabla S f ∈ rows S.q ι :=
  (Nuclear.slope_nabla hq).mem_rows hf

theorem dwork_mem_rows [IsUltrametricDist K] {q : Polynomial K} (h : Stable q Q) (ha : a < Q) (hg : ∀ i j, Over q (g i j))
    (hf : f ∈ rows q ι) : dwork Q a g f ∈ rows q ι := (Nuclear.slope_dwork h ha hg).mem_rows hf

variable [CharZero K] [DecidableEq ι]

theorem IsFrobenius.dwork_vecMul_fund (h : IsFrobenius S Q g) (ha : a < Q) (f : ι → K⟦X⟧) (j : ι) :
    (dwork Q a g f ᵥ* S.fund) j = ∑ i, constantCoeff (g i j) • cartier Q a ((f ᵥ* S.fund) i) := by
  rw [dwork_vecMul ha, ← h.eq, ← vecMul_vecMul]
  refine (map_sum ..).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← map_smul, smul_eq_C_mul, mul_comm]
  rfl

theorem IsFrobenius.dwork_nabla (h : IsFrobenius S Q g) (f : ι → K⟦X⟧) :
    dwork Q (Q - 1) g (nabla S f) = (Q : K) • nabla S (dwork Q 0 g f) := by
  have hQ := h.stable.one_lt.pos
  refine vecMul_fund_injective S (funext fun j => ?_)
  simp only [smul_vecMul, Pi.smul_apply, nabla_vecMul_fund, h.dwork_vecMul_fund hQ, h.dwork_vecMul_fund (Nat.sub_lt hQ one_pos),
    cartier_derivative hQ.ne', map_sum, Derivation.map_smul, Finset.smul_sum, smul_comm (Q : K)]

end PCurvatureTheory.Trace
