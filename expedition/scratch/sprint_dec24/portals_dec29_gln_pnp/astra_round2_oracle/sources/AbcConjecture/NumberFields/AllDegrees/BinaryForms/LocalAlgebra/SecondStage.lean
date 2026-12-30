import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.StagesStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Form
open AbcNumberFields.BinaryForm (aExp sizeBound stageExp stepBase leadPow)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (twist)

namespace SecondStep

theorem bar_mem_dLe {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (Letter r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : bar p (depOne r m) K f ∈ weightedDegreeLE p (depOne r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_dLe.2 fun b hb => ?_
  rw [mem_dEq.1 (bar_mem_dEq (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem bar_mul_mem {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (O K (depOne r m))}
    {x f : MvPolynomial (Letter r) K} {n : ℕ} (hx : bar p (depOne r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    bar p (depOne r m) K (x * f) ∈ S * weightedDegreeLE p (depOne r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (bar_mem_dLe f hf)

theorem totalDegree_mul_le {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem size_facts (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    formExp q s l m κ 1 = 8 * stepBase q s l m κ ∧ 24 * stepBase q s l m κ ≤ sizeBound 1 q r s l m κ / 2 := by
  refine ⟨by simp [formExp, stageExp], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold sizeBound
  simp only [stageExp]
  set T := leadPow q m + BinaryForm.clearExp s l m + aExp q s l m
  set S := stepBase q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end SecondStep

open SecondStep in
theorem secondStep : SecondStep := by
  intro hRel hL0 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := size_facts q s l m κ r hq hr
  set Kb := JetTheory.Kb p
  set aP := aExp q s l m with haP
  set B := stepBase q s l m κ with hB
  set G := formExp q s l m κ 1
  set N := sizeBound 1 q r s l m κ / 2
  set c := twist p Kb m M
  have hc : c ≠ 0 := (hM.map (twist p Kb m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hL0 Kb r h δ G c h0 hh hc
  set a := (X Letter.numer : MvPolynomial (Letter r) Kb)
  set u := (C c⁻¹ ^ G : MvPolynomial (Letter r) Kb) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (aP + δ) = a ^ aP * aeval ![a, X Letter.denom] h * (u * Q₁) + a ^ G * (u * a ^ aP * Q₂) +
      (X Letter.bezoutA * a + X Letter.bezoutB * X Letter.denom - C c) * (u * a ^ aP * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ aP) * hE - (a ^ δ * a ^ aP) * hu1
  have hB1 : aP + κ + 1 ≤ B := by rw [haP, hB, stepBase]
  have hk1 : 1 ≤ k := by omega
  have hbez : bar p (depOne r m) Kb (X Letter.bezoutA * a + X Letter.bezoutB * X Letter.denom - C c) ∈
      relIdealOne p Kb r m k (oneRelations p Kb r (leadPow q m) g₀ θ s₀ n₀ M) := by
    have e : (X Letter.bezoutA * a + X Letter.bezoutB * X Letter.denom - C c : MvPolynomial (Letter r) Kb) =
        map (twist p Kb m) (oneRelations p Kb r (leadPow q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, oneRelations, formRelation]
    rw [e]
    exact hRel p Kb r m k _ 4 hk1
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ aP).totalDegree ≤ aP := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (bar_mul_mem ?_ ?_) (bar_mul_mem ?_ ?_)) (bar_mul_mem ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := totalDegree_mul_le hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := totalDegree_mul_le (totalDegree_mul_le hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hbez)
  · have := totalDegree_mul_le (totalDegree_mul_le hu0 haK) h3
    omega

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
