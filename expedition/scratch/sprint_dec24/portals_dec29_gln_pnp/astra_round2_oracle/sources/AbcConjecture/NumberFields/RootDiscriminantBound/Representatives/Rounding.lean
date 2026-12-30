import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)

namespace Finish
variable {A : Host} {n : ℕ} {L : LiftScale A n}

private theorem two_le_ρ (h : L.Units) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_ge.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h9 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h9.trans hρ

private theorem two_le_ε (h : L.Units) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_ge.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have h25 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [LiftScale.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem cost_two_mul_div_rho_sub_one_le_eps_div (h : L.Units) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_ge.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.U_ge.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hlpos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := two_le_ρ h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h9 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have cge : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have u5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.κ_nonneg
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [LiftScale.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [LiftScale.ε]; positivity
        gcongr
end Finish

open Finish in
theorem finishOf : FinishOf := by
  intro hMostTorsionFarFromZeros hGram hPoint hMove A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk fy hD
    rep fam loc off pulls card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with hcdef
  have two := two_le_ρ h
  have cpos : 0 < c := by rw [hcdef]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.Fin' (k⁻¹ • y) := fy.smul k⁻¹
  obtain ⟨y₃, f₃, lab₃, D₃, d₃⟩ :=
    A.exists_round_smul (f1.clip c) (Fil.within_clip_self (k⁻¹ • y) c) 1
  have lab : HarderNarasimhan.IsIntegerLabel y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, hcdef, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at lab₃
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.D_smul k⁻¹ 0 y
    rw [Fil.addConst_zero] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.mv g, TameOperations.intLab_mv lab g, ?_⟩, ?_⟩
  · change A.D (A.toLeveledPartitionPartyModel.mv g y₃) ≤ D
    rw [A.D_mv g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).clip c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.height_clip_le f1 c
      _ ≤ D := hD1
  refine (hMostTorsionFarFromZeros L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.prob.1
  have hπ' : L.π ≤ 1 / 1000 := h.prob.2.1
  have m1 := (hMove L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have ek : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [ek] at m1
  have r3 : L.S.RepAt P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := hPoint L.S P w E hP m1.1 hE.1
    have gd0 : 0 ≤ gd L.S a 0 := Real.sqrt_nonneg _
    have gdU : gd L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have nk : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.κ_nonneg
      calc gd L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ gd0 (hGram L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt nk]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have clipd : dist ((L.S.pt w a P E).clip c) (L.S.pt w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := cost_two_mul_div_rho_sub_one_le_eps_div h gdU
      rwa [hcdef, NNReal.coe_natCast]
    have d1 : dist (A.reduceFiltration₂ P y₃) (A.reduceFiltration₂ P ((k⁻¹ • y).clip c)) ≤ 2 := by
      refine ((A.lipschitzWith_reduceFiltration P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.reduceFiltration₂ P ((k⁻¹ • y).clip c)) ((L.S.pt w a P E).clip c) ≤ e := by
      rw [A.reduceFiltration_clip]
      refine ((Fil.lipschitzWith_one_clip c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.reduceFiltration₂ P y₃) (A.reduceFiltration₂ P ((k⁻¹ • y).clip c)) (L.S.pt w a P E),
      dist_triangle (A.reduceFiltration₂ P ((k⁻¹ • y).clip c)) ((L.S.pt w a P E).clip c) (L.S.pt w a P E)]
  have r4 := (hMove L.S P Z w a y₃ _ _ hP r3).near y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := fam P hP
  have r5 := (hMove L.S P Z w a y₃ _ _ hP r4).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    pulls (by linarith)
  have fano0 : 0 ≤ L.S.fano (L.π + L.π + 100 * L.π) := by
    unfold Window.fano; positivity
  have fanoB := h.prob.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have cardR : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.fano (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.fano (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := two_le_ε h
  refine (hMove L.S P Z' w' a (g • y₃) _ _ hP r5).near (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end AbcNumberFields.DegreeFree.Layer.Bounded
