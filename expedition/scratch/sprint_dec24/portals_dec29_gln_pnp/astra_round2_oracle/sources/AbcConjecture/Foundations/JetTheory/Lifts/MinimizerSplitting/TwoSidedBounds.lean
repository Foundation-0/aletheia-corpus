module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LowerBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

variable {K : Type} [Field K] [Infinite K] {W : LeveledPartitionPartyModel K} [W.IsDense] {L : CurveLat W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ}

private theorem le_mul_of_mul_le {ϑ P d B : ℝ} (hP : 0 ≤ P) (hϑ : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right hϑ hd]

private theorem sq_three {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem split_core {π P τ ϑ R m : ℝ} {N : ℕ} {x xc z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ ξ₀ ξ : Fil L.S}
    (hν : Spread ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hϑ : 1 ≤ ϑ * P) (hRP : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : Unif E) (hi : Indep E Z)
    (hx : ∀ i, InInvariantPolarCone (x i) ∧ Fix E (x i) ∧ InRange (xc i) R ∧ dist (xc i) (x i) ≤ τ) (n₀ : InInvariantPolarCone x₀) (f₀ : Fix E x₀)
    (hz : ∀ i, Fix Z (z i) ∧ InRange (z i) R ∧ nrm (z i) ≤ m) (hχ : InRange χ R) (fin : L.dgF χ ≠ ∞)
    (dgχ : ϑ * (L.dgF χ).toReal ≤ 1) (near : ∀ i, dist (L.evF (ν i) χ) (x i) ≤ 3) (near₀ : dist (L.evF c₀ χ) x₀ ≤ 3)
    (h₀ : L.IsMin ν ϑ z ξ₀) (r₀ : InRange ξ₀ R) (fix₀ : ∀ c, Fix Z (L.evF c ξ₀))
    (h : L.IsMin ν ϑ (fun i => xc i ⊞₂ z i) ξ) (r : InRange ξ (2 * R)) :
    dist (L.evF c₀ ξ) (x₀ ⊞₂ L.evF c₀ ξ₀) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have hϑ₀ : 0 ≤ ϑ := by nlinarith
  have hτ₀ : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (nrm_nonneg _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have zP : ∀ i, nrm (z i) ≤ P := fun i => ((hz i).2.1.nrm_le W.mass).1.trans hRP
  have hR : 0 ≤ R := (nrm_nonneg _).trans ((hz i₀).2.1.nrm_le W.mass).1
  have sumP : ∀ i, nrm (xc i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [nrm_box_le (xc i) (z i), ((hx i).2.2.1.nrm_le W.mass).1, zP i]
  have dχ := le_mul_of_mul_le hP₀ hϑ ENNReal.toReal_nonneg dgχ
  have d₀ := le_mul_of_mul_le hP₀ hϑ ENNReal.toReal_nonneg (min_le h₀ hϑ₀ zP).2
  have d := le_mul_of_mul_le hP₀ hϑ ENNReal.toReal_nonneg (min_le h hϑ₀ sumP).2
  have drop : 2 * (π * (2 * R * ((L.dgF χ).toReal + (L.dgF ξ₀).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := above (β := 7 / 2) hν hϑ₀ hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := xc) (fun i => by
    linarith [dist_triangle_right (xc i) (L.evF (ν i) χ) (x i), (hx i).2.2.2, near i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, finζ, low⟩ := below L (κ := 3 * τ) (ε := τ) hν hπ hϑ₀ (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) sumP h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) hτ₀ <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ ξ₀) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (degree_box_ne_top_and_le hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ finζ
    nlinarith [sq_nonneg (dist ζ ξ₀)]
  have fib := fibre_box hν hR hχ fin r₀ h₀.1 (min_nrm_le h₀ hϑ₀ fun i => (hz i).2.2) near near₀
    (fun i => (coneInner_comm _ _).trans (N_var hi (hx i).1 (hx i).2.1 (fix₀ _)))
    ((coneInner_comm _ _).trans (N_var hi n₀ f₀ (fix₀ _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (sq_three hm close (fib.trans (by linarith)))
  have last : dist (L.evF c₀ χ ⊞₂ L.evF c₀ ξ₀) (x₀ ⊞₂ L.evF c₀ ξ₀) ≤ 3 :=
    (dist_box _ _ _ _).trans (by simpa using near₀)
  linarith [dist_triangle4 (L.evF c₀ ξ) (L.evF c₀ (χ ⊞₂ ξ₀)) (L.evF c₀ χ ⊞₂ L.evF c₀ ξ₀) (x₀ ⊞₂ L.evF c₀ ξ₀),
    L.lipschitz_dist_evalFil_le c₀ ξ (χ ⊞₂ ξ₀), dist_comm ξ (χ ⊞₂ ξ₀)]

end AbcFoundations.JetTheory.MinimizerSplitting
