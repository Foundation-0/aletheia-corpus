import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications
import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber.FiberCurveBound.RedFib
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem sum_D {A : Arith} (d : Degree A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.D_mv (F.g v)⁻¹ (F.E.fin v)
    rw [F.lab v] at e ⊢
    have back : A.toLeveledPartitionPartyModel.mv (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem totalRange_eq_mul {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') :
    (F.E.RR : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem redFib_of : RedFib_of := by
  intro _hV hW _hR _hOff _hFin
  obtain ⟨-, -, -, -, -, -, -, -, -, mostAll, -, -, mostOfSum, mostNotDvd, -, -, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hok hH hT
  obtain ⟨-, hs2, hnode⟩ := hok
  obtain ⟨exc, exc0, excSum, gap⟩ := S.hA.goodReduction F.E
  have hRR : (F.E.RR : ℝ) = k * ρ := totalRange_eq_mul F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, exc P * Real.log (P : ℕ) ≤ 2 * ((k : ℝ) * ρ) * F.tot S := by
    intro t
    refine (excSum t).trans (le_of_eq ?_)
    rw [hRR, sum_D d F, F.H_eq]
    unfold Datum.tot
    ring
  have m1 := mostOfSum S exc (2 * ((k : ℝ) * ρ) * F.tot S) S.η exc0 S.η_pos hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hs2) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have hlog : 0 ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have hNv : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul hNv e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a4 := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have m2 := mostNotDvd S s.2 T hs2 (by push_cast; exact hb2)
  have m3 := mostAll S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧ IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => mostNotDvd S (s.1 - N v * s.2) T (sub_ne_zero.2 (hnode v)) (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨B1, c1, h1⟩ := m1
  obtain ⟨B2, c2, h2⟩ := m2
  obtain ⟨B3, c3, h3⟩ := m3
  refine ⟨B1 ∪ B2 ∪ B3, ?_, ?_⟩
  · have u1 := Finset.card_union_le (B1 ∪ B2) B3
    have u2 := Finset.card_union_le B1 B2
    have hc : ((B1 ∪ B2 ∪ B3).card : ℝ) ≤ B1.card + B2.card + B3.card := by
      have : (B1 ∪ B2 ∪ B3).card ≤ B1.card + B2.card + B3.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at c3
    calc ((B1 ∪ B2 ∪ B3).card : ℝ) ≤ B1.card + B2.card + B3.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.tot S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hB2⟩, hB3⟩ := hB
    have q1 : exc P ≤ S.η := h1 P hP hB1
    obtain ⟨q2, -⟩ := h2 P hP hB2
    have q3 := h3 P hP hB3
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun e => q2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (q3 v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨b1, b2⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have near := FiberClasses.dist_red_fib F.E F.gz P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((gap P E' red).2 s off).trans (by
        rw [hRR]
        exact mul_le_mul_of_nonneg_left q1 (by positivity))) hinj hP2 hP1
    exact ⟨q2, hinj, hP1, Real.le_sqrt_of_sq_le near⟩

end AbcNumberFields.E.Fiber.FiberCurveBound.RedFib
