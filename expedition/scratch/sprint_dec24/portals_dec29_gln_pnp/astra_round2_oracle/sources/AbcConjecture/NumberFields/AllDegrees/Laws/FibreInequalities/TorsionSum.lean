import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TorsionSum
variable {A : Host} {k : ℕ} (E : A.B.IntegerNodeData₂ k)

theorem word_gam (e : ℕ) : A.B.Word (E.Gam e) :=
  (E.word_hFam (fun v => (E.fin v).2) e e).2

theorem fin_fib (h₀ : E.Off (0, 1)) : A.Fin' (E.fib (0, 1)) := by
  rw [← E.hnCurve_fiber_of_off h₀]
  refine ⟨(E.finite_range_hnCurve_step.image (·.fib (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [HarderNarasimhan.Data.hnCurve_fiber_step, E.labelWordSubbundle_fib _ h₀.1]
  exact PP.Word.map _ (E.word_hFam (fun v => (E.fin v).2) _ _).1

theorem intLab_fib (h₀ : E.Off (0, 1)) : HarderNarasimhan.IsIntegerLabel (E.fib (0, 1)) E.RR :=
  E.hnCurve_fiber_of_off h₀ ▸ E.intLab_fib h₀.1

theorem one_le_H (hR : 1 ≤ E.RR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.gz v = 0 := by
    ext i j
    have : (E.gz v i j).natAbs ≤ supNorm (E.gz v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.gz v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem margin_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * mg (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hH'
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [mg]
  push_cast at this ⊢
  linarith

theorem sum_range_deg_step_eq (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end TorsionSum

open TorsionSum in
theorem torsionSum (hStep : TorsionStep) (hSec : SectionDegree) (hSum : HeightAsSum) : TorsionSum := by
  intro A k E h₀ s
  have hD := hSum A _ E.RR (fin_fib E h₀) (intLab_fib E h₀)
  have lhs : ∑ ℓ ∈ s, tauZero A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.RR),
      ∑ ℓ ∈ s, (A.B.tauAtE ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1))).toReal * Real.log ℓ := by
    simp only [tauZero, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.D_nonneg (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.RR with hR | hR
  · have exists_place_above₆ : A.D (E.fib (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [exists_place_above₆, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.RR),
        ∑ ℓ ∈ s, (A.B.tauAtE ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.Gam e) - A.dg.deg (E.Gam (e + 1))) + A.deg ((E.fib (0, 1)).step ((E.RR : ℝ) - e)) +
            4 * mg (4 * E.RR) := fun e he => by
      have step := hStep A E h₀ s e
      have margin : mg (2 * e + 2) ≤ mg (4 * E.RR) := margin_mono₂ (by have := Finset.mem_range.1 he; omega)
      linarith
    have tele : ∑ e ∈ Finset.range (2 * E.RR), (A.dg.deg (E.Gam e) - A.dg.deg (E.Gam (e + 1))) =
        A.dg.deg (E.Gam 0) - A.dg.deg (E.Gam (2 * E.RR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.RR), A.deg ((E.fib (0, 1)).step ((E.RR : ℝ) - e)) =
        -A.D (E.fib (0, 1)) := by
      rw [sum_range_deg_step_eq, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, tele, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := hSec A E (2 * E.RR) (by omega) hR
    rw [Finset.sum_neg_distrib] at gam
    have top := A.dg.nonpos _ (word_gam E 0)
    have hH := one_le_H E hR
    have margin := margin_le hR hH
    have hlog : 0 ≤ Real.log (2 * E.H * E.RR) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.RR := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.RR : ℝ) ^ 2 * Real.log (2 * E.H * E.RR) := mul_nonneg (by positivity) hlog
    nlinarith

end AbcNumberFields.DegreeFree.Laws.CurveB
