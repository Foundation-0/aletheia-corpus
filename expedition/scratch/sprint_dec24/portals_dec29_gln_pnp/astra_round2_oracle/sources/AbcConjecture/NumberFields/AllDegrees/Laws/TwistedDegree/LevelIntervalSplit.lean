import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistA
open AbcFoundations HCone AbcNumberFields.DegreeFree.Layer

private theorem sum_Ioc_int_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_Ioc_int_shift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem rest_step_int {A : Host} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Heights.FiltrationInterval.rest_step]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem windowSplit : WindowSplit := by
  intro A y R hy a L χ h₀ h₁
  have hyM : HarderNarasimhan.IsIntegerLabel y (R + L + a.natAbs) := hy.of_le (by omega)
  have hrM : HarderNarasimhan.IsIntegerLabel (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Heights.FiltrationInterval.intLab_rest a L hy).of_le (by omega)
  have hyI := hyM.integral_step χ h₀ h₁
  have hrI : ∫ c, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_step χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hrI
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high hRM
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.within.high _ hj', h₀]
    have hyS := sum_Ioc_int_split (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hyS2 := sum_Ioc_int_split (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hyS3 := sum_Ioc_int_split (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := sum_Ioc_int_split (fun i => χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := sum_Ioc_int_shift (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [rest_step_int, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [rest_step_int, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a]) (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hrI).symm

end AbcNumberFields.DegreeFree.Laws.TwistA
