module

public import AbcConjecture.Foundations.Tiling.Array
public import AbcConjecture.Foundations.Tiling.ClosedArrays.CausalBounds
import AbcConjecture.Foundations.Tiling.ClosedArrays.Entries
import AbcConjecture.Foundations.Tiling.ClosedArrays.PrimeExpansion

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} {Zi Wo Zi' Wo' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Zi v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (Zi' v)] [∀ v, Fintype (Wo' v)]

theorem HasSequentialSubprobabilityBound.orientedProduct {S : (∀ v, Zi v × Wo v) → ℚ} {T : (∀ v, Zi' v × Wo' v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : HasSequentialSubprobabilityBound S ord h) (hT : HasSequentialSubprobabilityBound T ord h') : HasSequentialSubprobabilityBound (orientedProduct₂ S T) ord (h + h') :=
  ClosedArrays.hasSequentialSubprobabilityBound_kronecker hS hT

theorem HasSequentialSubprobabilityBound.orientedPower {T : (∀ v, Zi v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : HasSequentialSubprobabilityBound T ord h) (n : ℕ) :
    HasSequentialSubprobabilityBound (orientedPower₂ n T) ord (n * h) :=
  ClosedArrays.hasSequentialSubprobabilityBound_power hT n

theorem causal_of_rows {T : (∀ v, Zi v × Wo v) → ℚ} {ord : V → ℕ} (hord : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (Zi t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : HasSequentialSubprobabilityBound T ord h :=
  ClosedArrays.causal_of_rows hord t ht hW hh

variable {T : (∀ v, Zi v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, Zi v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, Zi v) × Fin R) → ℚ}

theorem integral_closed (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((arrayObj T m R).pw ν).close u θ) := fun x => by
  rw [ClosedArrays.close_eq_mixed]
  simpa using ClosedArrays.mixed_dvd (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.pw ν w) x

theorem abs_closed_le {ord : V → ℕ} {h : ℝ} (hT : HasSequentialSubprobabilityBound T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((arrayObj T m R).pw ν).close u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [ClosedArrays.close_power_eq_mixed_orientedPower]
  refine (ClosedArrays.abs_mixed_le_of_hasSequentialSubprobabilityBound (hT.orientedPower ν) (by positivity) _ hθ (fun _ => ClosedArrays.sum_lanes) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem closed_split (F : Flat) (y : V → E2) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, Zi v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (at' Y y) ≤ F.val (at' T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : Free V m, Fin ν → Zi s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((arrayObj T m R).pw ν).close u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (at' a fun s => slotPlace y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (at' T y) + Flat.V1 y * Real.log 4 - κ * η) +
            (Flat.V1 fun s : Free V m => slotPlace y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have hTE : T = Y + E := (add_sub_cancel Y T).symm
  have hEint : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, Zi v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨ClosedArrays.manyLetterWords Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), ClosedArrays.integral_rich_of_integral _ hθ hY hEint _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (ClosedArrays.abs_rich_le_card_pow_mul _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [ClosedArrays.close_eq_mixed, show pw ν T = pw ν (Y + E) from congrArg _ hTE]
    refine ClosedArrays.mixed_sub_rich_dvd _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg y) (Real.log_nonneg one_le_two)
    refine (ClosedArrays.val_rich_le_tiles _ F y (β := F.val (at' T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (ClosedArrays.val_sub_le F.toPFun y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [ClosedArrays.g_eq_V1', ClosedArrays.g_eq_V1', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end AbcFoundations.Tiling
