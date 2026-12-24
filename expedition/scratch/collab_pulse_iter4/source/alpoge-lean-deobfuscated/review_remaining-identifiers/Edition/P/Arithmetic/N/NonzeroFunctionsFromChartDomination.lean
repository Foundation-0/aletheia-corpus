/- Reading edition
Uses squared norm estimates and multiplicativity of chart evaluations to obtain a nonzero
function in the target space under domination and invertibility hypotheses.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds

noncomputable section

open Set

namespace ArithmeticCore.HeightTransfer2

open MilnorWood2 MilnorWood2.Cone MilnorWood2.ArithmeticModel
open Hyperbolic2 (normSq2 Dominates2)

theorem sum_norm_sq_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v := Finset.sum_nonneg fun _ _ => by positivity

theorem coord_norm_sq_le_sq_norm {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ normSq2 v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem sum_norm_sq_le_card_mul {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (h : ∀ i, ‖v i‖ ^ 2 ≤ b) : normSq2 v ≤ Fintype.card ι * b :=
  (Finset.sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)

theorem exists_sum_norm_sq_le_card_mul_norm_sq {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, normSq2 v ≤ Fintype.card ι * ‖v i‖ ^ 2 :=
  (Finite.exists_max fun i => ‖v i‖ ^ 2).imp fun _ h => sum_norm_sq_le_card_mul v h

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K} {n : ℕ}

theorem mem_and_val_mul (φ : ComplexPoint R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [ComplexPoint.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

theorem val_pow2 (φ : ComplexPoint R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [ComplexPoint.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

theorem val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  simp only [ComplexPoint.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

theorem val_ne_zero_of_mem_of_inv_mem3 (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h₀ : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul (by rw [← mem_and_val_mul φ hs hs', mul_inv_cancel₀ h₀, val_one2]; exact one_ne_zero)

theorem sum_norm_sq_pos_of_unit_coord {ι : Type} [Fintype ι] (φ : ComplexPoint R) {w : ι → K} (i : ι) (hs : w i ∈ R) (hs' : (w i)⁻¹ ∈ R)
    (h₀ : w i ≠ 0) : 0 < normSq2 (φ.evalFamily w) :=
  (pow_pos (norm_pos_iff.2 (val_ne_zero_of_mem_of_inv_mem3 φ hs hs' h₀)) 2).trans_le (coord_norm_sq_le_sq_norm (φ.evalFamily w) i)

theorem exists_nonzero_target_of_dominates (A : BasicAtlas k K n) (P : RepresentsUpperLevels K) (a : Fin A.N → Fin n → ℕ) {U : BranchedDomain (ComplexPoint R) n}
    (c M s r : ℕ) (real : IsGoodAnalyticModel U A.affineCoordinates3 A.D) (hA : ∀ i, A.w i ∈ R) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hω : ∀ b, A.σ b ^ c * monomialVolumeRatio A a b ∈ R) (b₀ : Fin A.N) (inv : (A.σ b₀ ^ c * monomialVolumeRatio A a b₀)⁻¹ ∈ R)
    (sample : A.σ b₀ ^ c * monomialVolumeRatio A a b₀ ≠ 0) {l₀ : Fin P.len} (w₀ : P.w 0 l₀ ≠ 0) (one : P.w 1 l₀ = 1) {q : K}
    (hq : q ∈ R) (hq' : q⁻¹ ∈ R) (q₀ : q ≠ 0)
    (dom : ∀ z : Fin P.len × Fin (n + 1), Dominates2 k (fun y : Fin A.N × Fin P.len =>
      (A.σ y.1 ^ c * monomialVolumeRatio A a y.1) ^ M * P.w 4 y.2 ^ r) (P.w 0 z.1 ^ s * q * A.w (A.o z.2) ^ (c * M))) :
    ∃ h ∈ U.boundedStepPoints (target A P a U c M s 0 r), h ≠ 0 := by
  classical
  choose B hB using fun z : Fin P.len × Fin (n + 1) => real.bounds2 _ _ _
    (fun y => by exact R.mul_mem (R.pow_mem (hω y.1) M) (R.pow_mem (hw 4 y.2).1 r))
    (by exact R.mul_mem (R.mul_mem (R.pow_mem (hw 0 z.1).1 s) hq) (R.pow_mem (hA _) _)) (dom z)
  refine ⟨U.Ω.indicator (ComplexPoint.val q), ⟨fun O σ hσ => ((real.hData27 q hq).1 O σ hσ).congr fun ζ hζ => by
    simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1], fun x hx => indicator_of_notMem hx _,
    (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((∑ z, |B z|) * (A.N * P.len)), fun φ hφ => ?_⟩, fun h => ?_⟩
  swap
  · obtain ⟨x, hx⟩ := real.regular8.2.nonempty
    exact val_ne_zero_of_mem_of_inv_mem3 x hq hq' q₀ ((indicator_of_mem hx _).symm.trans (congrFun h x))
  have : Nonempty (Fin P.len) := ⟨l₀⟩
  have N₀ := sum_norm_sq_pos_of_unit_coord φ l₀ (hw 0 l₀).1 (hw 0 l₀).2 w₀
  have N₁ : 1 ≤ normSq2 (φ.evalFamily (P.w 1)) := by simpa [ComplexPoint.evalFamily, one, val_one2] using coord_norm_sq_le_sq_norm (φ.evalFamily (P.w 1)) l₀
  have hWeightedSum7 := sum_norm_sq_pos_of_unit_coord φ (w := fun b => A.σ b ^ c * monomialVolumeRatio A a b) b₀ (hω b₀) inv sample
  have N₄ := sum_norm_sq_nonneg (φ.evalFamily (P.w 4))
  have normTerm := sum_norm_sq_nonneg (φ.evalFamily A.affineCoordinates3)
  have sum : normSq2 (φ.evalFamily (A.w ∘ A.o)) = 1 + normSq2 (φ.evalFamily A.affineCoordinates3) := by
    simp only [normSq2, ComplexPoint.evalFamily, Fin.sum_univ_succ, Function.comp, A.one, val_one2, norm_one, one_pow]
    rfl
  obtain ⟨l, hl⟩ := exists_sum_norm_sq_le_card_mul_norm_sq (φ.evalFamily (P.w 0))
  obtain ⟨i, hi⟩ := exists_sum_norm_sq_le_card_mul_norm_sq (φ.evalFamily (A.w ∘ A.o))
  rw [sum] at hi
  have hApply := sum_norm_sq_le_card_mul (φ.evalFamily fun y : Fin A.N × Fin P.len => (A.σ y.1 ^ c * monomialVolumeRatio A a y.1) ^ M * P.w 4 y.2 ^ r)
    (b := normSq2 (φ.evalFamily fun b => A.σ b ^ c * monomialVolumeRatio A a b) ^ M * (1 + normSq2 (φ.evalFamily (P.w 4))) ^ r) fun y => by
      rw [ComplexPoint.evalFamily, mem_and_val_mul φ (R.pow_mem (hω _) _) (R.pow_mem (hw 4 _).1 _), val_pow2 φ (hω _), val_pow2 φ (hw 4 _).1,
        norm_mul, norm_pow, norm_pow, mul_pow, pow_right_comm _ M, pow_right_comm _ r]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (coord_norm_sq_le_sq_norm (φ.evalFamily fun b => A.σ b ^ c * monomialVolumeRatio A a b) y.1) M)
        (pow_le_pow_left₀ (by positivity) ((coord_norm_sq_le_sq_norm (φ.evalFamily (P.w 4)) y.2).trans (by linarith)) r) (by positivity)
        (by positivity)
  have key := (hB (l, i) φ).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |B z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) hApply (sum_norm_sq_nonneg _) (by positivity))
  rw [mem_and_val_mul φ (R.mul_mem (R.pow_mem (hw 0 _).1 _) hq) (R.pow_mem (hA _) _), mem_and_val_mul φ (R.pow_mem (hw 0 _).1 _) hq,
    val_pow2 φ (hw 0 _).1, val_pow2 φ (hA _), norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    pow_right_comm _ s, pow_right_comm _ (c * M)] at key
  have value : Real.exp (target A P a U c M s 0 r φ) = normSq2 (φ.evalFamily fun b => A.σ b ^ c * monomialVolumeRatio A a b) ^ M *
      (1 + normSq2 (φ.evalFamily (P.w 4))) ^ r * normSq2 (φ.evalFamily (P.w 1)) ^ s /
        (normSq2 (φ.evalFamily (P.w 0)) ^ s * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) ^ (c * M)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, target, weightedLogNorm, RepresentsUpperLevels.logNormSq, RepresentsUpperLevels.logOneAddNormSq, BranchedDomain.α, real.proj, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [indicator_of_mem hφ, value, mul_div_assoc', le_div_iff₀ (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key hl hi
  calc _ ≤ ‖φ.val q‖ ^ 2 * ((P.len * ‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ((n + 1) * ‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ N₀.le hl s) (pow_le_pow_left₀ (by positivity) hi _)
          (by positivity) (by positivity)) (by positivity)
    _ = (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ‖φ.val q‖ ^ 2 *
          (‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left key (by positivity)) (one_le_pow₀ (n := s) N₁) zero_le_one
          (by positivity)).trans_eq (by ring)

end ArithmeticCore.HeightTransfer2
