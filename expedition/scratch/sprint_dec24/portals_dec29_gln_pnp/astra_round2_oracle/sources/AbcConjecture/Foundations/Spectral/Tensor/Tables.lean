module

public import AbcConjecture.Foundations.Models.Tensor

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem tensorImage_smul (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) : tensorImage A (c • T) = c • tensorImage A T := by
  funext x
  simp only [tensorImage, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem tableImage_zero (A : ∀ v, X v → Y v → ℚ) : tensorImage A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp only [tensorImage, Pi.zero_apply, mul_zero, sum_const_zero]

theorem tableImage_sum {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    tensorImage A (∑ i ∈ s, T i) = ∑ i ∈ s, tensorImage A (T i) := by
  funext x
  simp only [tensorImage, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem tensorImage_tensorImage (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    tensorImage A (tensorImage B T) = tensorImage (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [tensorImage, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem tableImage_sum_tables {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensorImage (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, tensorImage (fun v => A v (i v)) T := by
  funext x
  simp only [tensorImage, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem tableImage_kronecker {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, X' v → Y' v → ℚ)
    (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    kr (tensorImage A S) (tensorImage B T) = tensorImage (fun v x y => A v x.1 y.1 * B v x.2 y.2) (kr S T) := by
  funext x
  rw [tensorImage, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp, Fintype.sum_prod_type]
  simp only [kr, tensorImage, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

theorem tableImage_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    tensorProdFamily (fun i => tensorImage (A i) (T i)) = tensorImage (fun v x y => ∏ i, A i v (x i) (y i)) (tensorProdFamily T) := by
  funext x
  simp only [tensorProdFamily, tensorImage, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [Finset.prod_comm]
  rfl

theorem tableImage_eq_sum_of_injective {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    tensorImage A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun _ => rfl).symm
  by_contra hne
  exact hy (h y (fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) v (mem_univ v)) (right_ne_zero_of_mul hne))

theorem tableImage_eq_single {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    tensorImage A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  rw [tableImage_eq_sum_of_injective A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl) fun y hA hT => ⟨(), (h y hA hT).symm⟩,
    Fintype.sum_unique]

theorem tableImage_of_extend {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ} (e : ∀ v, Y v → Z v)
    (he : ∀ v, Function.Injective (e v)) (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    tensorImage A U = tensorImage (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine tableImage_eq_sum_of_injective A U x (fun y v => e v (y v)) (fun y y' h => funext fun v => he v (congrFun h v)) ?_
  intro z _ hz
  choose y hy using h0 z hz
  exact ⟨y, funext hy⟩

theorem tableImage_subst [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v) (T : (∀ v, Y v) → ℚ) (x) :
    tensorImage (fun v x y => if y = g v x then a v x else 0) T x = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [tableImage_eq_single _ T x (fun v => g v (x v))]
  · simp only [ite_true]
  · intro y hy _
    funext v
    by_contra hne
    exact hy v (ite_eq_right hne)

theorem abs_tableImage_le {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(tensorImage A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have hterm : ∀ y : ∀ v, Y v, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := fun y => by
    have hprod : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul hprod (hT y) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans hprod)
  calc |(tensorImage A T x : ℝ)| = |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [tensorImage, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => hterm y)
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, prod_mul_distrib]
        ring

theorem tensorPow_eq_kroneckerPi (n : ℕ) (T : (∀ v, X v) → ℚ) : pw n T = tensorProdFamily (X := fun _ : Fin n => X) fun _ => T := rfl

end AbcFoundations
