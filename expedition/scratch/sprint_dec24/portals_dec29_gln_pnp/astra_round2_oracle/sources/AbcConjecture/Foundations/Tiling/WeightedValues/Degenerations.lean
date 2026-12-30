module

public import AbcConjecture.Foundations.Tiling.WeightedValues.Defs

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

set_option linter.unusedSectionVars false

def polyImage (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : Polynomial ℚ :=
  ∑ z : ∀ v, Y v, (∏ v, (A v (x v) (z v)).map (Int.castRingHom ℚ)) * Polynomial.C (T z)

theorem isLowest_iff {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} :
    IsLowest A e S T ↔ ∀ x, ∃ q : Polynomial ℚ, polyImage A T x = Polynomial.X ^ e * q ∧ q.coeff 0 = S x := by
  refine forall_congr' fun x => ⟨fun h => ?_, ?_⟩
  · obtain ⟨q, hq⟩ : Polynomial.X ^ e ∣ polyImage A T x :=
      Polynomial.X_pow_dvd_iff.2 fun d hd => (h d hd.le).trans (ite_eq_right hd.ne)
    refine ⟨q, hq, ?_⟩
    have he : (polyImage A T x).coeff e = S x := (h e le_rfl).trans (ite_eq_left rfl)
    rw [← he, hq, Polynomial.coeff_X_pow_mul']
    simp
  · rintro ⟨q, hq, h0⟩ i hi
    change (polyImage A T x).coeff i = _
    rw [hq, Polynomial.coeff_X_pow_mul']
    rcases hi.eq_or_lt with rfl | hi
    · simpa using h0
    · rw [ite_eq_right hi.not_ge, ite_eq_right hi.ne]

theorem IsLowest.of_polyImage {A : ∀ v, X v → Y v → Polynomial ℤ} {B : ∀ v, X v → Z v → Polynomial ℤ} {e : ℕ}
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : IsLowest A e S T)
    (hB : ∀ x, polyImage B U x = polyImage A T x) : IsLowest B e S U := by
  rw [isLowest_iff] at h ⊢
  simpa only [hB] using h

theorem IsLowest.ne_zero {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : IsLowest A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x => by simpa using (h x e le_rfl).symm)

theorem polyImage_power (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (n : ℕ) (x : ∀ v, Fin n → X v) :
    polyImage (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (pw n T) x =
      ∏ i, polyImage A T fun v => x v i := by
  simp only [polyImage, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun v (_ : Fin n) => Y v) _ _ fun z => ?_
  simp only [pw, Polynomial.map_prod, map_prod, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem IsLowest.pw {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : IsLowest A e S T) (n : ℕ) :
    IsLowest (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (e * n) (pw n S) (pw n T) := by
  rw [isLowest_iff] at h ⊢
  choose q hq h0 using h
  refine fun x => ⟨∏ i, q fun v => x v i, ?_, ?_⟩
  · simp only [polyImage_power, hq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_mul]
  · simp only [Polynomial.coeff_zero_prod, h0, AbcFoundations.pw]

def IsWeightMonotoneDegeneration (S : (∀ v, X v) → ℚ) (ws : (∀ v, X v) → ℝ) (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : Prop :=
  ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), IsLowest A e S T ∧
    ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z

namespace IsWeightMonotoneDegeneration
variable {S : (∀ v, X v) → ℚ} {ws : (∀ v, X v) → ℝ} {T : (∀ v, Y v) → ℚ} {wt : (∀ v, Y v) → ℝ}

theorem of_tables (A : ∀ v, X v → Y v → ℤ) (h : ∀ x, S x = tensorImage (fun v a b => (A v a b : ℚ)) T x)
    (hw : ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z) : IsWeightMonotoneDegeneration S ws T wt := by
  refine ⟨fun v a b => Polynomial.C (A v a b), 0, isLowest_iff.2 fun x => ⟨Polynomial.C (S x), ?_, by simp⟩,
    fun x z hz hA => hw x z hz fun v => by simpa using hA v⟩
  simp [polyImage, h x, tensorImage, map_sum, map_prod]

theorem refl (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : IsWeightMonotoneDegeneration T wt T wt := by
  classical
  refine of_tables (fun _ a b => if a = b then 1 else 0) (fun x => ?_) fun x z _ hA => ?_
  · rw [tensorImage, sum_eq_single x (fun y _ hy => ?_) (by simp)]
    · simp
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ v) (by simp [hv.symm]), zero_mul]
  · rw [show x = z from funext fun v => by simpa using hA v]

theorem pw (h : IsWeightMonotoneDegeneration S ws T wt) (n : ℕ) :
    IsWeightMonotoneDegeneration (pw n S) (fun x => ∑ i, ws fun v => x v i) (pw n T) fun z => ∑ i, wt fun v => z v i := by
  obtain ⟨A, e, hA, hw⟩ := h
  exact ⟨_, _, hA.pw n, fun x z hz hx => sum_le_sum fun i _ =>
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ i)) fun v => prod_ne_zero_iff.1 (hx v) i (mem_univ i)⟩

theorem comap (h : IsWeightMonotoneDegeneration S ws T wt) (f : ∀ v, Z v → X v) (p : ∀ v, Z v → Prop) {R : (∀ v, Z v) → ℚ} {wr : (∀ v, Z v) → ℝ}
    (hR : ∀ x, (∀ v, p v (x v)) → R x = S fun v => f v (x v)) (hR0 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hr : ∀ x, (∀ v, p v (x v)) → wr x ≤ ws fun v => f v (x v)) : IsWeightMonotoneDegeneration R wr T wt := by
  classical
  obtain ⟨A, e, hA, hw⟩ := h
  refine ⟨fun v a b => if p v a then A v (f v a) b else 0, e, ?_, fun x z hz hx => ?_⟩
  · rw [isLowest_iff] at hA ⊢
    intro x
    by_cases hp : ∀ v, p v (x v)
    · simpa only [polyImage, hp, ite_true, hR x hp] using hA fun v => f v (x v)
    · refine ⟨0, ?_, by simp [hR0 x hp]⟩
      obtain ⟨v, hv⟩ := not_forall.1 hp
      rw [mul_zero]
      exact sum_eq_zero fun z _ => by rw [prod_eq_zero (mem_univ v) (by simp [hv]), zero_mul]
  · have hp : ∀ v, p v (x v) := fun v => by_contra fun hv => hx v (ite_eq_right hv)
    exact (hr x hp).trans (hw _ z hz fun v => by simpa only [hp, ite_true] using hx v)

theorem rename (h : IsWeightMonotoneDegeneration S ws T wt) (e : ∀ v, Z v ≃ Y v) {U : (∀ v, Z v) → ℚ} {wu : (∀ v, Z v) → ℝ}
    (hU : ∀ z, U z = T fun v => e v (z v)) (hu : ∀ z, (wt fun v => e v (z v)) ≤ wu z) : IsWeightMonotoneDegeneration S ws U wu := by
  obtain ⟨A, d, hA, hw⟩ := h
  refine ⟨fun v a b => A v a (e v b), d, hA.of_polyImage fun x => ?_, fun x z hz hx =>
    (hw x _ (hU z ▸ hz) hx).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z => by rw [hU]; rfl

theorem cut {w : ℝ} (h : IsWeightMonotoneDegeneration S (fun _ => w) T wt) {U : (∀ v, Y v) → ℚ} (hU : ∀ z, w ≤ wt z → U z = T z)
    (hU0 : ∀ z, wt z < w → U z = 0) : ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), IsLowest A e S U := by
  obtain ⟨A, e, hA, hw⟩ := h
  refine ⟨A, e, hA.of_polyImage fun x => sum_congr rfl fun z _ => ?_⟩
  rcases le_or_gt w (wt z) with hz | hz
  · rw [hU z hz]
  · by_cases hT : T z = 0
    · rw [hU0 z hz, hT]
    · obtain ⟨v, hv⟩ := not_forall.1 fun hx => (hw x z hT hx).not_gt hz
      rw [prod_eq_zero (mem_univ v) (by simp [not_not.1 hv]), zero_mul, zero_mul]

end IsWeightMonotoneDegeneration
end AbcFoundations.Tiling
