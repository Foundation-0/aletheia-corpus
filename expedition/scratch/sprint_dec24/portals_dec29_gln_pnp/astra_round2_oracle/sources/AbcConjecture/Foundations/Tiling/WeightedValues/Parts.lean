module

public import AbcConjecture.Foundations.Tiling.WeightedValues.Defs

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def cnt (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem cnt_lt (c : A → L) (a : Fin n → A) (l : L) : cnt c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem sum_eq_sum_cnt [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * cnt c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, cnt]

theorem cnt_eq_of_cnt_id (c : A → L) {a b : Fin n → A} (h : cnt (fun x => x) a = cnt (fun x => x) b) :
    cnt c a = cnt c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (cnt c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * cnt (fun x => x) a x :=
    fun a l => by rw [← sum_eq_sum_cnt (fun x => x) a fun x => if c x = l then 1 else 0]; simp [cnt]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem zres_of_projection_substitution {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (hR0 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    IsIntegerRestriction R T := by
  classical
  refine IsIntegerRestriction.sub (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, hv⟩ := not_forall.1 hp
    rw [hR0 x hp, prod_eq_zero (mem_univ v) (by simp [hv]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem part_of_type {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, cnt (c v) (z v) = τ v) :
    part c T n τ z = pw n T z := ite_eq_left fun v l => congrFun (h v) l

theorem part_of_not_type {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, cnt (c v) (z v) = τ v) :
    part c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem type_of_part_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : part c T n τ z ≠ 0) :
    ∀ v, cnt (c v) (z v) = τ v := by_contra fun h' => h (part_of_not_type c T h')

theorem power_ne_zero_of_part_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : part c T n τ z ≠ 0) : pw n T z ≠ 0 :=
  part_of_type c T (type_of_part_ne_zero h) ▸ h

theorem typeWt_eq [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, cnt (c v) (z v) = τ v) : typeWt β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_eq_sum_cnt, h]

theorem zres_part_power (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : IsIntegerRestriction (part c T n τ) (pw n T) :=
  zres_of_projection_substitution (fun _ a => a) (fun v a => cnt (c v) a = τ v) (fun _ => part_of_type c T)
    fun _ => part_of_not_type c T

def typeOf (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨cnt (c v) (z v) l, cnt_lt ..⟩

theorem typeOf_eq_iff {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    typeOf c z = τ ↔ ∀ v, cnt (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, typeOf]

theorem sum_types_apply [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, cnt (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (typeOf c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (typeOf_eq_iff.2 h).symm) (by simp)

theorem sum_part [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), part c T n (fun v l => τ v l) = pw n T := by
  funext z
  rw [sum_types_apply (c := c) _ fun _ _ => part_of_not_type c T]
  exact part_of_type c T fun _ => rfl

theorem log_card_types [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def flatten (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem prod_flatten {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => flatten (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [flatten, Function.uncurry]

theorem power_mul_flatten {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (pw (m * n) T fun v => flatten (X v) m n (z v)) = pw m (pw n T) z := prod_flatten T z

theorem sum_flatten {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (flatten A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [flatten, Function.uncurry]

end AbcFoundations.Tiling
