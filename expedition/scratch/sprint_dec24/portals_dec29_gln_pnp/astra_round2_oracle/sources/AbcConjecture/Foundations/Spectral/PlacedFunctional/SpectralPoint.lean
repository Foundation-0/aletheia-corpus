module

public import AbcConjecture.Foundations.Spectral.PlacedFunctional.TensorRelations
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Metric

@[expose] public section

open Finset

namespace AbcFoundations.Point

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : SpectralPoints.BundledTensor ℚ P → ℝ}

def pushVal (φ : SpectralPoints.BundledTensor ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ := φ (SpectralPoints.tn (push y T))

variable (h : SpectralPoints.Sp φ) (y : V → P)
include h

theorem pushVal_nonneg (T : (∀ v, X v) → ℚ) : 0 ≤ pushVal φ y T := h.nonneg _

theorem pushVal_zero : pushVal φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem one_le_pushVal {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ pushVal φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.one_le _ (fun _ => t) ht

theorem pushVal_res {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : Res S T) : pushVal φ y S ≤ pushVal φ y T :=
  h.res (H.push y)

theorem pushVal_kronecker (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    pushVal φ y (kr S T) = pushVal φ y S * pushVal φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.sub (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.sub (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem pushVal_tensorPow (T : (∀ v, X v) → ℚ) (n : ℕ) : pushVal φ y (pw n T) = pushVal φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.sub (fun _ x i v => x v i) fun _ => rfl
  · exact h.sub (fun _ x v i => x i v) fun _ => rfl

theorem pushVal_sum {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    pushVal φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, pushVal φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [pushVal, this]
  exact h.sum s _

omit y in
theorem pushVal_push {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    pushVal φ y (push f T) = pushVal φ (y ∘ f) T :=
  le_antisymm (h.sub (fun _ x v => x (f v) v) fun _ => rfl) (h.sub (fun _ x _ => x) fun _ => rfl)

theorem pushVal_onePlace (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : pushVal φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [pushVal, this]
  exact h.loc_le p T

theorem pushVal_add [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    pushVal φ y (S + T) ≤
      max (pushVal φ y S) (pushVal φ y T) * pushVal φ y (unitOn (A := Bool) (univ : Finset V)) := by
  set u := pushVal φ y (unitOn (A := Bool) (univ : Finset V)) with hu
  set m := max (pushVal φ y S) (pushVal φ y T) with hm
  have hu1 : 1 ≤ u := one_le_pushVal h y (unitOn_ne_zero _)
  have hm1 : 1 ≤ m := (one_le_pushVal h y hS).trans (le_max_left ..)
  refine SpectralPoints.le_of_pow (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := exists_types S T n
  rw [← pushVal_tensorPow h, hW]
  refine (pushVal_sum h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : pushVal φ y (unitOn (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← pushVal_tensorPow h]
    refine pushVal_res h y ((unitOn_mono (B := Fin n → Bool) _ ?_).trans (tensorPow_unitOn_intEquiv _ n).2).res
    simpa using Nat.choose_le_two_pow n k
  refine (pushVal_res h y (hres k)).trans ?_
  rw [pushVal_kronecker h, pushVal_kronecker h, pushVal_tensorPow h, pushVal_tensorPow h, mul_pow, mul_comm (m ^ n)]
  have hS0 := pushVal_nonneg h y S
  have hT0 := pushVal_nonneg h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem log_pushVal_onePlace (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (pushVal φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, pushVal_zero h, Real.log_zero]
  · rw [le_antisymm (pushVal_onePlace h y T hy) (one_le_pushVal h y hT), Real.log_one]

omit y in
noncomputable def ofSpectralPoint : PFun P where
  val x := Real.log (pushVal φ x.y x.T)
  zero y := by rw [pushVal_zero h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (one_le_pushVal h y hS)) (pushVal_res h y H)
  mul S T y hS hT := by
    rw [pushVal_kronecker h, Real.log_mul (one_pos.trans_le (one_le_pushVal h y hS)).ne'
      (one_pos.trans_le (one_le_pushVal h y hT)).ne']
  push f T y _ := by rw [pushVal_push h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_pushVal_onePlace h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (one_le_pushVal h y hS)
    have h2 := one_pos.trans_le (one_le_pushVal h y hT)
    have h3 := one_pos.trans_le (one_le_pushVal h y (unitOn_ne_zero (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (one_le_pushVal h y hST)) (pushVal_add h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (pushVal φ y S) (pushVal φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  onePlace T y hy := log_pushVal_onePlace h y T hy

end AbcFoundations.Point
