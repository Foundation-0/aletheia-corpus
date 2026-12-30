module

public import AbcConjecture.Foundations.Spectral.Preorder.WeightedApproximation

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {θ acc : ℝ} {J : ℕ}

theorem ApproxMod1.transfer [Fintype V'] [DecidableEq V'] {X' Y' : V' → Type} [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ApproxMod1 θ acc J S T) (φ : (∀ v, X' v) → ∀ v, X v)
    (m : (∀ v, X' v) → ℤ) {M : ℝ} (hm : ∀ x, |(m x : ℝ)| ≤ M) (hS : ∀ x, S' x = S (φ x) * m x)
    (hA : ∀ A : ∀ v, X v → Y v → SignType, ∃ A' : ∀ v, X' v → Y' v → SignType, ∀ x,
      signImage A' T' x = signImage A T (φ x) * m x) : ApproxMod1 θ (acc * M) J S' T' := by
  obtain ⟨A, e, W, h⟩ := h
  choose A' hA' using hA
  refine ⟨fun j => A' (A j), e, fun x => W (φ x) * m x, fun x => ?_⟩
  have : θ * S' x - ∑ j, (signImage (A' (A j)) T' x : ℝ) / 2 ^ e j - (W (φ x) * m x : ℤ) =
      (θ * S (φ x) - ∑ j, (signImage (A j) T (φ x) : ℝ) / 2 ^ e j - W (φ x)) * m x := by
    simp only [hS, hA', sub_mul, sum_mul, div_mul_eq_mul_div, mul_assoc]
    push_cast
    rfl
  rw [this, abs_mul]
  exact mul_le_mul (h _) (hm x) (abs_nonneg _) ((abs_nonneg _).trans (h (φ x)))

theorem ApproxMod1.rename {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : ApproxMod1 θ acc J S T) (g : ∀ v, X' v → X v) (e : ∀ v, Y' v ≃ Y v)
    (hS : ∀ x, S' x = S fun v => g v (x v)) (hT : ∀ y, T' y = T fun v => e v (y v)) :
    ApproxMod1 θ acc J S' T' := by
  have := h.transfer (S' := S') (T' := T') (fun x v => g v (x v)) 1 (M := 1) (by simp) (by simpa using hS)
    fun A => ⟨fun v x y => A v (g v x) (e v y), fun x => ?_⟩
  · rwa [mul_one] at this
  · simp only [signImage, tensorImage, hT, Pi.one_apply, Int.cast_one, mul_one]
    exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun _ => rfl

protected theorem ApproxMod1.kr (h : ApproxMod1 θ acc J S T) {U : (∀ v, Z v) → ℚ} (hU : Integral U) {M : ℝ}
    (hM : ∀ z, |(U z : ℝ)| ≤ M) : ApproxMod1 θ (acc * M) J (kr S U) (kr T U) := by
  classical
  choose u hu using hU
  refine h.transfer (fun x v => (x v).1) (fun x => u fun v => (x v).2) (fun x => by simpa [hu] using hM _)
    (fun x => by rw [kr, hu]) fun A => ⟨fun v x y => A v x.1 y.1 * if y.2 = x.2 then 1 else 0, fun x => ?_⟩
  have h1 := congrFun (tableImage_kronecker (fun v a b => (A v a b : ℚ)) (fun v x y => if y = id x then 1 else 0) T U) x
  rw [kr, tableImage_subst (fun _ _ => 1) (fun _ => id)] at h1
  simp only [signImage, SignType.coe_mul, apply_ite (SignType.cast : SignType → ℚ)]
  simpa [hu] using h1.symm

theorem signImage_push [Nonempty V] [Fintype V'] [DecidableEq V'] (f : V → V') (A : ∀ v, X v → Y v → SignType)
    (T : (∀ v, Y v) → ℚ) : ∃ A' : V' → (∀ v, X v) → (∀ v, Y v) → SignType, ∀ x,
      signImage (X := fun _ => ∀ v, X v) (Y := fun _ => ∀ v, Y v) A' (push f T) x =
        signImage A T fun v => x (f v) v := by
  classical
  rcases isEmpty_or_nonempty (∀ v, Y v) with hY | ⟨⟨y₀⟩⟩
  · have : Nonempty V' := ‹Nonempty V›.map f
    exact ⟨fun _ _ _ => 0, fun x => by simp [signImage, tensorImage]⟩
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0, fun x => ?_⟩
  have hc : ∀ s : V → SignType, ((∏ v, s v : SignType) : ℚ) = ∏ v, (s v : ℚ) := fun s =>
    map_prod (SignType.castHom (α := ℚ)) s univ
  simp only [signImage, tensorImage, hc]
  symm
  refine Fintype.sum_of_injective (fun (y : ∀ v, Y v) (v' : V') (v : V) => if f v = v' then y v else y₀ v)
    ?_ _ _ ?_ ?_
  · intro y y' h
    funext v
    simpa using congrFun (congrFun h (f v)) v
  · intro w hw
    have : ∃ v' v, f v ≠ v' ∧ w v' v ≠ y₀ v := by
      by_contra! hcon
      refine hw ⟨fun v => w (f v) v, funext fun v' => funext fun v => ?_⟩
      by_cases hv : f v = v'
      · simp [← hv]
      · simp [hv, hcon v' v hv]
    obtain ⟨v', v, hv, hw⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v') (prod_eq_zero (mem_univ v) (by simp [hv, hw]))) _
  · intro y
    rw [prod_comm (s := (univ : Finset V')) (t := (univ : Finset V))]
    simp only [push, ite_true]
    refine congrArg (· * _) (prod_congr rfl fun v _ => ?_)
    rw [prod_eq_single (f v)]
    · simp
    · intro v' _ hv
      simp [hv.symm]
    · simp

protected theorem ApproxMod1.push [Nonempty V] [Fintype V'] [DecidableEq V'] (h : ApproxMod1 θ acc J S T)
    (f : V → V') : ApproxMod1 θ acc J (push f S) (push f T) := by
  have := h.transfer (S' := push f S) (T' := push f T) (fun x v => x (f v) v) 1 (M := 1) (by simp)
    (by simp [push]) fun A => by simpa using signImage_push f A T
  rwa [mul_one] at this

theorem ApproxMod1.tApprox_unit [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {H : ℝ}
    (h : ApproxMod1 θ acc J S (kr (unitOn (A := A) univ) T)) (hH : 1 ≤ H) (hT : ∑ y, |(T y : ℝ)| ≤ H) :
    TApprox θ acc (J * Fintype.card A) H S T := by
  obtain ⟨B, e, W, h⟩ := h
  refine ⟨Fin J × A, inferInstance, fun p => signImage (fun v x y => B p.1 v x (p.2, y)) T,
    fun p => (2 ^ e p.1)⁻¹, W, by simp, fun p => ⟨(intRestriction_signImage _ _).denomRestriction_of_intRestriction hH, fun x => ?_⟩, fun x => ?_⟩
  · exact (abs_signImage_le _ T x).trans hT
  · have key : ∑ p : Fin J × A, (2 ^ e p.1 : ℝ)⁻¹ * signImage (fun v x y => B p.1 v x (p.2, y)) T x =
        ∑ j, (signImage (B j) (kr (unitOn (A := A) univ) T) x : ℝ) / 2 ^ e j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      have h1 : signImage (B j) (kr (unitOn (A := A) univ) T) x =
          ∑ a, signImage (fun v x y => B j v x (a, y)) T x := tableImage_kronecker_unitOn (fun v a b => (B j v a b : ℚ)) T x
      rw [h1, div_eq_inv_mul, Rat.cast_sum, mul_sum]
    rw [key]
    exact h x

end AbcFoundations
