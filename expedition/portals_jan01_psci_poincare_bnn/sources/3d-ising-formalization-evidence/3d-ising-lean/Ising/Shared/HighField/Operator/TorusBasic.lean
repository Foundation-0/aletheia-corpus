import Ising.Shared.HighField.Operator.Definitions

/-!
# AOO construction, stage S6 (finite torus): Möbius inversion, translations, the norm

Elementary facts about the finite-torus definitions of `AooDefs.lean`:

* the potential `aooPotOf L Uh` is the evaluation transform `aooEv` of its Möbius coefficients,
  it is injective, and the alternating sum over subsets inverts it (`aooPotOf_mobius`,
  `aooTorus_mobius_aooPotOf`); hence `aooPotOf L (aooRL L w z Uh)` is the potential
  `n ↦ log Z_L(n) - log Z_L(∅)` (`aooPotOf_aooRL`) and the coefficients of `aooRL` at nonempty
  sets are those of any coefficient family whose potential is `n ↦ log Z_L(n)`
  (`aooRL_eq_of_aooPotOf`);
* translation covariance: `aooAlphaL_shift`, `aooZL_shift`, `aooLogZL_shift`, `aooRL_shift`,
  so that `aooRL` preserves the admissible families `AooTorusInv` (translation invariant,
  vanishing at `∅`);
* the norm `aooNormL`: for a translation-invariant family, `Σ_{A ∋ i} |Uh A| = ‖Uh‖_L` for
  every site `i` (`aooTorus_sum_mem_eq_aooNormL`), the seminorm properties, and the bound of the
  coefficients by the norm.
-/

open Finset

namespace Ising3D

variable (L : ℕ) [NeZero L]

/-- Admissible coefficient families on the layer torus: normalised (`Uh ∅ = 0`) and translation
invariant (`Uh (A + x) = Uh A`). -/
def AooTorusInv (Uh : Finset (AooTL L) → ℂ) : Prop :=
  Uh ∅ = 0 ∧ ∀ (x : AooTL L) (A : Finset (AooTL L)), Uh (A.image (· + x)) = Uh A

omit [NeZero L] in
/-- The zero family is admissible. -/
theorem aooTorusInv_zero : AooTorusInv L (0 : Finset (AooTL L) → ℂ) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

omit [NeZero L] in
/-- Differences of admissible families are admissible. -/
theorem aooTorusInv_sub {Uh Vh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh)
    (hV : AooTorusInv L Vh) : AooTorusInv L (Uh - Vh) := by
  refine ⟨?_, fun x A ↦ ?_⟩
  · rw [Pi.sub_apply, hU.1, hV.1, sub_zero]
  · rw [Pi.sub_apply, Pi.sub_apply, hU.2, hV.2]

omit [NeZero L] in
/-- Scalar multiples of admissible families are admissible. -/
theorem aooTorusInv_smul (c : ℂ) {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) :
    AooTorusInv L (c • Uh) := by
  refine ⟨?_, fun x A ↦ ?_⟩
  · rw [Pi.smul_apply, hU.1, smul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, hU.2]

/-! ### Möbius inversion -/

/-- The potential `U(ξ) = Σ_{A ⊆ ξ} Uh A` is the evaluation transform of `Uh`. -/
theorem aooPotOf_eq_aooEv (Uh : Finset (AooTL L) → ℂ) (ξ : Finset (AooTL L)) :
    aooPotOf L Uh ξ = aooEv (ι := Finset (AooTL L)) Uh ξ := rfl

/-- A potential determines its Möbius coefficients. -/
theorem aooPotOf_injective : Function.Injective (aooPotOf L) := by
  intro Uh Vh h
  exact aooEv_injective (ι := Finset (AooTL L)) (funext fun ξ ↦ congrFun h ξ)

/-- The potential at the empty configuration is the coefficient of `∅`. -/
theorem aooPotOf_empty (Uh : Finset (AooTL L) → ℂ) : aooPotOf L Uh ∅ = Uh ∅ := by
  rw [aooPotOf, Finset.powerset_empty, Finset.sum_singleton]

/-- The potential of the zero family vanishes. -/
theorem aooPotOf_zero (ξ : Finset (AooTL L)) :
    aooPotOf L (0 : Finset (AooTL L) → ℂ) ξ = 0 := by
  simp only [aooPotOf, Pi.zero_apply, Finset.sum_const_zero]

/-- The potential is homogeneous in the coefficients. -/
theorem aooPotOf_smul (c : ℂ) (Uh : Finset (AooTL L) → ℂ) (ξ : Finset (AooTL L)) :
    aooPotOf L (c • Uh) ξ = c * aooPotOf L Uh ξ := by
  simp only [aooPotOf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The potential is additive in the coefficients. -/
theorem aooPotOf_sub (Uh Vh : Finset (AooTL L) → ℂ) (ξ : Finset (AooTL L)) :
    aooPotOf L (Uh - Vh) ξ = aooPotOf L Uh ξ - aooPotOf L Vh ξ := by
  simp only [aooPotOf, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Möbius inversion over the subsets of a finite set of an arbitrary type:
`Σ_{A ⊆ ξ} Σ_{B ⊆ A} (-1)^{|A| - |B|} g(B) = g(ξ)`. -/
theorem aooTorus_sum_powerset_mobius {α : Type*} [DecidableEq α] (g : Finset α → ℂ)
    (ξ : Finset α) :
    ∑ A ∈ ξ.powerset, ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card - B.card) * g B = g ξ := by
  induction ξ using Finset.induction_on generalizing g with
  | empty => simp
  | insert a s ha ih =>
    have h2 : ∀ A ∈ s.powerset, ∑ B ∈ (insert a A).powerset,
        (-1 : ℂ) ^ ((insert a A).card - B.card) * g B =
        -(∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card - B.card) * g B) +
          ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card - B.card) * g (insert a B) := by
      intro A hA
      have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.1 hA h)
      rw [Finset.sum_powerset_insert haA, Finset.card_insert_of_notMem haA,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hBA : B.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.1 hB)
        rw [show A.card + 1 - B.card = (A.card - B.card) + 1 by omega, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun B hB ↦ ?_
        have haB : a ∉ B := fun h ↦ haA (Finset.mem_powerset.1 hB h)
        rw [Finset.card_insert_of_notMem haB, Nat.add_sub_add_right]
    rw [Finset.sum_powerset_insert ha, ih g, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ih g, ih (fun B ↦ g (insert a B))]
    ring

/-- **Möbius inversion**: the potential of the alternating subset sums of `g` is `g`,
`Σ_{A ⊆ ξ} Σ_{B ⊆ A} (-1)^{|A| - |B|} g(B) = g(ξ)`. -/
theorem aooPotOf_mobius (g : Finset (AooTL L) → ℂ) (ξ : Finset (AooTL L)) :
    aooPotOf L (fun A ↦ ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card - B.card) * g B) ξ = g ξ :=
  aooTorus_sum_powerset_mobius g ξ

/-- **Möbius inversion, converse direction**: the alternating subset sums of the potential of
`Uh` are the coefficients `Uh`. -/
theorem aooTorus_mobius_aooPotOf (Uh : Finset (AooTL L) → ℂ) (A : Finset (AooTL L)) :
    ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card - B.card) * aooPotOf L Uh B = Uh A := by
  have h : (fun A : Finset (AooTL L) ↦ ∑ B ∈ A.powerset,
      (-1 : ℂ) ^ (A.card - B.card) * aooPotOf L Uh B) = Uh :=
    aooPotOf_injective L (funext fun ξ ↦ aooPotOf_mobius L (aooPotOf L Uh) ξ)
  exact congrFun h A

/-- The potential of `R_L(Uh)` is `n ↦ log Z_L(U; n) - log Z_L(U; ∅)`, `U = aooPotOf L Uh`. -/
theorem aooPotOf_aooRL (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ) (ξ : Finset (AooTL L)) :
    aooPotOf L (aooRL L w z Uh) ξ =
      aooLogZL L w z (aooPotOf L Uh) ξ - aooLogZL L w z (aooPotOf L Uh) ∅ :=
  aooPotOf_mobius L
    (fun B ↦ aooLogZL L w z (aooPotOf L Uh) B - aooLogZL L w z (aooPotOf L Uh) ∅) ξ

/-- `R_L(Uh)` is normalised: its coefficient at `∅` vanishes. -/
theorem aooRL_empty (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ) : aooRL L w z Uh ∅ = 0 := by
  simp only [aooRL, Finset.powerset_empty, Finset.sum_singleton, sub_self, mul_zero]

/-- The potential of the indicator family of `∅` is the constant `1`. -/
theorem aooPotOf_indicator_empty (n : Finset (AooTL L)) :
    aooPotOf L (fun A ↦ if A = ∅ then (1 : ℂ) else 0) n = 1 := by
  simp only [aooPotOf, Finset.sum_ite_eq', Finset.empty_mem_powerset, ↓reduceIte]

/-- If `G` is a coefficient family whose potential is `n ↦ log Z_L(U; n)`, `U = aooPotOf L Uh`,
then the coefficients of `R_L(Uh)` at the nonempty sets are those of `G`. -/
theorem aooRL_eq_of_aooPotOf {w : ℝ} {z : ℂ} {Uh G : Finset (AooTL L) → ℂ}
    (hG : ∀ n, aooPotOf L G n = aooLogZL L w z (aooPotOf L Uh) n) {B : Finset (AooTL L)}
    (hB : B.Nonempty) : aooRL L w z Uh B = G B := by
  have h : aooRL L w z Uh = G - aooLogZL L w z (aooPotOf L Uh) ∅ •
      (fun A : Finset (AooTL L) ↦ if A = ∅ then (1 : ℂ) else 0) := by
    refine aooPotOf_injective L (funext fun n ↦ ?_)
    rw [aooPotOf_aooRL, aooPotOf_sub, aooPotOf_smul, aooPotOf_indicator_empty, hG, mul_one]
  rw [h, Pi.sub_apply, Pi.smul_apply]
  simp only [hB.ne_empty, ↓reduceIte, smul_zero, sub_zero]

/-! ### Translation covariance -/

omit [NeZero L] in
/-- Membership in a translate: `i + x ∈ n + x ↔ i ∈ n`. -/
theorem aooTorus_add_mem_image_add (x i : AooTL L) (n : Finset (AooTL L)) :
    i + x ∈ n.image (· + x) ↔ i ∈ n :=
  (add_left_injective x).mem_finset_image

omit [NeZero L] in
/-- Translating by `x` and then by `y`, where `x + y = 0`, gives back the set. -/
theorem aooTorus_image_add_image_add {x y : AooTL L} (h : x + y = 0)
    (A : Finset (AooTL L)) : (A.image (· + x)).image (· + y) = A := by
  have hid : ((· + y) ∘ (· + x) : AooTL L → AooTL L) = id :=
    funext fun i ↦ by simp only [Function.comp_apply, id_eq, add_assoc, h, add_zero]
  rw [Finset.image_image, hid, Finset.image_id]

/-- The translation `A ↦ A + x` is a bijection of the finite subsets of the torus. -/
theorem aooTorus_image_add_bijective (x : AooTL L) :
    Function.Bijective fun A : Finset (AooTL L) ↦ A.image (· + x) :=
  (Finset.image_injective (add_left_injective x)).bijective_of_finite

omit [NeZero L] in
/-- Translations preserve the cardinality, `|A + x| = |A|`. -/
theorem aooTorus_card_image_add (x : AooTL L) (A : Finset (AooTL L)) :
    (A.image (· + x)).card = A.card :=
  Finset.card_image_of_injective A (add_left_injective x)

omit [NeZero L] in
/-- Reindexing a sum over the subsets of a translate:
`Σ_{B ⊆ A + x} F(B) = Σ_{B ⊆ A} F(B + x)`. -/
theorem aooTorus_sum_powerset_image_add {M : Type*} [AddCommMonoid M] (x : AooTL L)
    (A : Finset (AooTL L)) (F : Finset (AooTL L) → M) :
    ∑ B ∈ (A.image (· + x)).powerset, F B = ∑ B ∈ A.powerset, F (B.image (· + x)) := by
  symm
  refine Finset.sum_nbij' (fun B ↦ B.image (· + x)) (fun B ↦ B.image (· + -x)) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hB))
  · intro B hB
    have h := Finset.image_subset_image (f := (· + -x)) (Finset.mem_powerset.1 hB)
    rw [aooTorus_image_add_image_add L (add_neg_cancel x)] at h
    exact Finset.mem_powerset.2 h
  · intro B _
    exact aooTorus_image_add_image_add L (add_neg_cancel x) B
  · intro B _
    exact aooTorus_image_add_image_add L (neg_add_cancel x) B
  · intro B _
    rfl

omit [NeZero L] in
/-- The activities are translation covariant: `α_{i+x}(n + x) = α_i(n)`. -/
theorem aooAlphaL_shift (w : ℝ) (z : ℂ) (x i : AooTL L) (n : Finset (AooTL L)) :
    aooAlphaL L w z (i + x) (n.image (· + x)) = aooAlphaL L w z i n := by
  unfold aooAlphaL
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h : i + x + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L)) ∈ n.image (· + x) ↔
      i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L)) ∈ n := by
    rw [add_right_comm]
    exact aooTorus_add_mem_image_add L x _ n
  simp only [h]

/-- The potential of a translation-invariant family is translation invariant. -/
theorem aooPotOf_shift {Uh : Finset (AooTL L) → ℂ}
    (hinv : ∀ (x : AooTL L) (A : Finset (AooTL L)), Uh (A.image (· + x)) = Uh A)
    (x : AooTL L) (ξ : Finset (AooTL L)) :
    aooPotOf L Uh (ξ.image (· + x)) = aooPotOf L Uh ξ := by
  unfold aooPotOf
  rw [aooTorus_sum_powerset_image_add]
  exact Finset.sum_congr rfl fun A _ ↦ hinv x A

/-- Translation invariance of the weighted sums `Σ_ξ F(ξ) ∏_{i ∈ ξ} α_i(n)` in the incoming
configuration `n`, for a translation-invariant weight `F`. -/
theorem aooTorus_sum_mul_prod_aooAlphaL_shift {F : Finset (AooTL L) → ℂ}
    (hF : ∀ (x : AooTL L) (ξ : Finset (AooTL L)), F (ξ.image (· + x)) = F ξ) (w : ℝ) (z : ℂ)
    (x : AooTL L) (n : Finset (AooTL L)) :
    ∑ ξ : Finset (AooTL L), F ξ * ∏ i ∈ ξ, aooAlphaL L w z i (n.image (· + x)) =
      ∑ ξ : Finset (AooTL L), F ξ * ∏ i ∈ ξ, aooAlphaL L w z i n := by
  symm
  refine Fintype.sum_bijective (fun ξ : Finset (AooTL L) ↦ ξ.image (· + x))
    (aooTorus_image_add_bijective L x) _ _ fun ξ ↦ ?_
  rw [hF x ξ, Finset.prod_image (add_left_injective x).injOn]
  simp only [aooAlphaL_shift]

/-- For a translation-invariant potential, `Z_L(U; n + x) = Z_L(U; n)`. -/
theorem aooZL_shift {U : Finset (AooTL L) → ℂ}
    (hU : ∀ (x : AooTL L) (ξ : Finset (AooTL L)), U (ξ.image (· + x)) = U ξ) (w : ℝ) (z : ℂ)
    (x : AooTL L) (n : Finset (AooTL L)) :
    aooZL L w z U (n.image (· + x)) = aooZL L w z U n :=
  aooTorus_sum_mul_prod_aooAlphaL_shift L (F := fun ξ ↦ Complex.exp (U ξ))
    (fun y ξ ↦ congrArg Complex.exp (hU y ξ)) w z x n

/-- For a translation-invariant potential, `log Z_L(U; n + x) = log Z_L(U; n)`. -/
theorem aooLogZL_shift {U : Finset (AooTL L) → ℂ}
    (hU : ∀ (x : AooTL L) (ξ : Finset (AooTL L)), U (ξ.image (· + x)) = U ξ) (w : ℝ) (z : ℂ)
    (x : AooTL L) (n : Finset (AooTL L)) :
    aooLogZL L w z U (n.image (· + x)) = aooLogZL L w z U n := by
  have h1 : ∑ i : AooTL L, Complex.log (1 + aooAlphaL L w z i (n.image (· + x))) =
      ∑ i : AooTL L, Complex.log (1 + aooAlphaL L w z i n) := by
    symm
    refine Fintype.sum_bijective (fun i : AooTL L ↦ i + x) (Equiv.addRight x).bijective _ _
      fun i ↦ ?_
    rw [aooAlphaL_shift]
  have h2 : ∀ t : ℝ, (∑ ξ : Finset (AooTL L), U ξ * (Complex.exp ((t : ℂ) * U ξ) *
        ∏ i ∈ ξ, aooAlphaL L w z i (n.image (· + x)))) /
        aooZL L w z (fun ξ ↦ (t : ℂ) * U ξ) (n.image (· + x)) =
      (∑ ξ : Finset (AooTL L), U ξ * (Complex.exp ((t : ℂ) * U ξ) *
        ∏ i ∈ ξ, aooAlphaL L w z i n)) / aooZL L w z (fun ξ ↦ (t : ℂ) * U ξ) n := by
    intro t
    have hnum : (∑ ξ : Finset (AooTL L), U ξ * (Complex.exp ((t : ℂ) * U ξ) *
          ∏ i ∈ ξ, aooAlphaL L w z i (n.image (· + x)))) =
        ∑ ξ : Finset (AooTL L), U ξ * (Complex.exp ((t : ℂ) * U ξ) *
          ∏ i ∈ ξ, aooAlphaL L w z i n) := by
      simp only [← mul_assoc]
      exact aooTorus_sum_mul_prod_aooAlphaL_shift L
        (F := fun ξ ↦ U ξ * Complex.exp ((t : ℂ) * U ξ))
        (fun y ξ ↦ congrArg (fun c ↦ c * Complex.exp ((t : ℂ) * c)) (hU y ξ)) w z x n
    rw [hnum, aooZL_shift L (U := fun ξ ↦ (t : ℂ) * U ξ)
      (fun y ξ ↦ congrArg (fun c ↦ (t : ℂ) * c) (hU y ξ)) w z x n]
  unfold aooLogZL
  rw [h1]
  simp only [h2]

/-- `R_L` maps translation-invariant families to translation-invariant families. -/
theorem aooRL_shift {Uh : Finset (AooTL L) → ℂ}
    (hinv : ∀ (x : AooTL L) (A : Finset (AooTL L)), Uh (A.image (· + x)) = Uh A) (w : ℝ) (z : ℂ)
    (x : AooTL L) (A : Finset (AooTL L)) :
    aooRL L w z Uh (A.image (· + x)) = aooRL L w z Uh A := by
  simp only [aooRL]
  rw [aooTorus_sum_powerset_image_add]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [aooTorus_card_image_add, aooTorus_card_image_add,
    aooLogZL_shift L (aooPotOf_shift L hinv) w z x B]

/-- `R_L` preserves the admissible families. -/
theorem aooTorusInv_aooRL (w : ℝ) (z : ℂ) {Uh : Finset (AooTL L) → ℂ}
    (hU : AooTorusInv L Uh) : AooTorusInv L (aooRL L w z Uh) :=
  ⟨aooRL_empty L w z Uh, fun x A ↦ aooRL_shift L hU.2 w z x A⟩

/-! ### The norm -/

/-- `N ‖Uh‖_L = Σ_A |A| |Uh A|`, `N = L²`. -/
theorem aooTorus_sq_mul_aooNormL (Uh : Finset (AooTL L) → ℂ) :
    (L : ℝ) ^ 2 * aooNormL L Uh = ∑ A : Finset (AooTL L), (A.card : ℝ) * ‖Uh A‖ := by
  have hL : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [aooNormL, ← mul_div_assoc, mul_div_cancel_left₀ _ hL]

/-- **Star sums**: for a translation-invariant family, `Σ_{A ∋ i} |Uh A| = ‖Uh‖_L` at every
site `i` (both sides are `N⁻¹ Σ_A |A| |Uh A|`). -/
theorem aooTorus_sum_mem_eq_aooNormL {Uh : Finset (AooTL L) → ℂ}
    (hinv : ∀ (x : AooTL L) (A : Finset (AooTL L)), Uh (A.image (· + x)) = Uh A)
    (i : AooTL L) :
    (∑ A : Finset (AooTL L), if i ∈ A then ‖Uh A‖ else 0) = aooNormL L Uh := by
  have hshift : ∀ j x : AooTL L, (∑ A : Finset (AooTL L), if j + x ∈ A then ‖Uh A‖ else 0) =
      ∑ A : Finset (AooTL L), if j ∈ A then ‖Uh A‖ else 0 := by
    intro j x
    symm
    refine Fintype.sum_bijective (fun A : Finset (AooTL L) ↦ A.image (· + x))
      (aooTorus_image_add_bijective L x) _ _ fun A ↦ ?_
    simp only [hinv x A, aooTorus_add_mem_image_add]
  have hconst : ∀ j : AooTL L, (∑ A : Finset (AooTL L), if j ∈ A then ‖Uh A‖ else 0) =
      ∑ A : Finset (AooTL L), if i ∈ A then ‖Uh A‖ else 0 := by
    intro j
    have h := hshift i (j - i)
    rwa [add_sub_cancel] at h
  have hsum : ∑ j : AooTL L, ∑ A : Finset (AooTL L), (if j ∈ A then ‖Uh A‖ else 0) =
      ∑ A : Finset (AooTL L), (A.card : ℝ) * ‖Uh A‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (AooTL L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hL : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hmul : (L : ℝ) ^ 2 * (∑ A : Finset (AooTL L), if i ∈ A then ‖Uh A‖ else 0) =
      ∑ A : Finset (AooTL L), (A.card : ℝ) * ‖Uh A‖ := by
    rw [← hsum, Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  rw [aooNormL, ← hmul, mul_div_cancel_left₀ _ hL]

/-- The norm `‖·‖_L` is nonnegative. -/
theorem aooNormL_nonneg (Uh : Finset (AooTL L) → ℂ) : 0 ≤ aooNormL L Uh :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (sq_nonneg _)

/-- The norm of the zero family. -/
theorem aooNormL_zero : aooNormL L (0 : Finset (AooTL L) → ℂ) = 0 := by
  simp only [aooNormL, Pi.zero_apply, norm_zero, mul_zero, Finset.sum_const_zero, zero_div]

/-- The norm `‖·‖_L` is absolutely homogeneous. -/
theorem aooNormL_smul (c : ℂ) (Uh : Finset (AooTL L) → ℂ) :
    aooNormL L (c • Uh) = ‖c‖ * aooNormL L Uh := by
  unfold aooNormL
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Pi.smul_apply, norm_smul]
  ring

/-- The triangle inequality for `‖·‖_L`. -/
theorem aooNormL_add_le (Uh Vh : Finset (AooTL L) → ℂ) :
    aooNormL L (Uh + Vh) ≤ aooNormL L Uh + aooNormL L Vh := by
  unfold aooNormL
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ ?_) (sq_nonneg _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)

/-- The triangle inequality for `‖·‖_L`, for a difference. -/
theorem aooNormL_sub_le (Uh Vh : Finset (AooTL L) → ℂ) :
    aooNormL L (Uh - Vh) ≤ aooNormL L Uh + aooNormL L Vh := by
  unfold aooNormL
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ ?_) (sq_nonneg _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)

/-- `‖Uh - Vh‖_L = ‖Vh - Uh‖_L`. -/
theorem aooNormL_sub_comm (Uh Vh : Finset (AooTL L) → ℂ) :
    aooNormL L (Uh - Vh) = aooNormL L (Vh - Uh) := by
  unfold aooNormL
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

/-- The norm `‖·‖_L` only depends on the coefficients at the nonempty sets. -/
theorem aooNormL_congr {Uh Vh : Finset (AooTL L) → ℂ}
    (h : ∀ A : Finset (AooTL L), A.Nonempty → Uh A = Vh A) :
    aooNormL L Uh = aooNormL L Vh := by
  unfold aooNormL
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
  · rw [h A hA]

/-- The norm `‖·‖_L` is continuous for the product topology. -/
theorem continuous_aooNormL : Continuous (aooNormL L) := by
  have h : aooNormL L = fun Uh : Finset (AooTL L) → ℂ ↦
      (∑ A : Finset (AooTL L), (A.card : ℝ) * ‖Uh A‖) / (L : ℝ) ^ 2 := rfl
  rw [h]
  exact (continuous_finsetSum _ fun A _ ↦
    continuous_const.mul (continuous_apply A).norm).div_const _

/-- Each coefficient at a nonempty set is bounded by `N ‖Uh‖_L`, `N = L²`. -/
theorem norm_apply_le_aooNormL (Uh : Finset (AooTL L) → ℂ) {A : Finset (AooTL L)}
    (hA : A.Nonempty) : ‖Uh A‖ ≤ (L : ℝ) ^ 2 * aooNormL L Uh := by
  rw [aooTorus_sq_mul_aooNormL]
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  calc ‖Uh A‖ ≤ (A.card : ℝ) * ‖Uh A‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    _ ≤ ∑ B : Finset (AooTL L), (B.card : ℝ) * ‖Uh B‖ :=
      Finset.single_le_sum (f := fun B : Finset (AooTL L) ↦ (B.card : ℝ) * ‖Uh B‖)
        (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (Finset.mem_univ A)

/-- The coefficients at the nonempty sets have total mass at most `N ‖Uh‖_L`, `N = L²`. -/
theorem aooTorus_sum_norm_le (Uh : Finset (AooTL L) → ℂ) :
    (∑ A : Finset (AooTL L), if A.Nonempty then ‖Uh A‖ else 0) ≤
      (L : ℝ) ^ 2 * aooNormL L Uh := by
  rw [aooTorus_sq_mul_aooNormL]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  split_ifs with hA
  · have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  · exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

end Ising3D
