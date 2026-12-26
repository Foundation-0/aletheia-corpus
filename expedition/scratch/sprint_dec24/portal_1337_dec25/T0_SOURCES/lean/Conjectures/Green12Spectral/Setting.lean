import Conjectures.Green12Spectral.Trace

/-!
# The host and the rung operator

A *host* is a pair of finite probability spaces with weights `e x ^ 2` on rows and `f y ^ 2`
on columns, together with a kernel `W` with values in `[0, C]` whose row and column means are one.
We write `ladder k` for `t(H_k, W)`, the expected product of the edge weights of the ladder
`H_k` (row `i` joined to columns `i - 1, i, i + 1` modulo `k`) over independent samples.
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

/-- A weighted bipartite host.  The probability weights are `e x ^ 2` and `f y ^ 2`. -/
structure Host (X Y : Type*) [Fintype X] [Fintype Y] where
  e : X → ℝ
  f : Y → ℝ
  W : X → Y → ℝ
  C : ℝ
  he : ∀ x, 0 < e x
  hf : ∀ y, 0 < f y
  he1 : ∑ x, e x ^ 2 = 1
  hf1 : ∑ y, f y ^ 2 = 1
  hW0 : ∀ x y, 0 ≤ W x y
  hWC : ∀ x y, W x y ≤ C
  hrow : ∀ x, ∑ y, f y ^ 2 * W x y = 1
  hcol : ∀ y, ∑ x, e x ^ 2 * W x y = 1

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] (H : Host X Y)

/-- `t(H_k, W)` for the ladder with `k = m + 1` rungs. -/
noncomputable def ladder (m : ℕ) : ℝ :=
  ∑ a : Fin (m + 1) → X, ∑ b : Fin (m + 1) → Y,
    ∏ l : Fin (m + 1), (H.e (a l) ^ 2 * H.f (b l) ^ 2 *
      (H.W (a l) (b (l - 1)) * H.W (a l) (b l) * H.W (a l) (b (l + 1))))

/-- The weighted kernel `e x f y W x y`. -/
noncomputable def wh (x : X) (y : Y) : ℝ := H.e x * H.f y * H.W x y

/-- The centred weighted kernel `e x f y (W x y - 1)`. -/
noncomputable def gh (x : X) (y : Y) : ℝ := H.e x * H.f y * (H.W x y - 1)

/-- Square roots of the rung weights. -/
noncomputable def r (p : X × Y) : ℝ := Real.sqrt (H.W p.1 p.2)

/-- The symmetrised rung operator. -/
noncomputable def Tt (p q : X × Y) : ℝ := H.r p * H.r q * H.wh p.1 q.2 * H.wh q.1 p.2

/-- The two-factor part of the rung operator. -/
noncomputable def Ss (p q : X × Y) : ℝ := H.r p * H.r q * H.gh p.1 q.2 * H.gh q.1 p.2

/-- The square root of the rung probability. -/
noncomputable def rho (p : X × Y) : ℝ := H.r p * H.e p.1 * H.f p.2

/-- The fourth spectral moment `∑ sᵢ⁴ = tr ((G*G)²)`. -/
noncomputable def xx : ℝ := ∑ y, ∑ y', (∑ x, H.gh x y * H.gh x y') ^ 2

theorem r_sq (p : X × Y) : H.r p * H.r p = H.W p.1 p.2 :=
  Real.mul_self_sqrt (H.hW0 _ _)

theorem r_nonneg (p : X × Y) : 0 ≤ H.r p := Real.sqrt_nonneg _

theorem wh_nonneg (x : X) (y : Y) : 0 ≤ H.wh x y :=
  mul_nonneg (mul_nonneg (H.he x).le (H.hf y).le) (H.hW0 x y)

theorem Tt_nonneg (p q : X × Y) : 0 ≤ H.Tt p q :=
  mul_nonneg (mul_nonneg (mul_nonneg (H.r_nonneg p) (H.r_nonneg q)) (H.wh_nonneg _ _))
    (H.wh_nonneg _ _)

theorem Tt_symm (p q : X × Y) : H.Tt p q = H.Tt q p := by
  unfold Tt; ring

theorem Ss_symm (p q : X × Y) : H.Ss p q = H.Ss q p := by
  unfold Ss; ring

theorem wh_eq (x : X) (y : Y) : H.wh x y = H.gh x y + H.e x * H.f y := by
  unfold wh gh; ring

end Host

section shift

variable {n : ℕ}

theorem prod_shift_add (g : Fin (n + 1) → ℝ) : ∏ l, g (l + 1) = ∏ l, g l :=
  Fintype.prod_equiv (Equiv.addRight (1 : Fin (n + 1))) (fun l => g (l + 1)) g (fun _ => rfl)

theorem prod_shift_sub (g : Fin (n + 1) → ℝ) : ∏ l, g (l - 1) = ∏ l, g l :=
  Fintype.prod_equiv (Equiv.subRight (1 : Fin (n + 1))) (fun l => g (l - 1)) g (fun _ => rfl)

end shift

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] (H : Host X Y)

theorem prod_Tt (m : ℕ) (a : Fin (m + 1) → X) (b : Fin (m + 1) → Y) :
    ∏ l : Fin (m + 1), H.Tt (a l, b l) (a (l + 1), b (l + 1)) =
      ∏ l : Fin (m + 1), (H.e (a l) ^ 2 * H.f (b l) ^ 2 *
        (H.W (a l) (b (l - 1)) * H.W (a l) (b l) * H.W (a l) (b (l + 1)))) := by
  have h1 : ∀ l : Fin (m + 1), H.Tt (a l, b l) (a (l + 1), b (l + 1)) =
      (H.r (a l, b l) * H.r (a (l + 1), b (l + 1))) *
      (H.e (a l) * H.f (b (l + 1)) * H.W (a l) (b (l + 1))) *
      (H.e (a (l + 1)) * H.f (b l) * H.W (a (l + 1)) (b l)) := by
    intro l; unfold Tt wh; ring
  simp_rw [h1]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow]
  have hr := prod_shift_add (fun l => H.r (a l, b l))
  have hf := prod_shift_add (fun l => H.f (b l))
  have he := prod_shift_add (fun l => H.e (a l))
  have hW := prod_shift_sub (fun l => H.W (a l) (b l))
  have hWm : ∏ l : Fin (m + 1), H.W (a (l + 1)) (b l) = ∏ l : Fin (m + 1), H.W (a l) (b (l - 1)) := by
    exact Fintype.prod_equiv (Equiv.addRight (1 : Fin (m + 1)))
      (fun l => H.W (a (l + 1)) (b l)) (fun l => H.W (a l) (b (l - 1))) (fun l => by simp)
  have hrr : (∏ l : Fin (m + 1), H.r (a l, b l)) * ∏ l : Fin (m + 1), H.r (a l, b l) =
      ∏ l : Fin (m + 1), H.W (a l) (b l) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun l _ => H.r_sq (a l, b l))
  rw [hr, hf, he, hWm, ← hrr]
  ring

/-- The ladder is the trace of the `k`-th power of the symmetrised rung operator. -/
theorem ladder_eq_cyc (m : ℕ) :
    H.ladder m = ∑ p : Fin (m + 1) → X × Y, ∏ l : Fin (m + 1), H.Tt (p l) (p (l + 1)) := by
  unfold ladder
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin (m + 1)) (fun _ => X)
    (fun _ => Y)).symm _ _ (fun ab => ?_)
  obtain ⟨a, b⟩ := ab
  exact (H.prod_Tt m a b).symm

end Host

end Green12Spectral
