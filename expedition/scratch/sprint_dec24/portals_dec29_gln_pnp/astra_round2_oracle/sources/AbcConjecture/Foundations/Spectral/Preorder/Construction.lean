module

public import AbcConjecture.Foundations.Spectral.Preorder.Digits
public import AbcConjecture.Foundations.Spectral.Preorder.Sign
public import AbcConjecture.Foundations.Spectral.Preorder.Onset

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace ModOne

noncomputable def l1 (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem l1_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ l1 T := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_l1 (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ l1 T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem l1_tensorPow (n : ℕ) (T : (∀ v, Y v) → ℚ) : l1 (pw n T) = l1 T ^ n := by
  rw [l1, l1, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [pw, abs_prod, Equiv.piComm]

theorem l1_tensorPow_le (n : ℕ) (T : (∀ v, Y v) → ℚ) : l1 (pw n T) ≤ Real.exp (l1 T * n) :=
  (l1_tensorPow n T).trans_le (pow_le_exp (l1_nonneg T) n)

theorem card_pi_fin_fun (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def blocks (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem tensorPow_tensorPow_blocks (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    pw l (pw m T) z = pw (l * m) T fun v => blocks l m _ (z v) := by
  simp only [pw]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [blocks]

theorem tensorPow_split (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v) (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, pw (l * m + r) S x = pw r S (fun v => g₀ v (x v)) * pw l (pw m S) fun v => g₁ v (x v) := by
  refine ⟨fun v x i => x (Fin.natAdd _ i), fun v x => (blocks l m _).symm fun i => x (Fin.castAdd r i), fun x => ?_⟩
  rw [tensorPow_tensorPow_blocks, mul_comm (pw r S _)]
  simp only [Equiv.apply_symm_apply, pw, Fin.prod_univ_add]

theorem tensorPow_kronecker_apply (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin n → X v × Y v) :
    pw n (kr S T) z = kr (pw n S) (pw n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [pw, kr, prod_mul_distrib]

theorem tensorPow_unitOn_eq {A : Type} [DecidableEq A] (n : ℕ) :
    pw n (unitOn (A := A) (univ : Finset V)) = unitOn (A := Fin n → A) univ := by
  funext z
  simp only [pw, unitOn, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end ModOne

open ModOne

variable {O : ThresholdClass} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem ApproxMod1.mono {θ acc acc' : ℝ} {J : ℕ} (h : ApproxMod1 θ acc J S T) (ha : acc ≤ acc') :
    ApproxMod1 θ acc' J S T :=
  let ⟨A, e, W, h⟩ := h
  ⟨A, e, W, fun x => (h x).trans ha⟩

theorem TensorLeModOne.of_approx (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      TApprox θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (pw n S) (pw n T)) :
    TensorLeModOne O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with hη'
  have hη'0 : 0 < η' := by positivity
  refine ((ThresholdClass.From.scale' (h η' hη'0) one_le_two).and (O.from_large ((9 + 4 / η' ^ 2) / η'))).mono ?_
  rintro C hC n ⟨⟨hCn, h⟩, hn⟩ θ
  obtain ⟨a, ha, herr⟩ := exists_digits hη'0 hC (by linarith) hn
  obtain ⟨J, hJ, hA⟩ := (h θ).approxMod1 (hT.pw n) a
  refine ⟨J, hJ.trans ?_, hA.mono ?_⟩
  · calc _ ≤ Real.exp (η' * n) * Real.exp (2 * (η' * n)) ^ (Fintype.card V + 1) := by gcongr
      _ = Real.exp (η * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hη']
        congr 1
        push_cast
        field_simp
        ring
  · have h1 : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (by linarith)
    rw [neg_mul, neg_mul]
    exact (add_le_add le_rfl herr).trans (exp_add_exp_le (by linarith) le_rfl)

theorem TensorLeModOne.of_approx_lin (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.From fun C n => ∀ θ : ℝ,
      TApprox θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (pw n S) (pw n T)) : TensorLeModOne O S T :=
  TensorLeModOne.of_approx hT fun η hη => ((h η hη).and (O.from_large (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
    (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (lin_le_exp hη hn.2))

theorem TensorLeModOne.approx (h : TensorLeModOne O S T) : ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      TApprox θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (pw n S) (pw n T) := by
  refine ⟨l1 T, l1_nonneg T, fun η hη => ThresholdClass.From.mono (h η hη) fun C _ n hn θ => ?_⟩
  obtain ⟨J, hJ, hA⟩ := hn θ
  exact (hA.tApprox (Real.one_le_exp (mul_nonneg (l1_nonneg T) n.cast_nonneg)) (l1_tensorPow_le n T)).mono le_rfl hJ le_rfl

end AbcFoundations
