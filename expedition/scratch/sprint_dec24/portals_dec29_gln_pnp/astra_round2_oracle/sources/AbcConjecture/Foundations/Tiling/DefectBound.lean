module

public import AbcConjecture.Foundations.Tiling.ThickLiouville
public import AbcConjecture.Foundations.Tiling.FunctionalLaws
import AbcConjecture.Foundations.Tiling.DefectBound.Defect

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem primeDefect_le (C : LiouvilleClass) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → E2) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {η₀ j h G : ℝ} (hη₀ : 0 < η₀) (hj : 0 ≤ j)
    (hG : Flat.V1 y ≤ G) (hG0 : 0 < G) (hth : Thick T y (C.F.val (at' T y) - η₀) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → Cat V) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (at' (kr T (z ℓ).unitTensorProduct) y) - cl C.F.toPFun ℓ G (kr T (z ℓ).unitTensorProduct) y) ≤
      h + j := by
  have _ : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := Cat.exists_prod fun ℓ : S => z ℓ
  obtain ⟨ord, hord, ht⟩ := DeficitBound.exists_ord t
  have hor : DeficitBound.Oriented (kr T w.unitTensorProduct) y ord (h + 0) (j + 0)
      {F | C.F.val (at' (kr T w.unitTensorProduct) y) - η₀ ≤ F.val (at' (kr T w.unitTensorProduct) y)} := by
    refine (DeficitBound.oriented_of_rows hord ht A hA (fun F hF => hth F ?_) hh).kr (DeficitBound.oriented_cat hord w) h0 w.unitTensorProduct_ne_zero
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.unitTensorProduct_ne_zero, F.mul _ _ y h0 w.unitTensorProduct_ne_zero, DeficitBound.val_cat_eq F C.F] at hF
    linarith
  rw [add_zero, add_zero] at hor
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (hor.sum_deficit_le C (hT.kr w.integral) (kronecker_ne_zero₂ h0 w.unitTensorProduct_ne_zero) hη₀ hj hG hG0 hS)
  exact DeficitBound.deficit_le_prod (hS ℓ hℓ) ((C.F.g_eq_V1 y).trans_le hG) hG0 hw h0 ⟨ℓ, hℓ⟩

theorem tame (C : LiouvilleClass) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → E2) {G : ℝ} (hG : Flat.V1 y ≤ G)
    (hG0 : 0 < G) : Tame C.F.toPFun ℓ G y := by
  intro z
  let one : (V → Unit) → ℚ := unitOn univ
  have hone : ∀ x, one x = 1 := fun x => by simp [one, unitOn]
  have hth : Thick one y (C.F.val (at' one y) - 1) (Real.log (univ : Finset Unit).card - 0) := fun F _ => by
    simpa using thickAt_unitOn (M := Unit) F univ_nonempty y
  have hA := primeDefect_le C (integral_unitOn _) (unitOn_ne_zero _) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG hG0 hth (fun a => by simp [unitOn]) {ℓ} (by simpa) fun _ => z
  have he : ZEquiv (kr one z.unitTensorProduct) z.unitTensorProduct :=
    ZEquiv.of_equiv (fun _ => Equiv.punitProd _) fun x => by simp [kr, hone]
  have hd := DeficitBound.deficit_congr hℓ ((C.F.g_eq_V1 y).trans_le hG) hG0 he z.unitTensorProduct_ne_zero
  rw [sum_singleton, add_zero, ← DeficitBound.deficit, hd, DeficitBound.deficit] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))

theorem sum_log_mul_val_sub_cHat_le (C : LiouvilleClass) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → E2) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {η₀ j h G : ℝ} (hη₀ : 0 < η₀) (hj : 0 ≤ j)
    (hG : Flat.V1 y ≤ G) (hG0 : 0 < G) (hth : Thick T y (C.F.val (at' T y) - η₀) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (at' T y) - decompositionValueHat C.F.toPFun ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ : ℕ) : ∃ z : Cat V, cl C.F.toPFun ℓ G (kr T z.unitTensorProduct) y - C.F.val (at' z.unitTensorProduct y) <
      decompositionValueHat C.F.toPFun ℓ G T y + ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : Cat V, r = cl C.F.toPFun ℓ G (kr T z.unitTensorProduct) y - C.F.val (at' z.unitTensorProduct y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (at' T y) - decompositionValueHat C.F.toPFun ℓ G T y) ≤ ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (at' (kr T (z ℓ).unitTensorProduct) y) - cl C.F.toPFun ℓ G (kr T (z ℓ).unitTensorProduct) y) + Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).unitTensorProduct_ne_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [primeDefect_le C hT h0 y t A hA hη₀ hj hG hG0 hth hh S hS z]

def _root_.AbcFoundations.LiouvilleClass.leastMemberValueHat (C : LiouvilleClass) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → E2)
    (hy : 0 < Flat.V1 y) : IntegralFunctional V :=
  Tiling.valueHatIntegralFunctional hℓ (C.F.g_eq_V1 y).le hy (tame C hℓ y le_rfl hy)

end AbcFoundations.Tiling
