import PCurvature.Monodromy.Slice.DenseConjugation
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
namespace PCurvatureTheory.Monodromy.Slice
open Function
variable {R K G r : Type} [CommRing R] [CommRing K] [Algebra K R] [Fintype r] [DecidableEq r] {m I : Ideal R} {x y : Matrix r r R} {k : ℕ}

theorem mul_mem (h : x ∈ I.matrix r) (h' : y ∈ m.matrix r) : x * y ∈ (I * m).matrix r :=
  fun a b => sum_mem fun c _ => Ideal.mul_mem_mul (h a c) (h' c b)

theorem mul_mem_right (h : x ∈ I.matrix r) (y) : x * y ∈ I.matrix r := fun a _ => sum_mem fun c _ => I.mul_mem_right _ (h a c)

theorem isUnit_one_add (nil : m ^ k = ⊥) (h : x ∈ m.matrix r) : IsUnit (1 + x) := by
  have (n : ℕ) : x ^ n ∈ (m ^ n).matrix r := by
    induction n with
    | zero => simp
    | succ n ih => exact mul_mem ih h
  exact IsNilpotent.isUnit_one_add ⟨k, by simpa [nil] using this k⟩

theorem twist_step {A B : G → G → Matrix r r R} {g : G → (Matrix r r R)ˣ} {x : G → Matrix r r R} (hg : ∀ i, (g i).val = 1 + x i)
    (hx : ∀ i, x i ∈ I.matrix r) (le : I ≤ m) {i j} (h : B i j - A i j ∈ m.matrix r) :
    twist g B i j - A i j ∈ m.matrix r ∧ twist g B i j - A i j - (B i j - A i j + cob A x i j) ∈ (I * m).matrix r := by
  have e : twist g B i j * (g j).val = (g i).val * B i j := (g j).inv_mul_cancel_right _
  generalize twist g B i j = B' at *
  rw [hg, hg] at e
  have h' : B' - A i j ∈ m.matrix r := by
    convert add_mem h (Ideal.matrix_monotone r le (sub_mem (mul_mem_right (hx i) (B i j)) (Ideal.mul_mem_left _ B' (hx j)))) using 1
    linear_combination (norm := noncomm_ring) e
  refine ⟨h', ?_⟩
  convert sub_mem (mul_mem (hx i) h) (mul_comm m I ▸ mul_mem h' (hx j)) using 1
  rw [cob]; linear_combination (norm := noncomm_ring) e

theorem exists_twist {s : Type} [Fintype s] (nil : m ^ k = ⊥) (e : s → G × G × r × r) {M : G → G → Matrix r r K}
    (h : Surjective fun x q => entry (cob M x) (e q)) {B : G → G → Matrix r r R} (hB : ∀ i j, B i j - (M i j).map (algebraMap K R) ∈ m.matrix r) (n : ℕ) :
    ∃ g, (∀ q, entry (twist g B) (e q) - algebraMap K R (entry M (e q)) ∈ m ^ (n + 1)) ∧ ∀ i, (g i).val - 1 ∈ m.matrix r := by
  classical
  induction n with
  | zero => exact ⟨1, fun q => by simpa [entry, twist] using hB (e q).1 (e q).2.1 (e q).2.2.1 (e q).2.2.2, by simp⟩
  | succ n ih =>
    obtain ⟨g, hc, hg⟩ := ih
    choose y hy using fun p => h (Pi.single p 1)
    let A i j := (M i j).map (algebraMap K R)
    let c q := entry (twist g B) (e q) - algebraMap K R (entry M (e q))
    let x i := ∑ p, -c p • (y p i).map (algebraMap K R)
    have hx i : x i ∈ (m ^ (n + 1)).matrix r := sum_mem fun p _ _ _ => Ideal.mul_mem_right _ _ (neg_mem (hc p))
    have le : m ^ (n + 1) ≤ m := Ideal.pow_le_self n.succ_ne_zero
    have hm i := Ideal.matrix_monotone r le (hx i)
    choose u hu using fun i => isUnit_one_add nil (hm i)
    refine ⟨u * g, fun q => ?_, fun i => ?_⟩
    · have comm i j : cob A x i j = ∑ p, -c p • (cob M (y p) i j).map (algebraMap K R) := by
        simp only [cob, A, x, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.map_sub _ (map_sub _), Matrix.map_mul, smul_sub,
          Finset.sum_sub_distrib]
      have := (twist_step (A := A) hu hx le (twist_step (A := A) (fun _ => (add_sub_cancel ..).symm) hg le_rfl (hB (e q).1 (e q).2.1)).1).2 (e q).2.2.1 (e q).2.2.2
      rw [comm, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply] at this
      simp only [funext_iff, entry] at hy
      simpa [hy, Pi.single_apply, c, A, entry, twist, mul_assoc, pow_succ] using this
    convert add_mem (hg i) (mul_mem_right (hm i) (g i)) using 1
    rw [Pi.mul_apply, Units.val_mul, hu]; noncomm_ring

end PCurvatureTheory.Monodromy.Slice
