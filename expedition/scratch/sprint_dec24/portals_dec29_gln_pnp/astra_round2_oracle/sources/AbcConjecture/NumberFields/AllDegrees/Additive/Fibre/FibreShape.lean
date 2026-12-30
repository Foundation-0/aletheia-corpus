import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

namespace FibreShape
variable {A : Host} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem lin_eq (C : A.Curve k R H N z) (v : Fin k) (a b : A.F) : C.E.lin v (a, b) = a - (N v : A.F) * b := by
  simp [HarderNarasimhan.Data.lin, C.E.cast v, C.gz v, intCastMatrix₂, FiberClasses.node]
  ring

theorem off (C : A.Curve k R H N z) {s : A.O} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.Off ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [lin_eq, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem off_neg (C : A.Curve k R H N z) {a b : A.F} (hp : C.E.Off (a, b)) : C.E.Off (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [lin_eq] at h ⊢
    linear_combination -h

theorem curve_totalRange_eq (C : A.Curve k R H N z) : C.E.RR = k * R := by simp [HarderNarasimhan.Data.RR, C.range]

theorem toField_evRow (s : A.O) (Q e : ℕ) :
    toField (HarderNarasimhan.evRow (s, (Q : A.O)) e) = HarderNarasimhan.evRow ((s : A.F), (Q : A.F)) e := by
  rw [toField, HarderNarasimhan.evRow_map]
  simp

theorem toField_mulLin (s : A.O) (Q e : ℕ) :
    toField (HarderNarasimhan.mulLin (Q : A.O) (-s) e) = HarderNarasimhan.mulLin (Q : A.F) (-(s : A.F)) e := by
  rw [toField, HarderNarasimhan.mulLin_map]
  simp

theorem fin (C : A.Curve k R H N z) {p : A.F × A.F} (hp : C.E.Off p) : A.Fin' (C.E.fib p) := by
  rw [← C.E.hnCurve_fiber_of_off hp]
  refine ⟨(C.E.finite_range_hnCurve_step.image (·.fib p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [HarderNarasimhan.Data.hnCurve_fiber_step, C.E.labelWordSubbundle_fib _ hp.1]
  exact PP.Word.map _ (C.E.word_hFam (fun v => (C.E.fin v).2) _ _).1

theorem intLab (C : A.Curve k R H N z) {p : A.F × A.F} (hp : C.E.Off p) : HarderNarasimhan.IsIntegerLabel (C.E.fib p) (k * R) := by
  rw [← C.E.hnCurve_fiber_of_off hp, ← curve_totalRange_eq C]
  exact C.E.intLab_fib hp.1

theorem mean (C : A.Curve k R H N z) {p : A.F × A.F} (hp : C.E.Off p) : (C.E.fib p).mean = ∑ v, (z v).mean := by
  rw [← C.E.hnCurve_fiber_of_off hp, C.E.mean_fib hp.1]
  simp [C.lab]

theorem ker_eq (C : A.Curve k R H N z) {s : A.O} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.Gam (j + 1) ⊓ PP.Sub.comap (toField (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.Gam j).map (toField (HarderNarasimhan.mulLin (Q : A.O) (-s) j)) := by
  have hp := off C hs hQ
  rw [toField_evRow, toField_mulLin, HarderNarasimhan.comap_evRow_bot hp.1, ← C.E.Gam_comap (off_neg C hp) j, PP.Sub.map_comap,
    inf_comm]

theorem img_eq (C : A.Curve k R H N z) {s : A.O} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.Gam (j + 1)).map (toField (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1))) =
      (fibAt C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := off C hs hQ
  have idx : C.E.idx ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [HarderNarasimhan.Data.idx, curve_totalRange_eq, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [fibAt, C.E.fib_step hp, toField_evRow]
  exact congrArg (fun e => (C.E.Gam e).map (HarderNarasimhan.evRow ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem sum_sum_range (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_length_sub_eq_norm_sq_sub (C : A.Curve k R H N z) {p : A.F × A.F} (hp : C.E.Off p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FiniteLengthSystem.lg (C.E.Gam j) - j * FiniteLengthSystem.lg ((C.E.fib p).step ((k * R : ℕ) - (j : ℝ)))) =
      nrm (C.E.fib p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.length_Gamma_eq_sum_hnCurve_steps hp.1, C.E.hnCurve_fiber_of_off hp, curve_totalRange_eq C]
  rw [(intLab C hp).nrm_sq, A.mass, mul_one, Finset.sum_sub_distrib, sum_sum_range, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end FibreShape

theorem fibreShape : FibreShape := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := FibreShape.off C hs hQ
  ⟨FibreShape.fin C hp, FibreShape.intLab C hp, FibreShape.mean C hp,
    fun j => ⟨FibreShape.ker_eq C hs hQ j, FibreShape.img_eq C hs hQ j⟩, FibreShape.sum_length_sub_eq_norm_sq_sub C hp⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
