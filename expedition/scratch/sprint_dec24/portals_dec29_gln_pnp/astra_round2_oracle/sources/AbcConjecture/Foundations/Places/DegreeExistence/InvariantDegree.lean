module

public import AbcConjecture.Foundations.Places.Degree
import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree.InequalitySystem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard Arith InvariantDegree

theorem nonempty_degree (A : Arith) : Nonempty (Degree A) := by
  classical
  obtain ⟨f, hG, φ, hφ, hrow⟩ := exists_solution A
  refine ⟨{
    deg := fun S => if h : A.Word S then f (cls S h) else 0
    summable := fun t S h => eTotalTorsion_ne_top t h
    nonpos := fun S h => ?_
    oplus := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    img := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := hrow _ _ (.neg (cls S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := hrow _ _ (.add (cls S h) (cls S' h'))
    have h₂ := hrow _ _ (.sub (cls S h) (cls S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (word_osum_of_word h h'), class_directSum_eq_add h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (word_map _ h), cls_perm e h]
  · rw [dite_eq_left h, dite_eq_left (word_act g h), ← smul_cls g h, hG]
  · rw [dite_eq_left (word_step hU), ← hφ]
    exact hrow _ _ (.step hU)
  · have := hrow _ _ (.img hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (word_map _ h)]
    linarith
  · have := hrow _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (word_map _ h), dite_eq_left (word_comap _ h)]
    linarith

end AbcFoundations
