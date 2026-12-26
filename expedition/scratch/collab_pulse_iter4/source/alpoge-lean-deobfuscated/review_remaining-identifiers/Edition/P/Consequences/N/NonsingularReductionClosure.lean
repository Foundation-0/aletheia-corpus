/- Reading edition
Derives closure of points with nonsingular reduction from the singular addition criterion
by first establishing closure under negation.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

open Classical in
theorem nonsingular_closure_of_singular_add : SingularAddImpliesClosure := by
  intro hSingularAdd p _ W _
  have neg_mem (P) (hP : P ∈ importedNonsingularPoints W) : -P ∈ importedNonsingularPoints W := by
    by_contra h
    exact hSingularAdd p W (-P) P h hP (by simpa using zero_mem_nonsingular_points W)
  let H : AddSubgroup (W.baseChange ℚ_[p]).toAffine.Point :=
    { carrier := importedNonsingularPoints W
      zero_mem' := zero_mem_nonsingular_points W
      add_mem' := fun {P Q} hP hQ ↦ by
        by_contra h
        exact hSingularAdd p W _ _ h (neg_mem Q hQ) (by simpa using hP)
      neg_mem' := fun {P} hP ↦ neg_mem P hP }
  exact congrArg SetLike.coe (AddSubgroup.closure_eq H)

end ArithmeticResults
