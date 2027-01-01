import SmallRange.TupleNat

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

namespace Bits

/- Same expression as Nat.pair, with the two arithmetic operations
verified by finite computation tables. -/
def Index (D w z i j k : Z) :=
  (i ∈ j ∧ ∃ p ∈ w, Product D w z j j p ∧ Sum D w z p i k) ∨
  (i ∉ j ∧ ∃ p ∈ w, Product D w z i i p ∧ ∃ q ∈ w, Sum D w z p i q ∧ Sum D w z q j k)

theorem index_iff (d : ModelsZF D) (a : x ∈ omegaZ) (b : y ∈ omegaZ) :
    Index D omegaZ (natZ 0) x y k ↔ k = num D x y := by
  obtain ⟨i,rfl⟩ := omegaZ_cases a
  obtain ⟨j,rfl⟩ := omegaZ_cases b
  unfold Index
  rw [num_eq d]
  simp only [product_iff d,natZ_lt,Nat.pair]
  split
  · rename_i l
    simp only [l,true_and,not_true_eq_false,false_and,or_false]
    exact ⟨by rintro ⟨_,_,rfl,h⟩; exact (sum_iff d _ _).mp h,
      fun h => ⟨_,natZ_in_omega _,rfl,(sum_iff d _ _).mpr h⟩⟩
  · rename_i l
    simp only [l,false_and,not_false_eq_true,true_and,false_or]
    exact ⟨by
      rintro ⟨_,_,rfl,q,_,t,h⟩
      rw [(sum_iff d _ _).mp t] at h
      exact (sum_iff d _ _).mp h,
      fun h => ⟨_,natZ_in_omega _,rfl,_,natZ_in_omega _,(sum_iff d _ _).mpr rfl,
        (sum_iff d _ _).mpr h⟩⟩

theorem sum_code (w z i j k : ι) :
    Expressible (fun M v => Sum M (v w) (v z) (v i) (v j) (v k)) := by
  unfold Sum Run Next
  firstOrder

theorem product_code (w z i j k : ι) :
    Expressible (fun M v => Product M (v w) (v z) (v i) (v j) (v k)) := by
  unfold Product
  unfold Run Next
  firstOrder

theorem index_code (w z i j k : ι) :
    Expressible (fun M v => Index M (v w) (v z) (v i) (v j) (v k)) := by
  unfold Index
  apply Expressible.disj
  · apply Expressible.conj (Expressible.member _ _)
    apply Expressible.bounded
    exact Expressible.conj (product_code _ _ _ _ _) (sum_code _ _ _ _ _)
  apply Expressible.conj (Expressible.member _ _).neg
  apply Expressible.bounded
  apply Expressible.conj (product_code _ _ _ _ _)
  apply Expressible.bounded
  exact Expressible.conj (sum_code _ _ _ _ _) (sum_code _ _ _ _ _)

end Bits
end
end VerificationMaster.SmallRange.Prefix
