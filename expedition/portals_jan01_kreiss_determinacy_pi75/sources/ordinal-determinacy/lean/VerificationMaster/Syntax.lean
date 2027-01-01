import VerificationMaster.Names

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

theorem read_code (p r a u i x : ι) :
    Expressible (fun _ v => Read (v p) (v r) (v a) (v u) (v i) (v x)) := by
  unfold Read relates
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  have c : Expressible (fun W (v : Option ι → Z) =>
      ∃ z ∈ W, z = pair (v (some i)) (v (some x)) ∧ pair (v none) z ∈ v (some a)) := by firstOrder
  obtain ⟨φ,t⟩ := c
  refine ⟨φ,?_⟩
  intro W h S v k
  rw [t W h S v k]
  exact ⟨fun ⟨_,_,e,q⟩ => by rw [e] at q; exact q,fun q => ⟨_,snd_in h (h _ (k (some a)) q),rfl,q⟩⟩

theorem works_code (p r a u i x : ι) :
    Expressible (fun W v => Works W (v p) (v r) (v a) (v u) (v i) (v x)) := by
  unfold Works
  apply Expressible.conj
  · apply Expressible.bounded
    apply read_code
  apply Expressible.univ
  apply Expressible.univ
  apply Expressible.impl (read_code _ _ _ _ _ _)
  apply Expressible.impl (read_code _ _ _ _ _ _)
  firstOrder

theorem name_code (o p r u x a : ι) :
    Expressible (fun W v => Name W (v o) (v p) (v r) (v u) (v x) (v a)) := by
  unfold Name relates
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply works_code

theorem level_code (p r u x y t a b i : ι) :
    Expressible (fun W v => Level W (v p) (v r) (v u) (v x) (v y) (v t) (v a) (v b) (v i)) := by
  unfold Level Node Knows relates
  firstOrder

theorem branch_code (o p r u x y t a b : ι) :
    Expressible (fun W v => Branch W (v o) (v p) (v r) (v u) (v x) (v y) (v t) (v a) (v b)) := by
  unfold Branch relates
  apply Expressible.conj (name_code _ _ _ _ _ _)
  apply Expressible.conj (name_code _ _ _ _ _ _)
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply level_code

theorem split_code (o p r x y z t h : ι) :
    Expressible (fun W v => Split W (v o) (v p) (v r) (v x) (v y) (v z) (v t) (v h)) := by
  unfold Split relates
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (name_code _ _ _ _ _ _)
  apply Expressible.conj
  · apply Expressible.neg
    iterate 2 apply Expressible.bound
    apply Expressible.conj
    · apply branch_code
    apply branch_code
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.disj
  · apply Expressible.bound
    apply branch_code
  apply Expressible.bound
  apply branch_code

end
end VerificationMaster.Nice
