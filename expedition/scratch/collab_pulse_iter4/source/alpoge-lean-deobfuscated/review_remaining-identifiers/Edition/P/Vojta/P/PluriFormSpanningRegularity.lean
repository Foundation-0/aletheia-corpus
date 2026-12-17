/- Reading edition
For every n, wedges of n Kähler differentials span the nth exterior power. Tensoring
these spanning families expresses each pluriform as a finite sum of tensors of
wedges, proving regularity when the allowed coefficient set is the whole field.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

private theorem wedge_differentials_span_top (n : ℕ) :
    Submodule.span K (Set.range (wedgeD2 k (K := K) n)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← exteriorPower.ιMulti_span_of_span (R := K) (n := n) (M := Ω[K⁄k])
    (KaehlerDifferential.span_range_derivation k K)]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, ha, rfl⟩
  choose z hz using fun i => ha (Set.mem_range_self i)
  exact ⟨z, by simp only [wedgeD2, hz]⟩

private theorem pluri_form_tensors_span_top (n m : ℕ) :
    Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => wedgeD2 k n (z e) : PluriForm2 k K n m)) = ⊤ := by
  have h : (Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => wedgeD2 k n (z e) : PluriForm2 k K n m))).mkQ = 0 :=
    PiTensorProduct.ext_of_span_eq_top (g := fun (_ : Fin m) (z : Fin n → K) => wedgeD2 k n z)
      (fun _ => wedge_differentials_span_top k n) fun z => by
        rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨z, rfl⟩
  rw [← Submodule.ker_mkQ (Submodule.span K _), h, LinearMap.ker_zero]

theorem forms_regular_univ : FormsRegularUniv := by
  intro k K _ _ _ n m ω
  have hω : ω ∈ Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => wedgeD2 k n (z e) : PluriForm2 k K n m)) := by
    rw [pluri_form_tensors_span_top]
    trivial
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hω
  let e := c.support.equivFin
  refine ⟨c.support.card, fun a => c (e.symm a), fun a => (e.symm a : Fin m → Fin n → K),
    fun _ => trivial, fun _ _ _ => trivial, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort, ← Equiv.sum_comp e.symm]

end ArithmeticCore.V.SchemeSetting2
