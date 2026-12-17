/- Reading edition
Shows coordinate changes preserve homogeneity of ideals, that saturation commutes with
reduction to the residue field, and that the saturated special fiber contains no nonzero
linear forms under a divisibility hypothesis.
-/

import P.Varieties.I.ImportedModelStructuralLemmas
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.F.SpecialFiberLinearForms
open MvPolynomial SmoothHypersurfaces2 IsLocalRing
variable {N : ℕ}

theorem hDist8 {A : Type} [CommRing A] (hSubstLaws3 : SubstitutionLaws) (hMove6 : MoveLaws) {I : Ideal (Poly2 N A)} (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (g : GL (Fin N) A)
    (f : Poly2 N A) (hf : f ∈ move g I) (m : ℕ) : homogeneousComponent m f ∈ move g I := by
  obtain ⟨f, rfl⟩ : ∃ f', subst g.val f' = f := ⟨subst (g⁻¹).val f, by rw [(hSubstLaws3 N A f).2.1, g.inv_mul, (hSubstLaws3 N A f).1]⟩
  replace hf := ((hMove6 N A I g).2.1 f).1 hf
  have e : subst g.val f = ∑ j ∈ Finset.range (f.totalDegree + 1), subst g.val (homogeneousComponent j f) :=
    (congrArg _ (sum_homogeneousComponent f).symm).trans (map_sum (aeval _) _ _)
  rw [e, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [homogeneousComponent_of_mem ((hSubstLaws3 N A _).2.2.1 g.val j (homogeneousComponent_isHomogeneous j f))]
  split_ifs
  exacts [((hMove6 N A I g).2.1 _).2 (h f hf j), zero_mem _]
variable {O : Type} [CommRing O] [IsLocalRing O] {π : O} (hπ : maximalIdeal O = Ideal.span {π}) (J : Ideal (Poly2 N O))
include hπ
theorem comap_saturation_residue : (hom_isSaturated (J.map (map (residue O)))).comap (map (residue O)) = hom_isSaturated (J ⊔ Ideal.span {C π}) := by
  have e : (J.map (map (residue O))).comap (map (residue O) : Poly2 N O →+* _) = J ⊔ Ideal.span {C π} := by
    rw [Ideal.comap_map_of_surjective _ (map_surjective _ residue_surjective), ← RingHom.ker_eq_comap_bot, ker_map, ker_residue, hπ, Ideal.map_span, Set.image_singleton]
  exact Ideal.ext fun f => forall_congr' fun l => exists_congr fun k => by rw [← e, Ideal.mem_comap, map_mul, map_pow, map_X]
theorem linearForm_eq_zero_of_mem_saturation (fb : FieldExtensionLaws) (h : ∀ l : Fin N → O, IsSaturated2 (J ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i) {k : Type} [Field k] (φ : O →+* k) (z : φ π = 0)
    (f : Poly2 N k) (hf : f ∈ hom_isSaturated (J.map (map φ))) (h1 : f.IsHomogeneous 1) : f = 0 := by
  let ψ : ResidueField O →+* k := Ideal.Quotient.lift _ φ fun a m => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (hπ.le m)
    rw [map_mul, z, zero_mul]
  let _ := ψ.toAlgebra
  rw [show φ = (algebraMap (ResidueField O) k).comp (residue O) from rfl, ← W.ChartIdealSaturation.map_map_comp3, (fb N _ k _).2.1] at hf
  refine MvPolynomial.ext _ _ fun α => (Module.forall_dual_apply_eq_zero_iff (ResidueField O) _).1 fun p => ?_
  obtain ⟨g, g1, g2⟩ := (fb N _ k (hom_isSaturated (J.map (map (residue O))))).2.2 Unit Unit (fun _ _ => 1) (fun _ => f) p fun _ => by simpa using hf
  have hHomog : g () ∈ homogeneousSubmodule (Fin N) (ResidueField O) 1 := fun β n => h1 fun e => n (by rw [g1, e, map_zero])
  rw [homogeneousSubmodule_one_eq_span_X] at hHomog
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hHomog
  obtain ⟨l, rfl⟩ := (residue_surjective (R := O)).comp_left c
  have d := h l ((comap_saturation_residue hπ J).le (Ideal.mem_comap.2 (by simpa [← e, smul_eq_C_mul] using g2 ())))
  rw [← g1 (), e.symm.trans (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ((residue_eq_zero_iff _).2 (hπ.ge (Ideal.mem_span_singleton.2 (d i)))) _)]
  rfl
end ProjectiveVarieties2.F.SpecialFiberLinearForms
