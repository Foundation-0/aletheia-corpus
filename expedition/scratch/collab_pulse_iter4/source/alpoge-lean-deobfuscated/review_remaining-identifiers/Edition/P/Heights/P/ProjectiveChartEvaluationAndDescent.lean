/- Reading edition
Evaluates sections on projective charts, proves coordinate compatibility on overlaps and
under Galois action, and identifies homogeneous polynomial nonvanishing loci as open
subsets.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.S.SchemePointSectionEvaluation
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.RepresentsEmbeddingCoordinates
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic Additive
open ArithmeticCore.AbelianHeights2 (AbelianVariety2)
open ArithmeticCore.AbelianHeights2.AbelianVariety2 (sectionValue2)
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
theorem section_value_eq_ev_of_mem (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue2 P U s = ev P h s := by
  unfold sectionValue2
  rw [dif_pos h, gamma_spec_iso_appLE_eq_ev]
theorem section_value_eq_zero_of_not_mem (h : ¬ ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue2 P U s = 0 := by
  unfold sectionValue2
  rw [dif_neg h]
theorem section_value_spec_map (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue2 (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (sectionValue2 P U s) := by
  rw [section_value_eq_ev_of_mem _ ((mem_map2 P ψ).2 h), section_value_eq_ev_of_mem _ h, eval_commutes_with_ring_hom P ψ h]
theorem section_value_ne_zero_iff_basic_open (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue2 P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  rw [section_value_eq_ev_of_mem P h]
  exact preimage_basic_open_iff_ev_ne_zero P h s
theorem exists_open_section_sum_ne_zero (π : Y ⟶ Spec (.of R')) {m n : ℕ} (σ : Fin m → Γ(Y, U)) (p : (Fin n → Fin m) → R') : ∃ O ≤ U, ∀ (R : Type) [Field R] (e : R' →+* R) (P : Spec (.of R) ⟶ Y),
    P ≫ π = Spec.map (CommRingCat.ofHom e) → ⊤ ≤ P ⁻¹ᵁ U → (∑ w, e (p w) * ∏ s, sectionValue2 P U (σ (w s)) ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ O) := by
  obtain ⟨κ, hκ⟩ := constantLift π U
  refine ⟨Y.basicOpen (∑ w, κ (p w) * ∏ s, σ (w s)), Y.basicOpen_le _, fun R _ e P w h => ?_⟩
  rw [← preimage_basic_open_iff_ev_ne_zero P h]
  simp only [map_sum, map_mul, map_prod, hκ R e P h w, section_value_eq_ev_of_mem P h]
end
variable {K : Ground2} {A : AbelianVariety2 K} {m : ℕ} (c : ImportedEmbedding A m) {R : Type} [Field R] {e : K →+* R}
def sectionValues (P : A.points2 e) (j : Fin m) : Fin m → R := fun i => sectionValue2 (toMul P).left _ (c.s j i)
theorem one2 {P : A.points2 e} {j : Fin m} (h : IsDefinedOn P (c.U j)) : sectionValues c P j j = 1 := by
  unfold sectionValues
  rw [c.self, section_value_eq_ev_of_mem _ h, map_one]
theorem exists_sectionValues_eq_smul {P : A.points2 e} {i j : Fin m} (h : IsDefinedOn P (c.U i)) (h' : IsDefinedOn P (c.U j)) : ∃ a : R, a ≠ 0 ∧ sectionValues c P j = a • sectionValues c P i :=
  ⟨sectionValues c P j i, left_ne_zero_of_mul_eq_one ((c.mul R e P i j j h h').symm.trans (one2 c h')), funext fun k => c.mul R e P i j k h h'⟩
theorem mem_chart_of_coordinate_ne_zero {P : A.points2 e} {i j : Fin m} (h : IsDefinedOn P (c.U j)) (n : sectionValues c P j i ≠ 0) : IsDefinedOn P (c.U i) :=
  mono (toMul P).left ((c.inf i j).ge.trans inf_le_right) ((section_value_ne_zero_iff_basic_open (toMul P).left h (c.s j i)).1 n)
theorem mem_up_iff2 (P : RationalPoints A) (U : A.toOver.left.Opens) : IsDefinedOn (A := A) (i := algebraMap K Q) (up A P) U ↔ IsDefinedOn P U := mem_map2 (toMul P).left (algebraMap K Q)
theorem coordinates_up_eq_algebra_map_comp {P : RationalPoints A} {j : Fin m} (h : IsDefinedOn P (c.U j)) : sectionValues (e := algebraMap K Q) c (up A P) j = algebraMap K Q ∘ sectionValues c P j :=
  funext fun i => section_value_spec_map (toMul P).left (algebraMap K Q) h (c.s j i)
theorem mem_galois_smul_iff (s : absoluteGaloisGroup K) (P : GeometricPoint2 A) (U : A.toOver.left.Opens) : IsDefinedOn (A := A) (i := algebraMap K Q) (s • P : GeometricPoint2 A) U ↔ IsDefinedOn (A := A) (i := algebraMap K Q) P U :=
  mem_map2 P.schemeHom (s.1 : Q →+* Q)
theorem chart_coordinates_galois_smul (s : absoluteGaloisGroup K) {P : GeometricPoint2 A} {j : Fin m} (h : IsDefinedOn (A := A) (i := algebraMap K Q) P (c.U j)) :
    sectionValues (e := algebraMap K Q) c (s • P : GeometricPoint2 A) j = s.1 ∘ sectionValues (e := algebraMap K Q) c P j :=
  funext fun i => section_value_spec_map P.schemeHom (s.1 : Q →+* Q) h (c.s j i)
theorem inj {P P' : A.points2 e} {i j : Fin m} (h : IsDefinedOn P (c.U i)) (h' : IsDefinedOn P' (c.U j)) {a : R} (q : sectionValues c P i = a • sectionValues c P' j) : P = P' := by
  have u := mem_chart_of_coordinate_ne_zero c h' (right_ne_zero_of_mul_eq_one ((congrFun q i).symm.trans (one2 c h)))
  obtain ⟨b, -, r⟩ := exists_sectionValues_eq_smul c u h'
  rw [r, smul_smul] at q
  have t := congrFun q i
  rw [Pi.smul_apply, one2 c h, one2 c u, smul_eq_mul, mul_one] at t
  rw [← t, one_smul] at q
  exact c.inj R e P P' i h u (congrFun q)
theorem tripleForm (j : Fin m) {n : ℕ} (p : (Fin n → Fin m) → K) : ∃ O ≤ c.U j, ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points2 e), IsDefinedOn P (c.U j) →
    (∑ w, e (p w) * ∏ s, sectionValues c P j (w s) ≠ 0 ↔ IsDefinedOn P O) := by
  obtain ⟨O, l, h⟩ := exists_open_section_sum_ne_zero A.toOver.hom (c.s j) p
  exact ⟨O, l, fun R _ e P => h R e (toMul P).left (Over.w (toMul P))⟩
end CanonicalHeights2.P.RepresentsEmbeddingCoordinates

open CanonicalHeights2.P.RepresentsEmbeddingCoordinates in
theorem CanonicalHeights2.P.projective_chart_result_of_embedding (he : CanonicalHeights2.HeightNormalization) : CanonicalHeights2.EmbeddingCoordinateProperties := by
  intro K _ A m c
  refine ⟨?_, fun P P' q => ?_, fun y hy => ?_⟩
  · choose j hj using fun P : GeometricPoint2 A => cast_val_of_dvd P.schemeHom c.cover
    exact ⟨fun P => sectionValues (e := algebraMap K Q) c P (j P), fun P => ⟨j P, hj P, rfl⟩⟩
  · obtain ⟨j, h⟩ : ∃ j, IsDefinedOn P (c.U j) := cast_val_of_dvd (Additive.toMul P).left c.cover
    have h' : IsDefinedOn P' (c.U j) := (mem_up_iff2 P' _).1 ((congrArg (fun Z : GeometricPoint2 A => IsDefinedOn (A := A) (i := algebraMap K Q) Z (c.U j)) q).mp ((mem_up_iff2 P _).2 h))
    have := (coordinates_up_eq_algebra_map_comp c h).symm.trans ((congrArg (fun Z : GeometricPoint2 A => sectionValues (e := algebraMap K Q) c Z j) q).trans (coordinates_up_eq_algebra_map_comp c h'))
    exact c.inj _ _ P P' j h h' fun i => (algebraMap K Q).injective (congrFun this i)
  replace hy : ∀ P : GeometricPoint2 A, ∃ j, IsDefinedOn (A := A) (i := algebraMap K Q) P (c.U j) ∧ y P = sectionValues (e := algebraMap K Q) c P j := hy
  choose j hNonzero40 hEq63 using hy
  refine ⟨fun P z => one_ne_zero ((RepresentsEmbeddingCoordinates.one2 c (hNonzero40 P)).symm.trans (congrFun ((hEq63 P).symm.trans z) _)), fun P P' ⟨a, _, q⟩ => ?_, fun s P => ?_, fun P => ?_,
    fun S hS P n p h => ?_⟩
  · exact inj c (hNonzero40 P) (hNonzero40 P') ((hEq63 P).symm.trans (q.trans (congrArg (a • ·) (hEq63 P'))))
  · obtain ⟨a, a0, q⟩ := exists_sectionValues_eq_smul c ((mem_galois_smul_iff s P _).2 (hNonzero40 P)) (hNonzero40 (s • P))
    exact ⟨a, a0, (hEq63 _).trans (q.trans (congrArg (a • ·) ((chart_coordinates_galois_smul c s (hNonzero40 P)).trans (congrArg (s.1 ∘ ·) (hEq63 P).symm))))⟩
  · have h := (mem_up_iff2 P _).1 (hNonzero40 (up A P))
    have e1 : y (up A P) = algebraMap K Q ∘ sectionValues c P (j (up A P)) := (hEq63 _).trans (coordinates_up_eq_algebra_map_comp c h)
    have e2 := sup2 (sectionValues c P) (j (up A P)) fun i => (em (IsDefinedOn P (c.U i))).elim (fun u => .inr (exists_sectionValues_eq_smul c h u))
      fun u => .inl (funext fun k => section_value_eq_zero_of_not_mem (Additive.toMul P).left u (c.s i k))
    rw [e1, he, ← e2]
    unfold ImportedEmbedding.logHeight3 sectionValues
    first | rfl | congr!
  · refine rounding_balance_identity (K := K) p _ fun φ => by_contra fun z => ?_
    rw [hEq63] at z
    obtain ⟨O, l, hO⟩ := tripleForm c (j P) fun w => φ (p w)
    obtain ⟨a, haMem, haRel⟩ := hS O (nonempty_of_top_le_preimage P.schemeHom ((hO Q (algebraMap K Q) P (hNonzero40 P)).1 z))
    have hMono : IsDefinedOn a (c.U (j P)) := mono (Additive.toMul a).left l haRel
    obtain ⟨t, t0, q⟩ := exists_sectionValues_eq_smul c ((mem_up_iff2 a _).2 hMono) (hNonzero40 (up A a))
    have e1 : y (up A a) = t • (algebraMap K Q ∘ sectionValues c a (j P)) := (hEq63 _).trans (q.trans (congrArg (t • ·) (coordinates_up_eq_algebra_map_comp c hMono)))
    have := h _ ⟨a, haMem, rfl⟩
    rw [e1] at this
    exact (hO K (RingHom.id K) a hMono).2 haRel (coordinateSubmodule p t0 this φ)
