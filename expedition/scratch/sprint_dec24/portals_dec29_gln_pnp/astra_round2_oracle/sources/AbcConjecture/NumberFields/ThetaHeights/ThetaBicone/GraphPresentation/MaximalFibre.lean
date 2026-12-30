module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPresentation
import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.GraphPresentation.MinimalPolynomialMaximalDegree
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

section Separable

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem exists_bezout [IsIntegrallyClosed R] [CharZero (FractionRing R)]
    {F : Polynomial R} (hmon : F.Monic) (hirr : Irreducible F) :
    ∃ D : R, D ≠ 0 ∧ ∃ U V : Polynomial R,
      U * F + V * Polynomial.derivative F = Polynomial.C D := by
  have hsep : (F.map (algebraMap R (FractionRing R))).Separable :=
    ((hmon.irreducible_iff_irreducible_map_fraction_map).1 hirr).separable
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨b, hb, hbu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b', hb', hbv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  refine ⟨b * b', mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hb'),
    Polynomial.C b' * IsLocalization.integerNormalization (nonZeroDivisors R) u,
    Polynomial.C b * IsLocalization.integerNormalization (nonZeroDivisors R) v, ?_⟩
  apply Polynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))
  rw [← algebraMap_smul (FractionRing R) b u, Polynomial.smul_eq_C_mul] at hbu
  rw [← algebraMap_smul (FractionRing R) b' v, Polynomial.smul_eq_C_mul] at hbv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hbu, hbv, map_mul]
  rw [Polynomial.derivative_map] at huv
  linear_combination (Polynomial.C (algebraMap R (FractionRing R) b) *
    Polynomial.C (algebraMap R (FractionRing R) b')) * huv

private theorem separable_map_of_bezout {d : ℕ} {F U V : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (h : U * F + V * Polynomial.derivative F = Polynomial.C D)
    {s : Fin d → ℂ} (hs : eval s D ≠ 0) : (F.map (MvPolynomial.eval s)).Separable := by
  have e := congrArg (Polynomial.map (MvPolynomial.eval s)) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at e
  refine ⟨Polynomial.C (eval s D)⁻¹ * U.map (MvPolynomial.eval s),
    Polynomial.C (eval s D)⁻¹ * V.map (MvPolynomial.eval s), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, e, ← Polynomial.C_mul, inv_mul_cancel₀ hs,
    Polynomial.C_1]

end Separable

section Points

variable {ι : Type} {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}

private def pointEval {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) : MvPolynomial ι ℂ ⧸ P →+* ℂ :=
  Ideal.Quotient.lift P (eval x) fun p hp => by
    exact hx p hp

private theorem pointEval_mk {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (p : MvPolynomial ι ℂ) :
    pointEval hx (Ideal.Quotient.mk P p) = eval x p :=
  Ideal.Quotient.lift_mk _ _ _

variable [Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
  {coord : Fin d → MvPolynomial ι ℂ}

private theorem pointEval_comp_algebraMap
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) :
    (pointEval hx).comp (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)) =
      eval fun j => eval x (coord j) :=
  MvPolynomial.ringHom_ext (fun a => by simp [hC, pointEval_mk])
    (fun j => by simp [hX, pointEval_mk])

private theorem pointEval_aeval
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (a : MvPolynomial ι ℂ ⧸ P) :
    pointEval hx (Polynomial.aeval a E) =
      evalPair E (fun j => eval x (coord j)) (pointEval hx a) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, pointEval_comp_algebraMap hC hX hx, evalPair,
    Polynomial.eval_map]

private theorem exists_point_of_minpoly_root [Finite ι] [P.IsPrime]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (q : MvPolynomial ι ℂ) {s : Fin d → ℂ} {z : ℂ}
    (hz : evalPair (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)) s z = 0) :
    ∃ x ∈ zeroLocus ℂ P, (fun j => eval x (coord j)) = s ∧ eval x q = z := by
  classical
  have hint : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q) :=
    Algebra.IsIntegral.isIntegral _
  let : SMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toSMul
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let e := minpoly.equivAdjoin hint
  have hz' : Polynomial.eval₂ (eval s) z
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)) = 0 := by
    rw [← Polynomial.eval_map]; exact hz
  let φ := (AdjoinRoot.lift (eval s) z hz').comp e.symm.toRingEquiv.toRingHom
  have hφR : ∀ r, φ (algebraMap _ _ r) = eval s r := by
    intro r
    simp [φ, AdjoinRoot.algebraMap_eq]
  have hφa : φ ⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ = z := by
    have : e.symm ⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ =
        AdjoinRoot.root _ := by
      rw [AlgEquiv.symm_apply_eq]
      simp [e, AdjoinRoot.Minpoly.toAdjoin]
    simp [φ, this]
  have hsurj : Function.Surjective φ := fun c => ⟨algebraMap _ _ (C c), by rw [hφR, eval_C]⟩
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
  have : Algebra.IsIntegral (Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q})
      (MvPolynomial ι ℂ ⧸ P) := Algebra.IsIntegral.tower_top (MvPolynomial (Fin d) ℂ)
  obtain ⟨Q, hQ, hQS⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := MvPolynomial ι ℂ ⧸ P) (RingHom.ker φ) (by
      intro u hu
      rw [RingHom.mem_ker] at hu ⊢
      have : u = 0 := Subtype.ext hu
      simp [this])
  have hQ' : (Q.comap (Ideal.Quotient.mk P)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hQ'
  have key : ∀ f : MvPolynomial ι ℂ, Ideal.Quotient.mk P f ∈ Q ↔ eval x f = 0 := by
    intro f
    change f ∈ Q.comap (Ideal.Quotient.mk P) ↔ _
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    rfl
  have memS : ∀ u, φ u = 0 → (u : MvPolynomial ι ℂ ⧸ P) ∈ Q := by
    intro u hu
    have : u ∈ Q.under _ := by rw [hQS]; exact hu
    exact this
  refine ⟨x, fun f hf => ?_, funext fun j => ?_, ?_⟩
  · exact (key f).mp (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]; exact Q.zero_mem)
  · have h := memS (algebraMap _ _ (X j - C (s j))) (by rw [hφR]; simp)
    have e2 : ((algebraMap (MvPolynomial (Fin d) ℂ)
        (Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) (X j - C (s j)) :
          Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) :
            MvPolynomial ι ℂ ⧸ P) = Ideal.Quotient.mk P (coord j - C (s j)) := by
      rw [Subalgebra.coe_algebraMap, map_sub, map_sub, hX, hC]
    rw [e2, key, map_sub, eval_C, sub_eq_zero] at h
    exact h
  · have h := memS (⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ -
      algebraMap _ _ (C z)) (by rw [map_sub, hφa, hφR, eval_C, sub_self])
    have e2 : ((⟨Ideal.Quotient.mk P q, Algebra.self_mem_adjoin_singleton _ _⟩ -
        algebraMap (MvPolynomial (Fin d) ℂ)
          (Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) (C z) :
          Algebra.adjoin (MvPolynomial (Fin d) ℂ) {Ideal.Quotient.mk P q}) :
            MvPolynomial ι ℂ ⧸ P) = Ideal.Quotient.mk P (q - C z) := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, hC, map_sub]
    rw [e2, key, map_sub, eval_C, sub_eq_zero] at h
    exact h


private theorem adjoin_range_mk_X_eq_top
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a)) :
    Algebra.adjoin (MvPolynomial (Fin d) ℂ)
      (Set.range fun i => Ideal.Quotient.mk P (X i : MvPolynomial ι ℂ)) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction q using MvPolynomial.induction_on with
  | C c => rw [← hC]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem isIntegral_of_isFiniteCoord [Finite ι] [P.IsPrime]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (hfin : IsFiniteCoord P coord) :
    Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := by
  have hφ : algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) =
      (Ideal.Quotient.mk P).comp (aeval coord).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [hC]) (fun j => by simp [hX])
  have hrad : P.radical = P := (Ideal.IsPrime.isRadical ‹_›).radical
  have hgen : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ)
      (Ideal.Quotient.mk P (X i : MvPolynomial ι ℂ)) := by
    intro i
    obtain ⟨E, hE, hEz⟩ := hfin.2 i
    refine ⟨E, hE, ?_⟩
    rw [hφ, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem,
      ← hrad,
      ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    have hx' := hEz x hx
    rw [evalPair, Polynomial.eval_map] at hx'
    change eval x _ = 0
    rw [Polynomial.hom_eval₂, eval_X]
    convert hx' using 2
    exact MvPolynomial.ringHom_ext (fun a => by simp) (fun j => by simp)
  rw [← integralClosure_eq_top_iff, eq_top_iff, ← adjoin_range_mk_X_eq_top hC]
  exact Algebra.adjoin_le (Set.range_subset_iff.mpr hgen)

private theorem finiteType_of_algebraMap_C [Finite ι]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a)) :
    Algebra.FiniteType (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
  ⟨⟨(Set.finite_range fun i => Ideal.Quotient.mk P (X i : MvPolynomial ι ℂ)).toFinset, by
    rw [Set.Finite.coe_toFinset]; exact adjoin_range_mk_X_eq_top hC⟩⟩



private theorem evalPair_minpoly_eq_zero
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (q : MvPolynomial ι ℂ) {s : Fin d → ℂ} {x : ι → ℂ} (hx : x ∈ coordFibre P coord s) :
    evalPair (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)) s (eval x q) = 0 := by
  have e := pointEval_aeval hC hX hx.1 (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q))
    (Ideal.Quotient.mk P q)
  rw [minpoly.aeval, map_zero, pointEval_mk] at e
  have hs : (fun j => eval x (coord j)) = s := funext hx.2
  rw [hs] at e
  exact e.symm

private theorem ncard_coordFibre_le
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (q : MvPolynomial ι ℂ) (s : Fin d → ℂ)
    (hinj : Set.InjOn (fun x => eval x q) (coordFibre P coord s)) :
    (coordFibre P coord s).ncard ≤
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).natDegree := by
  classical
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P q)
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)
  have hmon : (F.map (eval s)).Monic := (minpoly.monic hint).map _
  have hsub : (fun x => eval x q) '' coordFibre P coord s ⊆
      ((F.map (eval s)).roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero,
      Polynomial.IsRoot.def]
    exact evalPair_minpoly_eq_zero hC hX q hx
  calc (coordFibre P coord s).ncard = ((fun x => eval x q) '' coordFibre P coord s).ncard :=
        hinj.ncard_image.symm
    _ ≤ ((F.map (eval s)).roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (F.map (eval s)).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (F.map (eval s)).roots := Multiset.toFinset_card_le _
    _ ≤ (F.map (eval s)).natDegree := Polynomial.card_roots' _
    _ = F.natDegree := (minpoly.monic hint).natDegree_map _

private theorem separable_of_natDegree_le_ncard
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (q : MvPolynomial ι ℂ) (s : Fin d → ℂ)
    (hinj : Set.InjOn (fun x => eval x q) (coordFibre P coord s))
    (hle : (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).natDegree ≤
      (coordFibre P coord s).ncard) :
    ((minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).map (eval s)).Separable := by
  classical
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P q)
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)
  have hmon : (F.map (eval s)).Monic := (minpoly.monic hint).map _
  have hsplit : (F.map (eval s)).Splits := IsAlgClosed.splits _
  have hsub : (fun x => eval x q) '' coordFibre P coord s ⊆
      ((F.map (eval s)).roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero,
      Polynomial.IsRoot.def]
    exact evalPair_minpoly_eq_zero hC hX q hx
  rw [← Polynomial.nodup_roots_iff_of_splits hmon.ne_zero hsplit,
    ← Multiset.toFinset_card_eq_card_iff_nodup]
  refine le_antisymm (Multiset.toFinset_card_le _) ?_
  rw [← hsplit.natDegree_eq_card_roots, (minpoly.monic hint).natDegree_map]
  calc F.natDegree ≤ (coordFibre P coord s).ncard := hle
    _ = ((fun x => eval x q) '' coordFibre P coord s).ncard := hinj.ncard_image.symm
    _ ≤ ((F.map (eval s)).roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (F.map (eval s)).roots.toFinset.card := Set.ncard_coe_finset _

private theorem natDegree_le_ncard_coordFibre [Finite ι] [P.IsPrime]
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)))
    [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
    (exists_place_above₆ : ∀ s, (coordFibre P coord s).Finite) (q : MvPolynomial ι ℂ) {s : Fin d → ℂ}
    (hs : ((minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).map (eval s)).Separable) :
    (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)).natDegree ≤
      (coordFibre P coord s).ncard := by
  classical
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P q)
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q)
  have hmon : (F.map (eval s)).Monic := (minpoly.monic hint).map _
  have hsplit : (F.map (eval s)).Splits := IsAlgClosed.splits _
  have hsub : ((F.map (eval s)).roots.toFinset : Set ℂ) ⊆
      (fun x => eval x q) '' coordFibre P coord s := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero,
      Polynomial.IsRoot.def] at hz
    obtain ⟨x, hx, hxs, hxz⟩ := exists_point_of_minpoly_root hC hX hinj q (s := s) (z := z) hz
    exact ⟨x, ⟨hx, fun j => congrFun hxs j⟩, hxz⟩
  calc F.natDegree = (F.map (eval s)).natDegree := ((minpoly.monic hint).natDegree_map _).symm
    _ = Multiset.card (F.map (eval s)).roots := hsplit.natDegree_eq_card_roots
    _ = (F.map (eval s)).roots.toFinset.card :=
        (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs)).symm
    _ = ((F.map (eval s)).roots.toFinset : Set ℂ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ ((fun x => eval x q) '' coordFibre P coord s).ncard :=
        Set.ncard_le_ncard hsub ((exists_place_above₆ s).image _)
    _ ≤ (coordFibre P coord s).ncard := Set.ncard_image_le (exists_place_above₆ s)





end Points


private theorem coordFibre_finite {ι : Type} [Finite ι] {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}
    {coord : Fin d → MvPolynomial ι ℂ} (hfin : IsFiniteCoord P coord) (s : Fin d → ℂ) :
    (coordFibre P coord s).Finite := by
  choose E hE hEz using hfin.2
  refine (Set.Finite.pi (t := fun i => {y : ℂ | ((E i).map (eval s)).IsRoot y}) fun i =>
    Polynomial.finite_setOfPred_isRoot ((hE i).map (eval s)).ne_zero).subset ?_
  rintro x ⟨hx, hxs⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_true_left]
  intro i
  have h := hEz i x hx
  rwa [show (fun j => eval x (coord j)) = s from funext hxs] at h

private theorem frequently_eval_ne_zero {d : ℕ} {D : MvPolynomial (Fin d) ℂ} (hD : D ≠ 0)
    (s₀ : Fin d → ℂ) : ∃ᶠ s in nhds s₀, eval s D ≠ 0 := by
  by_contra h
  rw [Filter.not_frequently] at h
  simp only [ne_eq, not_not] at h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine hD (MvPolynomial.funext_set (fun i => Metric.ball (s₀ i) ε)
    (fun i => infinite_of_mem_nhds (s₀ i) (Metric.ball_mem_nhds _ hε)) fun x hx => ?_)
  rw [map_zero]
  exact hball x (by rw [ball_pi _ hε]; exact hx)

private theorem eval_resultant_ne_zero {d : ℕ} {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ}
    (hs : (F.map (eval s)).Separable) :
    eval s (F.resultant (Polynomial.derivative F) F.natDegree (F.natDegree - 1)) ≠ 0 := by
  have hdeg : (F.map (eval s)).natDegree = F.natDegree := hF.natDegree_map _
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← hdeg,
    ← Polynomial.natDegree_derivative, Ne, Polynomial.resultant_eq_zero_iff]
  rintro ⟨-, h⟩
  exact h hs



section EvalPair

variable {d : ℕ} {s : Fin d → ℂ} {y : ℂ}

private theorem evalPair_mul (E G : Polynomial (MvPolynomial (Fin d) ℂ)) :
    evalPair (E * G) s y = evalPair E s y * evalPair G s y := by
  simp [evalPair]

private theorem evalPair_C (r : MvPolynomial (Fin d) ℂ) :
    evalPair (Polynomial.C r) s y = eval s r := by
  simp [evalPair]

end EvalPair

public theorem presentationAtMaximalFibre_holds : PresentationAtMaximalFibre := by
  intro ι _ P hP h d coord sep p hfin hp hh hsep hmax
  classical
  have : P.IsPrime := hP
  let g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial ι ℂ ⧸ P :=
    (Ideal.Quotient.mkₐ ℂ P).comp (aeval coord)
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := g.toRingHom.toAlgebra
  let : SMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toSMul
  let : Module (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toModule
  have hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a) := fun a => by
    change g (C a) = _
    rw [← MvPolynomial.algebraMap_eq, g.commutes, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
  have hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j) := fun j => by simp [g, RingHom.algebraMap_toAlgebra]
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    exact hfin.1 r hr0 (Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa [g, RingHom.algebraMap_toAlgebra] using hr))
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    isIntegral_of_isFiniteCoord hC hX hfin
  have : Algebra.FiniteType (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    finiteType_of_algebraMap_C hC
  have : CharZero (FractionRing (MvPolynomial (Fin d) ℂ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have hev : ∀ {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (r : MvPolynomial (Fin d) ℂ),
      pointEval hx (algebraMap _ _ r) = eval (fun j => eval x (coord j)) r := fun hx r =>
    RingHom.congr_fun (pointEval_comp_algebraMap hC hX hx) r
  have exists_place_above₆ : ∀ s, (coordFibre P coord s).Finite := coordFibre_finite hfin
  obtain ⟨θ, hθ⟩ := exists_minpoly_natDegree_max (d := d) (A := MvPolynomial ι ℂ ⧸ P)
  obtain ⟨qθ, rfl⟩ := Ideal.Quotient.mk_surjective θ
  have hintθ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P qθ)
  obtain ⟨D0, hD0, U, V, hUV⟩ :=
    exists_bezout (minpoly.monic hintθ) (minpoly.irreducible hintθ)
  obtain ⟨s, hs1, hs2⟩ :=
    ((frequently_eval_ne_zero hD0 (fun j => eval p (coord j))).and_eventually hmax).exists
  have h1 := natDegree_le_ncard_coordFibre hC hX hinj exists_place_above₆ qθ (separable_map_of_bezout hUV hs1)
  have hNm := ncard_coordFibre_le hC hX sep (fun j => eval p (coord j)) hsep
  have hmaxdeg : ∀ a : MvPolynomial ι ℂ ⧸ P, (minpoly (MvPolynomial (Fin d) ℂ) a).natDegree ≤
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)).natDegree :=
    fun a => ((hθ a).trans h1).trans (hs2.trans hNm)
  have hFsep := separable_of_natDegree_le_ncard hC hX sep (fun j => eval p (coord j)) hsep
    (((hθ _).trans h1).trans hs2)
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P sep)
  have hmon := minpoly.monic hint
  have hpos := minpoly.natDegree_pos hint
  choose G hG using exists_derivative_minpoly_mul_eq_aeval (Ideal.Quotient.mk P sep) hmaxdeg
  obtain ⟨pp, qq, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep))
    (Polynomial.derivative (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)))
    (m := (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)).natDegree)
    (n := (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)).natDegree - 1) le_rfl
    (Polynomial.natDegree_derivative_le _) (Or.inl hpos.ne')
  set F := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep) with hF
  set Res := F.resultant (Polynomial.derivative F) F.natDegree (F.natDegree - 1) with hRes
  have hConductorRestrictionFormula : algebraMap _ (MvPolynomial ι ℂ ⧸ P) Res =
      Polynomial.aeval (Ideal.Quotient.mk P sep) qq *
        Polynomial.aeval (Ideal.Quotient.mk P sep) (Polynomial.derivative F) := by
    have e := congrArg (Polynomial.aeval (Ideal.Quotient.mk P sep)) hpq
    rw [map_add, map_mul, map_mul, hF, minpoly.aeval, zero_mul, zero_add,
      Polynomial.aeval_C] at e
    rw [← e, mul_comm]
  have hnum : ∀ i, algebraMap _ (MvPolynomial ι ℂ ⧸ P) Res * Ideal.Quotient.mk P (X i) =
      Polynomial.aeval (Ideal.Quotient.mk P sep) (qq * G (Ideal.Quotient.mk P (X i))) := by
    intro i
    rw [hConductorRestrictionFormula, mul_assoc, hG, map_mul]
  set Fh := minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P h) with hFh
  have hch : algebraMap _ (MvPolynomial ι ℂ ⧸ P) (-Fh.coeff 0) =
      Ideal.Quotient.mk P h * Polynomial.aeval (Ideal.Quotient.mk P h) Fh.divX := by
    have e := congrArg (Polynomial.aeval (Ideal.Quotient.mk P h)) (Polynomial.X_mul_divX_add Fh)
    rw [hFh, minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
    rw [map_neg]
    linear_combination -e
  have hc0 : eval (fun j => eval p (coord j)) (-Fh.coeff 0) ≠ 0 := by
    intro h0
    have hroot : evalPair Fh (fun j => eval p (coord j)) 0 = 0 := by
      rw [map_neg, neg_eq_zero] at h0
      rw [evalPair, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, h0]
    obtain ⟨x, hx, hxt, hx0⟩ := exists_point_of_minpoly_root hC hX hinj h hroot
    exact hh x ⟨hx, fun j => congrFun hxt j⟩ hx0
  have hR0 : eval (fun j => eval p (coord j)) Res ≠ 0 := eval_resultant_ne_zero hmon hFsep
  refine ⟨⟨coord, sep, F, Res * -Fh.coeff 0,
    fun i => qq * G (Ideal.Quotient.mk P (X i)) * Polynomial.C (-Fh.coeff 0)⟩, rfl, rfl,
    ⟨hmon, minpoly.irreducible hint, ?_, hfin.1, hfin.2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    change Res * -Fh.coeff 0 = 0 at h0
    have e := congrArg (eval (fun j => eval p (coord j))) h0
    rw [map_mul, RingHom.map_zero] at e
    exact mul_ne_zero hR0 hc0 e
  · intro x hx
    have e := pointEval_aeval hC hX hx F (Ideal.Quotient.mk P sep)
    rw [hF, minpoly.aeval, map_zero, pointEval_mk] at e
    exact e.symm
  · intro x hx hs
    change eval (fun j => eval x (coord j)) (Res * -Fh.coeff 0) ≠ 0 at hs
    refine ⟨fun h0 => hs ?_, fun i => ?_⟩
    · have e := congrArg (pointEval hx) hch
      rw [hev hx, map_mul, pointEval_mk, h0, zero_mul] at e
      rw [map_mul, e, mul_zero]
    · change eval (fun j => eval x (coord j)) (Res * -Fh.coeff 0) * x i =
        evalPair (qq * G (Ideal.Quotient.mk P (X i)) * Polynomial.C (-Fh.coeff 0))
          (fun j => eval x (coord j)) (eval x sep)
      have e := congrArg (pointEval hx) (hnum i)
      rw [map_mul, hev hx, pointEval_mk, eval_X, pointEval_aeval hC hX hx, pointEval_mk] at e
      rw [evalPair_mul, evalPair_C, map_mul, ← e]
      ring
  · intro s y _ hy
    exact exists_point_of_minpoly_root hC hX hinj sep hy
  · intro s hs
    change eval s (Res * -Fh.coeff 0) ≠ 0 at hs
    rw [map_mul] at hs
    exact separable_map_of_bezout (U := pp) (V := qq) (by linear_combination hpq)
      (left_ne_zero_of_mul hs)
  · change eval (fun j => eval p (coord j)) (Res * -Fh.coeff 0) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hR0 hc0

end AbcNumberFields.ThetaHeights
