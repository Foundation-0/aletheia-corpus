/- Reading edition
Proves that existence of local rings of projective coordinate tuples implies existence of
charts maximizing the Jacobian valuation, via homogeneous fraction representations and
valuation bounds on Jacobian determinants of derivations.
-/

import P.Varieties.H.HeightIngredientInterfaces
import P.Varieties.D.DerivationVectorIntegrality
import P.Varieties.I.IntegralGeneratorsOfHomogeneousIdeals
import P.Varieties.D.DerivationsAndJacobianDeterminants
import P.Varieties.R.ReindexingAndGenericPointBounds
import P.Varieties.M.ModelIdealReductionAtUniformizer

set_option autoImplicit false
namespace ProjectiveVarieties2.G
open MvPolynomial hiding funext
open ProjectiveVarieties2.B.AuxInequalities DerivationHeights.Frame2.J ProjectiveVarieties2.GeneralTypeCase2
namespace NormNormalization
variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]
theorem norm2 (A : Subalgebra K R) [IsFractionRing A R] [IsIntegrallyClosed A] (O : ValuationSubring R) {q : R}
    (h : ∀ W : ValuationSubring R, (∀ w ∈ A, w ∈ W ∧ (O.valuation w = 1 → w⁻¹ ∈ W)) → q ∈ W) :
    ∃ a ∈ A, ∃ s ∈ A, O.valuation s = 1 ∧ q = a * s⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Submonoid A, ∀ s, s ∈ S ↔ O.valuation (s : R) = 1 :=
    ⟨{ carrier := {s | O.valuation (s : R) = 1}
       mul_mem' := fun {a b} p r => (map_mul O.valuation (a : R) b).trans (by rw [p, r, mul_one])
       one_mem' := map_one O.valuation }, fun _ => Iff.rfl⟩
  have le : S ≤ nonZeroDivisors A := fun s m =>
    mem_nonZeroDivisors_of_ne_zero fun z => (valuation_eq_one_iff7.1 ((hS s).1 m)).1 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, s, m, e⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨W, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h W fun w e => ⟨a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : A)), fun u => a ⟨1, ⟨w, e⟩, (hS _).2 u, (one_mul _).symm⟩⟩)
  exact ⟨a, a.2, s, s.2, (hS s).1 m, e⟩
theorem eval2_smul_of_isHomogeneous2 {x : Fin N → R} (l : Fin N) {f : Poly2 N K} {k : ℕ} (h : f.IsHomogeneous k) :
    eval₂ (algebraMap K R) (fun j => x j / x l) f = aeval x f / x l ^ k := by
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _, JacobianTools.eval2_smul_of_isHomogeneous2 _ h, inv_pow, div_eq_inv_mul, aeval_def]
theorem rep {x : Fin N → R} {O : ValuationSubring R} {l : Fin N} (x0 : x l ≠ 0) (m : ∀ j, x j / x l ∈ O) {a : R} (h : a ∈ Local2 K x O) :
    ∃ f g : Poly2 N K, O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) g) = 1 ∧
      a = eval₂ (algebraMap K R) (fun j => x j / x l) f / eval₂ (algebraMap K R) (fun j => x j / x l) g := by
  obtain ⟨f, g, k, l', hf, hg, hLDeg, m', u, rfl⟩ := h
  refine ⟨f, g, ?_, by rw [eval2_smul_of_isHomogeneous2 l hf, eval2_smul_of_isHomogeneous2 l hg, div_div_div_cancel_right₀ (pow_ne_zero k x0)]⟩
  have v : O.valuation (x l' / x l) = 1 := valuation_eq_one_iff7.2 ⟨div_ne_zero hLDeg x0, m l', by rw [inv_div]; exact m' l⟩
  rw [eval2_smul_of_isHomogeneous2 l hg, ← div_mul_div_cancel₀ (pow_ne_zero k hLDeg), map_mul, u, ← div_pow, map_pow, v, one_pow, one_mul]
theorem valuation_jacobian_le_coordinate {c : ℕ} {J : Type} {G : J → Poly2 N K} {z : Fin N → R} {l : Fin N} {S : Fin n → Fin N} {ι : Fin c → J} {κ : Fin c → Fin N}
    (D : Fin n → Derivation K R R) (hZOne : z l = 1) (hEvalGZero : ∀ j, eval₂ (algebraMap K R) z (G j) = 0)
    (r : ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) (V : ValuationSubring R) (hV : ∀ t, algebraMap K R t ∈ V) (hMemV2 : ∀ j, z j ∈ V)
    (δ : V.valuation (eval₂ (algebraMap K R) z (jacobianMinor G ι κ)) = 1) (u : Fin n → R) (hu : ∀ i, ∃ f g : Poly2 N K,
      V.valuation (eval₂ (algebraMap K R) z g) = 1 ∧ u i = eval₂ (algebraMap K R) z f / eval₂ (algebraMap K R) z g) :
    V.valuation (map_log_jacobian_det D u) ≤ V.valuation (map_log_jacobian_det D fun k => z (S k)) := bound D fun i => by
  have k := derivative_vector_mem_of_unit_jacobian D (algebraMap K R) hV (fun t b => (D b).map_algebraMap _) hMemV2 (fun i => G (ι i)) κ (fun i => hEvalGZero _) δ
    (M := Submodule.span V (Set.range fun k => derivVector2 D (z (S k)))) fun j h => by
      by_cases e : j = l
      · rw [e, hZOne, show derivVector2 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
        exact zero_mem _
      · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
        exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨f, g, b, e⟩ := hu i
  have m : ∀ f : Poly2 N K, eval₂ (algebraMap K R) z f ∈ V := fun f => eval₂_mem (fun _ _ => hV _) hMemV2
  rw [e]
  exact derivVector_div_mem D (a := ⟨_, m f⟩) (b := ⟨_, m g⟩) (valuation_eq_one_iff7.1 b).2.2 (k f) (k g)
theorem taggedIndex_const_one_transfer {D : Fin n → Derivation K R R} {m : ℕ} {g : R} (h : GT.Regular2 D m g) : UniformBounds2.TaggedIndex D m (fun _ => 1) g := fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
  rw [e, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _
end NormNormalization
open NormNormalization in
theorem chart_exists_of_local_ring : GeometricInputs → LocalRingExists → ChartExists := by
  intro o hLocalRingExists N n K R _ _ _ _ x y D O ⟨d, I, scaleChain, cut, thetaProducts⟩ homogeneousCoefficients_comp_equiv hO
  have m₀ : importedIsModel n d 0 0 I := ⟨cut, scaleChain.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (scaleChain.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨q, G, hG⟩ := B.IntegralGenerators.weightedColumnBlocks I d
  have g1 := fun j => (hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨gens, -, ⟨hd, sc', e, γ, can⟩, -⟩ := B.IntegralGenerators.generators_saturate_and_stay_prime o.toGeometricHypotheses.toImportedFoundations.toDirectionsIncluded.toFormLaws.toEquationLaws o.saturation6 m₀ g1 fun f p => B.IntegralGenerators.mem_gen_of_mem_span ((hG f).2 p)
  have nN : n + 1 ≤ N := ((o.additionLawsExistIff N n K _).2 scaleChain).2.2 inferInstance
  have hXNeZero : x ≠ 0 := fun z => (ProjectiveVarieties2.W.ModelReduction.isPrime_saturated_of_isModel o.sat m₀).2.2 ⟨0, by omega⟩
    ((thetaProducts.1 _ 1 (isHomogeneous_X K _)).2 ((aeval_X x _).trans (congrFun z _)))
  obtain ⟨B, hB, dom, ⟨l, x0, hX0Spec⟩, h4⟩ := hLocalRingExists N K R x O hXNeZero hO
  have hAux := (h4 l x0).1 hX0Spec
  have hMemLocalIff : ∀ a, a ∈ Local2 K x O ↔ a ∈ B := fun a => by rw [← hB]; rfl
  have hEvalZero : ∀ j, aeval x (G j) = 0 := fun j => (thetaProducts.1 _ _ (hd j)).1 (g1 j).1
  have hZOne : (fun j => x j / x l) l = 1 := div_self x0
  have hEvalGZero : ∀ j, eval₂ (algebraMap K R) (fun j => x j / x l) (G j) = 0 := fun j => by rw [eval2_smul_of_isHomogeneous2 l (hd j), hEvalZero, zero_div]
  obtain ⟨S, ι, κ, hSelect, r⟩ : ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N),
      O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (jacobianMinor G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
    obtain ⟨φ, w, -, b, e⟩ := exists_restriction_to_valuationSubring (algebraMap K R) hO hX0Spec
    obtain ⟨S, ι, κ, -, u, r⟩ := o.patchData N n 0 0 _ d K O _ φ G _ l w hd can (Subtype.ext ((b l).trans hZOne)) fun j => Subtype.ext ((e _).trans (hEvalGZero j))
    exact ⟨S, ι, κ, (congrArg O.valuation (e _)).symm.trans ((O.valuation_eq_one_iff _).1 u), r⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := JacobianTools.rescaleUnit (top_le_iff.1 (thetaProducts.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ x0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have hSmooth : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.directionsData N _ d K R _ G x l hd sc'
    ⟨hXNeZero, fun f k h => (SetLike.ext_iff.1 gens f).trans (thetaProducts.1 f k h)⟩ x0
  have hLocalSmooth := o.baseData4 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have hMemAdjoinIff : ∀ w, w ∈ Algebra.adjoin K (Set.range fun j => x j / x l) ↔ ∃ f : Poly2 N K, eval₂ (algebraMap K R) (fun j => x j / x l) f = w :=
    fun w => by rw [Algebra.adjoin_range_eq_range_aeval]; rfl
  have AB : Algebra.adjoin K (Set.range fun j => x j / x l) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 hAux)
  have hMemLocal : ∀ a : R, (∀ O' : ValuationSubring R, Local2 K x O ⊆ O' → a ∈ O') → a ∈ Local2 K x O := fun a h => by
    obtain ⟨a, hAMem, s, ms, u, rfl⟩ := NormNormalization.norm2 (Algebra.adjoin K (Set.range fun j => x j / x l)) O fun W hW => h W fun w m => by
      obtain ⟨f, g, u, rfl⟩ := rep x0 hX0Spec m
      rw [div_eq_mul_inv]
      exact mul_mem (hW _ ((hMemAdjoinIff _).2 ⟨f, rfl⟩)).1 ((hW _ ((hMemAdjoinIff _).2 ⟨g, rfl⟩)).2 u)
    exact (hMemLocalIff _).2 (mul_mem (AB hAMem) ((dom s (AB ms)).2 u))
  have δ0 := (valuation_eq_one_iff7.1 hSelect).1
  have hJacNeZero : (map_log_jacobian_det D fun k => x (S k) / x l) ≠ 0 := fun b => by
    have h := valuation_jacobian_le_coordinate D hZOne hEvalGZero r ⊤ (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
      (valuation_eq_one_iff7.2 ⟨δ0, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) y fun i => by
        obtain ⟨a, b, hBNonzero, e⟩ := IsFractionRing.div_surjective (Algebra.adjoin K (Set.range fun j => x j / x l)) (y i)
        obtain ⟨f, hFSpec⟩ := (hMemAdjoinIff _).1 a.2
        obtain ⟨g, eg⟩ := (hMemAdjoinIff _).1 b.2
        refine ⟨f, g, valuation_eq_one_iff7.2 ⟨fun z => nonZeroDivisors.ne_zero hBNonzero (Subtype.ext (eg.symm.trans z)), ValuationSubring.mem_top _,
          ValuationSubring.mem_top _⟩, ?_⟩
        rw [hFSpec, eg]
        exact e.symm
    have hJacOne : map_log_jacobian_det D y = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (homogeneousCoefficients_comp_equiv.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
    rw [b, hJacOne, map_zero, map_one] at h
    exact not_lt.2 h zero_lt_one
  refine ⟨⟨fun k => x (S k) / x l, ⟨fun k => (hMemLocalIff _).2 (hAux _), hJacNeZero, fun u hu => valuation_jacobian_le_coordinate D hZOne hEvalGZero r O hO hX0Spec hSelect u fun i => rep x0 hX0Spec (hu i)⟩,
    fun M g hMemW => hMemLocal _ fun W hW => (valuation_le_pow_iff_div_mem hJacNeZero M).1 ?_⟩, hMemLocal⟩
  have hBSubW : ∀ a ∈ B, a ∈ W := fun a m => hW ((hMemLocalIff a).2 m)
  have hValAux2 := AB ((hMemAdjoinIff _).2 ⟨jacobianMinor G ι κ, rfl⟩)
  have hValOne : W.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (jacobianMinor G ι κ)) = 1 := valuation_eq_one_iff7.2 ⟨δ0, hBSubW _ hValAux2, hBSubW _ ((dom _ hValAux2).2 hSelect)⟩
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _] at hValOne
  have hFrames : UniformBounds2.TranscendenceBasisWithDualDerivations (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ GenericPointBounds.emptySumUnitProdFinEquiv n) := by
    have := GenericPointBounds.homogeneousCoefficients_comp_equiv (GenericPointBounds.emptySumUnitProdFinEquiv n) homogeneousCoefficients_comp_equiv
    rwa [show y ∘ GenericPointBounds.emptySumUnitProdFinEquiv n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  exact (o.baseExport N n d 0 M K K R _ Empty Unit (algebraMap K R) G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd
    (fun _ => ((o.gen N K _ G).1 R _ x).1.2 ⟨hXNeZero, hEvalZero⟩) (fun t => Subalgebra.algebraMap_mem _ _) (fun i => i.elim0)
    (top_le_iff.1 (thetaProducts.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) hFrames (GenericPointBounds.taggedIndex_const_one_transfer (GenericPointBounds.emptySumUnitProdFinEquiv n) (NormNormalization.taggedIndex_const_one_transfer hMemW)) W
    (fun a => hBSubW _ (B.algebraMap_mem a)) (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ)
    fun _ => ⟨r, x0, fun j => hBSubW _ (hAux j), hValOne⟩).trans_eq (congrArg (W.valuation · ^ M)
      (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
end ProjectiveVarieties2.G
