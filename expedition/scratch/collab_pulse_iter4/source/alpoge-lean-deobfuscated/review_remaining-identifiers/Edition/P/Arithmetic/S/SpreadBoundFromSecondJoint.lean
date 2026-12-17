/- Reading edition
Proves the spread statement, using that the frame order at a place equals the second joint
value minus one when that value is nonzero, via a single-point divisor.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

private theorem canonical_order_of_unit_derivative (cl : FunctionFieldInputs) (hD : LocalDerivationBehavior) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (Y : Frame k F) (R : Place5 k F) {t : F} (ht : Y.D t = 1) (h : R.order3 t ≠ 0) : Y.K R = R.order3 t - 1 := by
  have hz := R.order_uniformizer cl.valNeZero
  obtain ⟨h0, hK⟩ := Y.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 R hz
  have := (((hD k F Y R _ hz).1 0 _ (goodApprox_zero_restrictScalars ((Y.D R.uniformizer5)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.order_one13 cl.existence3]) t h).2
  rw [hK, ← R.valuation_order_inv cl.existence3 h0, ← this]
  simp [ht]

open IntermediateField in
theorem spread_bound_holds : GenusOneAutomorphismStep := by
  intro cl hK hD k F _ _ _ hc X hg P Q hPQ
  have := hc.charZero3
  obtain ⟨E, hE⟩ : ∃ E : Divisor2 k F, E = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have deg : E.indexWeight = 2 := by rw [hE, degree_add3, degree_single7, degree_single7]; rfl
  have hEP : E P = 1 := by simp [hE, hPQ]
  have hEQ : E Q = 1 := by simp [hE, hPQ]
  have hEOther : ∀ R, R ≠ P → R ≠ Q → E R = 0 := fun R h h' => by simp [hE, h, h']
  have e0 : ∀ R, 0 ≤ E R := fun R => by
    simp only [hE, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨-, -, -, -, hex, hsum, -⟩ := (hK k F X).2 E
  obtain ⟨f, hf, hFNotConst, hFPole⟩ := hex (by rw [hg, deg]; norm_num) P
  replace hFPole : P.order3 f = -1 := by omega
  have low : ∀ R, -E R ≤ R.order3 f := fun R => (R.upperTail_iff_of_ne_zero hFNotConst).1 ((cl.spaceMono k F E f).1 hf R)
  have hFNotConst2 : ∀ c, f ≠ algebraMap k F c := fun c h => by
    have := cl.valZero k F P c (by rintro rfl; exact hFNotConst (by simpa using h))
    rw [← h] at this
    omega
  have hQVal : Q.order3 f = -1 := by
    by_contra h
    have h1 : (1 : F) ∈ riemannRochSpace2 k (Finsupp.single P 1 : Divisor2 k F) := (cl.spaceMono k F _ _).2 fun R => Or.inr (by
      rw [R.order_one13 cl.existence3, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have h2 : f ∈ riemannRochSpace2 k (Finsupp.single P 1 : Divisor2 k F) := (cl.spaceMono k F _ _).2 fun R => Or.inr (by
      have := low R
      by_cases hR : R = P
      · simp [hR, hFPole]
      · rw [Finsupp.single_eq_of_ne hR]
        by_cases hR' : R = Q
        · subst hR'
          omega
        · rwa [hEOther R hR hR'] at this)
    have h3 := cl.weightData k F (Finsupp.single P 1) (by rw [hg, degree_single7]; norm_num)
    rw [hg, degree_single7] at h3
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h1⟩ : riemannRochSpace2 k (Finsupp.single P 1 : Divisor2 k F))
      (by simp)).1 (by omega) ⟨f, h2⟩
    exact hFNotConst2 c (by rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm)
  obtain ⟨fin, hDegree⟩ := cl.poleDegree k F f hFNotConst2
  have two : finrank k⟮f⟯ F = 2 := by
    have mem : ∀ R, R.order3 f = -1 → R ∈ (principalDivisor k f).support := fun R h => by
      rw [Finsupp.mem_support_iff, principal_divisor_apply2 cl.finiteSupport2 hFNotConst]
      omega
    rw [Divisor2.poleDegree, Finsupp.sum, Finset.sum_eq_add_of_mem P Q (mem P hFPole) (mem Q hQVal) hPQ fun R _ h => by
      have := low R
      rw [hEOther R h.1 h.2] at this
      rw [principal_divisor_apply2 cl.finiteSupport2 hFNotConst]
      omega, principal_divisor_apply2 cl.finiteSupport2 hFNotConst, principal_divisor_apply2 cl.finiteSupport2 hFNotConst, hFPole, hQVal] at hDegree
    omega
  have : Algebra.IsQuadraticExtension k⟮f⟯ F := ⟨two⟩
  have := (cl.auxB2 k F k⟮f⟯ fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h ▸ mem_adjoin_simple_self k f)
    exact hFNotConst2 c hc.symm).1
  have : Nontrivial (F ≃ₐ[k⟮f⟯] F) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, two]
    norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : F ≃ₐ[k⟮f⟯] F)
  have σf : σ f = f := σ.commutes (AdjoinSimple.gen k f)
  have hSigmaFix : ∀ c, σ (algebraMap k F c) = algebraMap k F c := (σ.restrictScalars k).commutes
  have tr : ∀ (R : Place5 k F) g, (R.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ)).order3 (σ g) = R.order3 g := fun R g =>
    (cl.inertiaBase k F F (SemilinearFieldIso.ofAlgEquiv2 σ) R g).1
  have hQ : Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) = P := by
    by_contra h
    by_cases h' : Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) = Q
    · exact hσ ((cl.inertia k k⟮f⟯ F Q f⁻¹ (by rw [Q.valuation_order_inv cl.existence3 hFNotConst, hQVal]; rfl)).2 σ 1 h'
        (place_ext (by ext; rfl)) (by simp [σf]))
    · have h1 := low (Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ))
      have h2 := tr Q f
      rw [hEOther _ h h'] at h1
      rw [σf] at h2
      omega
  obtain ⟨D, hD1⟩ := cl.valMul2 k F f hFNotConst2
  let Y : Frame k F := ⟨f, D, hD1⟩
  have hOrderP := canonical_order_of_unit_derivative cl hD Y P hD1 (by omega)
  have hOrderQ := canonical_order_of_unit_derivative cl hD Y Q hD1 (by omega)
  have shift : ∀ c, f - algebraMap k F c ∈ riemannRochSpace2 k E := fun c => Submodule.sub_mem _ hf
    ((cl.spaceMono k F _ _).2 fun R => R.bounded_mono232 (by have := e0 R; omega) (R.ordGe_zero_algebraMap cl.valZero c))
  have key : ∀ R ∈ (Y.K.support.erase P).erase Q, Y.K R = 1 ∧ R.order3 (f - algebraMap k F (R.val f)) = 2 := by
    intro R hR
    simp only [Finset.mem_erase, Finsupp.mem_support_iff] at hR
    have h0 := low R
    rw [hEOther R hR.2.1 hR.1] at h0
    have h1 := (R.upperTail_iff_of_ne_zero (sub_ne_zero.2 (hFNotConst2 _))).1 (R.sub_val_upperTail_one cl (Or.inr h0))
    have h2 := canonical_order_of_unit_derivative cl hD Y R (t := f - algebraMap k F (R.val f)) (by simp [Y, hD1]) (by omega)
    have h3 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (hFNotConst2 _)) {R}
    rw [Finset.sum_singleton, hEOther R hR.2.1 hR.1] at h3
    omega
  refine ⟨σ.restrictScalars k, fun g => hQ ▸ tr Q g, (Y.K.support.erase P).erase Q, ?_, fun R hR g => ?_⟩
  · have h := cl.degreeAdd k F Y
    rw [hg, Divisor2.indexWeight, Finsupp.sum, ← Finset.add_sum_erase _ _ (a := P) (Finsupp.mem_support_iff.2 (by omega)),
      ← Finset.add_sum_erase _ _ (a := Q) (Finset.mem_erase.2 ⟨hPQ.symm, Finsupp.mem_support_iff.2 (by omega)⟩),
      Finset.sum_congr rfl fun R hR => (key R hR).1, Finset.sum_const, nsmul_one] at h
    omega
  · have : R.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) = R := by
      by_contra h
      have h1 := tr R (f - algebraMap k F (R.val f))
      have h2 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (hFNotConst2 _)) {R.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ), R}
      rw [map_sub, σf, hSigmaFix] at h1
      rw [Finset.sum_pair h, h1, (key R hR).2] at h2
      have := e0 R
      have := e0 (R.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ))
      omega
    have h := tr R g
    rwa [this] at h

end ArithmeticCore.ValuedFunctionFields.riemannRoch
