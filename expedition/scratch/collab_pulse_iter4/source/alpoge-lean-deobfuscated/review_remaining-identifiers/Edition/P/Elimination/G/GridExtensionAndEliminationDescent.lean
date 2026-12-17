/- Reading edition
Derives multidimensional grid vanishing from coefficient slices, establishes grid
extension, descends elimination from algebraic closures using coefficient functionals, and
obtains the certificate reduction.
-/

import P.Elimination.W.WittEliminationReductionFramework
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.CoordinateModels.W.WeightedWittEliminationIdeals
import P.Arithmetic.M.MassGapToSizeBoundedPolynomials

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem embed_witt_coord_injective {d n : ℕ} (l : Fin d) :
    Function.Injective (embedWittCoord (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have hjEq : j = j' := congrArg (fun v : CoordIndex (constantDepth d n) => v.1.2) h
  subst hjEq
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem slot_degree_retarget {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : WittMultiIndex (constantDepth 1 n)) :
    slotDegree p (mapDomain (embedWittCoord l) J) l' = if l' = l then slotDegree p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add J J' hIndexJ hJ' =>
    rw [mapDomain_add]
    simp only [slotDegree, map_add] at hIndexJ hJ' ⊢
    rw [hIndexJ, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, slotDegree, slotDegree, Finsupp.weight_single, Finsupp.weight_single]
    have hWitness : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [embedWittCoord, h, hWitness]
    · simp [embedWittCoord, h, Ne.symm h]

private theorem slot_degree_zero_of_off_slot {d n : ℕ} (p : ℕ) (l : Fin d) (b : WittMultiIndex (constantDepth d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : slotDegree p b l = 0 := by
  rw [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hWitness => by simp [hb v hWitness]

private theorem index_weight_eq_sum_slot_degrees {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : WittMultiIndex (constantDepth d n)) :
    indexWeight p 1 a = ∑ l, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [indexWeight_eq_sum]
  simp

theorem extendZeroCriterionToAllDimensions : GridVanishingOfCoeffSlices := by
  intro hCoeffExists g₁ d n M p _ hB K _ _ _ θ Q hθ hQ hLtBound5
  by_contra hNeZero15
  have hIndexWeightEq : ∀ (z : Fin d → ℤ) a, a ∈ (translateWitt _ K (integerWittPoint p K z) Q).support → indexWeight p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := slot_degree_of_mem_translate_support ha
    refine le_trans ?_ (mem_weightAtMost_iff.1 hQ q hq)
    rw [index_weight_eq_sum_slot_degrees, index_weight_eq_sum_slot_degrees]
    gcongr with l
    exact_mod_cast hle l
  have hSlotDegreeAdd : ∀ (x y : WittMultiIndex (constantDepth d n)) l, slotDegree p (x + y) l = slotDegree p x l + slotDegree p y l :=
      fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ gridBound d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (translateWitt _ K (integerWittPoint p K z) Q).support,
        ∀ l ∈ S, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : integerWittPoint p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [integerWittPoint]
      rw [h0, translate_witt_zero, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 hNeZero15
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, hMem27, hzOff, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := translateWitt _ K (integerWittPoint p K z) Q with hP
      set b : WittMultiIndex (constantDepth d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : WittMultiIndex (constantDepth 1 n) := a.comapDomain (embedWittCoord l) (embed_witt_coord_injective l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v hWitness => by
        rw [hb, Finsupp.support_filter] at hWitness
        exact (Finset.mem_filter.1 hWitness).2
      have hab : a = b + mapDomain (embedWittCoord l) I := by
        ext v
        by_cases hWitness : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (embedWittCoord l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext hWitness.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg
              (fun v : CoordIndex (constantDepth d n) => v.1.1 ≠ l) a (not_not.2 hWitness),
            zero_add, mapDomain_apply_of_injective (embed_witt_coord_injective l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos
              (fun v : CoordIndex (constantDepth d n) => v.1.1 ≠ l) a hWitness,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact hWitness (congrArg (fun v : CoordIndex (constantDepth d n) => v.1.1) hw).symm
      obtain ⟨c, hc, hcSpec⟩ := hCoeffExists p K d n l b hbl
      have hRetargetDegree : ∀ J : WittMultiIndex (constantDepth 1 n), slotDegree p (mapDomain (embedWittCoord l) J) l = slotDegree p J 0 := fun J => by
        rw [slot_degree_retarget]
        simp
      have hOtherSlot : ∀ (J : WittMultiIndex (constantDepth 1 n)) (l' : Fin d), l' ≠ l →
          slotDegree p (mapDomain (embedWittCoord l) J) l' = 0 :=
        fun J l' h => by
          rw [slot_degree_retarget]
          simp [h]
      have hcPNeZero : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ weightAtMost p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine mem_weightAtMost_iff.2 fun J hIndexJ => ?_
        have hJ' : b + mapDomain (embedWittCoord l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 hIndexJ
        have h1 := hIndexWeightEq z _ hJ'
        rw [index_weight_eq_sum_slot_degrees] at h1
        rw [index_weight_eq_sum_slot_degrees, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (slotDegree p (b + mapDomain (embedWittCoord l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [hSlotDegreeAdd, slot_degree_zero_of_off_slot p l b hbl, hRetargetDegree, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : gridBound 1 n (d * M) = gridBound d n M := by
        simp only [gridBound]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound 1 n (d * M)) ∧
          c P ∉ translatedWeightAbove _ K (integerWittPoint p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact hcPNeZero (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have hOmegaConst : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hOmegaConst, translatedWeightAbove, Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_weight_gt_iff, ← hcSpec] at hnot
      push Not at hnot
      obtain ⟨J, hIndexJ, hJSupport⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (embedWittCoord l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases hIL : i = l
        · rw [hIL, Pi.add_apply, Pi.single_eq_same, hzOff l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne hIL, add_zero]
          exact hMem27 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, hzOff i hi.2]
      · have e : integerWittPoint p K (z + Pi.single l (ω 0)) = integerWittPoint p K (Pi.single l (ω 0)) + integerWittPoint p K z := by
          funext i
          simp [integerWittPoint, add_comm]
        rw [e, translate_witt_add, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 hIndexJ
      · rw [hSlotDegreeAdd]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, slot_degree_zero_of_off_slot p l b hbl, zero_add, hRetargetDegree]
          rw [index_weight_eq_sum_slot_degrees, Fin.sum_univ_one] at hJSupport
          exact hJSupport
        · have hSlotNe : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => slotDegree p x l') hab
          simp only [hSlotDegreeAdd, hOtherSlot _ l' hSlotNe, add_zero] at e
          rw [hOtherSlot _ l' hSlotNe, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, hMem27, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < indexWeight p 1 a := mem_weight_gt_iff.1 (hLtBound5 z hMem27) a ha
  rw [index_weight_eq_sum_slot_degrees] at h2
  have h3 : ∑ l, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem gridExtensionFromZeroCriterion : GridExtensionOfVanishing := by
  intro hLtBound5 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hTAux hθ hN hQ hω z
  refine mem_vanishing_iff_ev_diff_eq_zero.2 fun I hI => ?_
  have hIndexWeightEq : D p K I Q ∈ weightAtMost p dep K 1 N := mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hQ) a ha).trans (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) →
      D p K I Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ :=
          fun ω h => mem_weight_gt_iff.2 fun a ha => by
    have h1 := mem_weight_gt_iff.1 (diff_mem_vanishing_space I (hω ω h)) a ha
    have h2 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a :=
        indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (FiltrationTransfer.substitutionFamily p n K dep Ξ) (D p K I Q) ∈ weightAtMost p (constantDepth d n) K 1 (M * θ) :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (FiltrationTransfer.substitution_weightAtMost hn hTAux hIndexWeightEq) a ha).trans hN
  have h0 := hLtBound5 d n M p hp K θ _ hθ hsub fun ω h => FiltrationTransfer.substitution_translatedWeightAbove hn ω (hind ω h)
  rw [← FiltrationTransfer.ev_substitution_integer hn z, h0, map_zero]

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem card_constant_depth_witt_coords (r n : ℕ) : Fintype.card (CoordIndex (constantDepth r n)) = r * n := by
  let e : CoordIndex (constantDepth r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weight_eq_index_weight_mul_pow (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : WittMultiIndex (constantDepth r (m + 1))) :
    (weight (fun v : CoordIndex (constantDepth r (m + 1)) => p ^ v.1.2) a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, coordWeight, Pi.one_apply, one_mul, constantDepth]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem eliminationOverAlgebraicClosure : ClosedEliminationOfBasePower := by
  intro hExistsR hExistsG low p _ K _ _ _ r m N Q γ hN hp hQ hγ hGammaLe21
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hFactPowLeP : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold certificateDegreeBound
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hQMem : Q ∈ weightAtMost p _ K 1 (N : ℕ) := mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hγ a ha).le.trans hGammaLe21
  obtain ⟨ρ, R, hρ, hRBound, hRs, hR, hRScale⟩ :=
    hExistsR p K r m Q N 1 (N + 1) hQ hQMem Nat.one_pos hN (by rw [mul_one]) hFactPowLeP
  set w : CoordIndex (constantDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have hRScaled : HasWeightBound w R (c * ρ) := by
    intro a ha
    have h1 := mem_weightAtMost_iff.1 hRScale a ha
    have h2 := weight_eq_index_weight_mul_pow p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hGSpec2, hGProp, hGBound, hEvalZero⟩ := hExistsG p (CoordIndex (constantDepth r (m + 1))) K w _ _ R ρ c hρ hRBound hRs hR hRScaled
  have hGSupportWeight : ∀ a ∈ G.support, indexWeight p 1 a ≤ certificateDegreeBound r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (CoordIndex (constantDepth r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (hEvalZero a ha)
    rw [weight_eq_index_weight_mul_pow p a, card_constant_depth_witt_coords, hc] at h1
    unfold certificateDegreeBound
    push_cast at h1 ⊢
    have h2 : indexWeight p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hGSpec2
  set G' := PolynomialElimination.comp p _ K (indexWeight p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if indexWeight p 1 a = indexWeight p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', PolynomialElimination.comp, coeff_weightedHomogeneousComponent]
    rfl
  have hGPrimeNeZero : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hGPrimeMem : G' ∈ exactWeight p _ K 1 (indexWeight p 1 a₀) := by
    refine mem_exactWeight_iff.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hGPrimeSupported : G' ∈ supported K {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hGProp ⊢
    intro v hWitness
    obtain ⟨d, hd, hdvNeZero⟩ := (mem_vars_iff_mem_support v).1 hWitness
    exact hGProp ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hdvNeZero⟩)
  have hGPrimeMemQ : G' ∈ derivativeIdeal p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := PolynomialElimination.comp_mul_mem_span_of_elimination (δ := indexWeight p 1 a₀) hγ hGBound 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (derivativeIdeal p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (PolynomialElimination.D_mem_derivativeIdeal hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hLowSpec⟩ := low p K r m G' (indexWeight p 1 a₀) hGPrimeNeZero hGPrimeSupported hGPrimeMem
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hGSupportWeight a₀ ha₀)
  · rw [hLowSpec]
    refine PolynomialElimination.derivativeIdeal_mono ?_ Q (PolynomialElimination.D_mem_of_mem_derivativeIdeal hGPrimeMemQ I)
    push_cast
    linarith

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section applyCoeffFunctional
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def applyCoeffFunctional (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem coeff_apply_coeff_functional (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (applyCoeffFunctional ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [applyCoeffFunctional, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem apply_coeff_functional_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    applyCoeffFunctional ℓ (F + G) = applyCoeffFunctional ℓ F + applyCoeffFunctional ℓ G := by
  ext b
  simp [coeff_apply_coeff_functional]

private theorem apply_coeff_functional_monomial (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    applyCoeffFunctional ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_apply_coeff_functional, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem apply_coeff_functional_map_mul (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    applyCoeffFunctional ℓ (map (algebraMap K L) F * G) = F * applyCoeffFunctional ℓ G := by
  classical
  ext b
  rw [coeff_apply_coeff_functional, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_apply_coeff_functional, ← Algebra.smul_def, map_smul, smul_eq_mul]

end applyCoeffFunctional

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]

omit [Fact p.Prime] in
private theorem frobenius_lift_C (R : Type) [Field R] (c : R) : wittFrobeniusSubstitution p dep R (C c) = C c := by
  rw [wittFrobeniusSubstitution, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem map_witt_variable_coeff_zero (l : ι) :
    map (algebraMap K L) ((wittVariables p dep K l).coeff 0) = (wittVariables p dep L l).coeff 0 := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem map_frobenius_lift (g : MvPolynomial ι K) :
    map (algebraMap K L) (wittFrobeniusSubstitution p dep K g) = wittFrobeniusSubstitution p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [wittFrobeniusSubstitution, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [wittFrobeniusSubstitution, aeval_X, map_pow, map_witt_variable_coeff_zero]

omit [Fact p.Prime] in
private theorem coeff_functional_frobenius_lift (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    applyCoeffFunctional ℓ (wittFrobeniusSubstitution p dep L h) = wittFrobeniusSubstitution p dep K (applyCoeffFunctional ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [apply_coeff_functional_monomial, e L c, e K (ℓ c), map_mul, map_mul, frobenius_lift_C, frobenius_lift_C]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← map_frobenius_lift, mul_comm, apply_coeff_functional_map_mul, ← monomial_zero', apply_coeff_functional_monomial,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, apply_coeff_functional_add, hf, hg, apply_coeff_functional_add, map_add]

private theorem coeff_functional_mem_elimination (ℓ : L →ₗ[K] K) {c : ℝ} {Q : CoordPolynomial K dep} {x : CoordPolynomial L dep}
    (hx : x ∈ derivativeIdeal p c (map (algebraMap K L) Q)) : applyCoeffFunctional ℓ x ∈ derivativeIdeal p c Q := by
  suffices h : ∀ G : CoordPolynomial L dep, applyCoeffFunctional ℓ (G * x) ∈ derivativeIdeal p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [diff_map, mul_comm, apply_coeff_functional_map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show applyCoeffFunctional ℓ (0 : CoordPolynomial L dep) = 0 by ext b; simp [coeff_apply_coeff_functional]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, apply_coeff_functional_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem descendEliminationToBaseField : EliminationOfClosedFields := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hGammaLe21
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ exactWeight p _ L 1 γ := by
    rw [exactWeight, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hGammaLe21
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨applyCoeffFunctional ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_apply_coeff_functional, e]
    rfl
  · rw [coeff_apply_coeff_functional, e, map_zero]
  · rw [← coeff_functional_frobenius_lift]
    exact coeff_functional_mem_elimination ℓ hmem

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp AuxiliaryTheory.CoordinateModels.WittPolynomials
noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem auxiliary_of_elimination : EliminationToAuxiliary := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_homogeneous_auxiliary hP hP0
  have hGammaLe21 : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_weightAtMost_iff.1 (auxiliary_space_le_weight_le h1) a ha
    rw [mem_exactWeight_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, hDeltaPos, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hGammaLe21
  refine ⟨h, δ, hDeltaPos, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_derivative_products hγ (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := diff_mem_auxiliary_space h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem auxiliaryToCertificateFamily_holds : AuxiliaryToCertificateFamily := by
  intro hc l
  have hpc : E.params5.NonzeroSizeBoundedExistence (E.params5.combinedOffset + 2) (E.params5.basePowerFourBound l) l :=
    E.params5.MassGapToSizeBounds.size_bounded_of_matrix_auxiliary _ _ _ (E.params5.MassGapToSizeBounds.matrix_auxiliary_of_mass_gap 2 3 _ _ _ (E.params5.MassGapToSizeBounds.uniform_power_four_mass_gap 2 4 E.params5.baseOffset E.params5.growthScale
      (by norm_num [E.params5.baseOffset]) (by norm_num [E.params5.baseOffset, E.params5.growthScale]) l))
  refine hc (E.params5.combinedOffset + 2) (E.params5.basePowerFourBound l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end ArithmeticCore.PolynomialElimination

end

end
