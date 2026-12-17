/- Reading edition
Proves scaled points exist and finite sets admit uniformly bounded envelopes with finite
degree steps, then assembles a local count statement from its listed inputs.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem nonempty_scaledPoint {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hC : FunctionFieldInputs) (hA : NormMeanDegreeAxioms)
    (ht : FunctionFieldBase L t) : Nonempty (NormalizedPlace L t) := by
  obtain ⟨_, π, hπ, -⟩ := (hA.mean L Ω t ht).slot_optional_label_card_le FiniteIntermediateField.baseField9
  obtain ⟨P⟩ := (hC.liftExt L (FiniteIntermediateField.baseField9 (L := L) (t := t)).1).nonempty
  exact ⟨(hπ P).choose⟩

theorem exists_weight_bound_finset {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hA : NormMeanDegreeAxioms) (ht : FunctionFieldBase L t)
    (T : Finset Ω) : ∃ θ : NormalizedPlace L t → ℝ≥0, (∀ b, 1 ≤ θ b) ∧ IsAdmissiblePlaceFunction (fun b => size2 (θ b)) ∧ ∀ b, ∀ a ∈ T, b.1 a ≤ θ b := by
  have hM := hA.mean L Ω t ht
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, by simp only [neg_log_one]; exact hasFiniteDegreeSteps_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih
    by_cases ha : a = 0
    · exact ⟨θ, h1, h2, by simpa [ha] using h3⟩
    refine ⟨fun b => max (θ b) (b.1 a), fun b => le_max_of_le_left (h1 b), ?_, fun b c hc => ?_⟩
    · convert hM.map₂ min _ _ (by simp) h2 (hM.product a ha).1 using 2 with b
      have p1 : 0 < θ b := one_pos.trans_le (h1 b)
      have p2 : 0 < b.1 a := zero_lt_iff.mpr (by simpa using ha)
      beta_reduce
      rcases le_total (θ b) (b.1 a) with h | h
      · rw [max_eq_right h, min_eq_right (neg_log_le_of_le p1 h)]
      · rw [max_eq_left h, min_eq_left (neg_log_le_of_le p2 h)]
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 b c hc)

theorem local_count_assembly : TwistedVolumeStepReduction := by
  intro ⟨hC, hA⟩ hKernelSpec hEAux hArithmetic hExistence L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S₀ S a Z hW hEstimate
  have := hx.closed
  have hD := hExistence L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨hS, hmul, -⟩ := hArithmetic Ω F
  obtain ⟨n0, n1, hIndexBound, hpos, hw⟩ := hW
  obtain ⟨evalMap, u1, -, hEvalAux, -⟩ := hEAux Ω F (divisorOfFinset Ω S₀) Z
  have u4 := hEvalAux (by rw [hEstimate.card hC]; exact hw)
  have hex : ∀ P : Z, ∃ c : F → Ω, evalMap (∑ s ∈ S₀, c s • s) = Pi.single P 1 := fun P => by
    obtain ⟨e, he, h⟩ : Pi.single P 1 ∈ (riemannRochSpace2 Ω (divisorOfFinset Ω S₀)).map evalMap := by rw [u4]; trivial
    rw [← hIndexBound] at he
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp he
    exact ⟨c, h⟩
  choose c hc using hex
  obtain ⟨θ, t1, t2, hThetaSpec⟩ := exists_weight_bound_finset hA ht (Finset.univ.biUnion fun P : Z => S₀.image (c P))
  refine ⟨-(Z.card * mean2 fun b => size2 (θ b)), fun R N N' nR hP s1 s2 ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e1 := (hL.add _ _ _ hP.1 (towerSubmodules_valClosure n1) s1).1
  have e2 := (hL.add _ _ _ (towerSubmodules_valClosure n0) (towerSubmodules_valClosure nR) s2).1
  rw [(hL.cl S n1).1] at e1
  rw [(hL.cl S₀ n0).1, (hL.cl R nR).1] at e2
  have hAdd3 := (hP.1.add (towerSubmodules_valClosure n1)).congr s1
  have hP' : IsHighDegreeRepresentable L t y B N' := ⟨hAdd3, hP.2.trans (by
    rw [hL.deg _ hAdd3, hL.deg _ hP.1, e1, Divisor2.degree_add3]; exact_mod_cast by omega)⟩
  have := hC.finiteDim Ω F (E N)
  have hUEq : U = riemannRochSpace2 Ω (E N) :=
    Submodule.eq_of_le_of_finrank_eq ((hD _ hP).2 ν U hI).1 (by exact_mod_cast hr.trans (hD _ hP).1.symm)
  have hUSub := ((hD _ hP').2 ν' U' hI').1
  obtain ⟨ev, hEvProperty, hEvSpec, -, -⟩ := hEAux Ω F (E N') Z
  have hLSize : ∀ P : Z, IsRealizedWeight (l (finsetDivisor K R) P) := fun P => hL.size _ (towerSubmodules_valClosure nR) P
  have key : ∀ (b : NormalizedPlace L t) (z : Z → Ω), ∃ φ ∈ U', ev φ = z ∧ ν' b φ ≤ θ b * weightedSupNorm2 (fun P : Z => l (finsetDivisor K R) P) b z := by
    intro b z
    have hr : ∀ P : Z, ∃ r ∈ R, b.1 (P.1.val (r * P.1.uniformizer5 ^ divisorOfFinset Ω R P)) = l (finsetDivisor K R) P b := fun P => by
      obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset R) ⟨⟨_, nR.choose_spec.1⟩, Finset.mem_univ _⟩
        fun i => b.1 (P.1.val (i / P.1.uniformizer5 ^ low (fun s : R => (s : F)) P.1))
      exact ⟨r, r.2, by rw [(hL.cl R nR).2, localizationAt, h, ((hS R nR).2.2 P).1, zpow_neg, div_eq_mul_inv]⟩
    choose r r1 r2 using hr
    have hValProductNeZero : ∀ P : Z, P.1.val (r P * P.1.uniformizer5 ^ divisorOfFinset Ω R P) ≠ 0 := fun P h => by
      have := (hLSize P).apply_pos b
      rw [← r2, h, map_zero] at this
      exact lt_irrefl _ this
    have hNormProperty := hI'.1.1 b
    have m : ∀ P : Z, (∑ s ∈ S₀, c P s • s) * r P ∈ U' ∧ ν' b ((∑ s ∈ S₀, c P s • s) * r P) ≤ θ b := fun P => by
      have q : ∀ s ∈ S₀, c P s • s * r P ∈ U' ∧ ν' b (c P s • s * r P) ≤ θ b := fun s hs => by
        obtain ⟨quot3, hQuot7⟩ := hH _ (Finset.mem_coe.mpr (Finset.mul_mem_mul hs (r1 P)))
        rw [smul_mul_assoc, norm_smul4 hNormProperty _ quot3]
        exact ⟨U'.smul_mem _ quot3, (mul_le_of_le_one_right' (hQuot7 b)).trans (hThetaSpec b _ (Finset.mem_biUnion.mpr
          ⟨P, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))⟩
      rw [Finset.sum_mul]
      exact ⟨sum_mem fun s hs => (q s hs).1, sum_le_of_forall_le3 hNormProperty _ q⟩
    refine ⟨∑ P : Z, (z P / P.1.val (r P * P.1.uniformizer5 ^ divisorOfFinset Ω R P)) • ((∑ s ∈ S₀, c P s • s) * r P),
      sum_mem fun P _ => U'.smul_mem _ (m P).1, ?_, sum_le_of_forall_le3 hNormProperty _ fun P _ => ⟨U'.smul_mem _ (m P).1, ?_⟩⟩
    · ext Q
      have q : ∀ P : Z, ev ((∑ s ∈ S₀, c P s • s) * r P) Q =
          (Pi.single P 1 : Z → Ω) Q * Q.1.val (r P * Q.1.uniformizer5 ^ divisorOfFinset Ω R Q) := fun P => by
        have m0 : ∑ s ∈ S₀, c P s • s ∈ riemannRochSpace2 Ω (divisorOfFinset Ω S₀) := sum_mem fun s hs => Submodule.smul_mem _ _ ((hS S₀ n0).1 s hs)
        rw [hEvProperty _ (hUSub (m P).1), e2, val_mul_shifted hC m0 ((hS R nR).1 _ (r1 P)), ← u1 _ m0, hc]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
      · rw [map_smul, Pi.smul_apply, q, Pi.single_eq_same, one_mul, smul_eq_mul, div_mul_cancel₀ _ (hValProductNeZero Q)]
      · intro P _ h
        rw [map_smul, Pi.smul_apply, q, Pi.single_eq_of_ne' h, zero_mul, smul_zero]
      · simp
    · rw [norm_smul4 hNormProperty _ (m P).1, map_div₀, r2, mul_comm]
      exact mul_le_mul' (m P).2 (Finset.le_sup (f := fun P : Z => b.1 (z P) / l (finsetDivisor K R) P b) (Finset.mem_univ P))
  obtain ⟨b₀⟩ := nonempty_scaledPoint hC hA ht
  have hMapEqTop : U'.map ev = ⊤ := eq_top_iff.mpr fun z _ => let ⟨φ, h, e, _⟩ := key b₀ z; ⟨φ, h, e⟩
  have hInfKerEqMap : riemannRochSpace2 Ω (E N') ⊓ LinearMap.ker ev = U.map (LinearMap.mulLeft Ω a) := by
    have : E N' - ∑ P ∈ Z, Finsupp.single P 1 = E N - principalDivisor Ω a := by rw [e1, ← hEstimate.2.2]; abel
    rw [hEvSpec, this, hUEq]
    ext φ
    refine ⟨fun h => ⟨a⁻¹ * φ, (hmul a _ hEstimate.1 _).mp ?_, mul_inv_cancel_left₀ hEstimate.1 φ⟩, ?_⟩
    · rwa [mul_inv_cancel_left₀ hEstimate.1]
    · rintro ⟨ψ, h, rfl⟩
      exact (hmul a _ hEstimate.1 _).mpr h
  have hUPrimeEq : U' = riemannRochSpace2 Ω (E N') := le_antisymm hUSub fun ψ hψ => by
    obtain ⟨φ, h, e, -⟩ := key b₀ (ev ψ)
    have : ψ - φ ∈ riemannRochSpace2 Ω (E N') ⊓ LinearMap.ker ev := ⟨sub_mem hψ (hUSub h), by simp [e]⟩
    rw [hInfKerEqMap] at this
    obtain ⟨χ, h1, h2⟩ := this
    have := add_mem (hm χ h1).1 h
    rwa [show a * χ = ψ - φ from h2, sub_add_cancel] at this
  refine ⟨by rw [hUPrimeEq]; exact (hD _ hP').1, ?_⟩
  rw [← hUPrimeEq] at hInfKerEqMap
  obtain ⟨quot3, hQuot7⟩ := (hA.degree L Ω t ht F (Z → Ω) F).shift_div_gen_eq ν' ev U' hI'.1
  obtain ⟨g1, g2⟩ := hKernelSpec L Ω t ht Z _ hLSize
  rw [hMapEqTop] at quot3 hQuot7
  have hDegreeMapLe := (hA.degree L Ω t ht (Z → Ω) (Z → Ω) F).map_le _ (fun b => quotientNorm2 (ν' b) ev U') LinearMap.id ⊤ θ g1
    (by rw [Submodule.map_id]; exact quot3) (fun b => one_pos.trans_le (t1 b)) t2 fun b z _ => by
      obtain ⟨φ, h, rfl, e⟩ := key b z
      exact (differenceQuotient_map_le ev h).trans e
  rw [LinearMap.ker_id, inf_bot_eq, degree_bot3 hA ht, Submodule.map_id, hQuot7, g2, hInfKerEqMap, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.sum_coe_sort Z fun P => mean2 fun b => size2 (l (finsetDivisor K R) P b)] at hDegreeMapLe
  have hMulDegreeBound := volume_le_image_of_injective hA ht (ν' := ν') (LinearMap.mulLeft Ω a) hI.1 (admissible_mono7 hA ht hI'.1 (hInfKerEqMap ▸ inf_le_left))
    (fun b v hVMem => (hm v hVMem).2 b) fun v _ h => (mul_eq_zero.mp h).resolve_left hEstimate.1
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
