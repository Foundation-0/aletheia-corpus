/- Reading edition
Shows matrices congruent to their centralizer conjugates nearly commute with algebraic
projectors at almost all primes, develops modular congruence manipulations, and combines
these to prove the Galois action level congruence statement.
-/

import P.PureShimura.A.AdaptedCongruenceSubgroupsAtPrimes
import P.PureShimura.S.SpanProjectionOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.GoodParams
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted queryKey ratMatrixToComplex translateWitt affineLineGrading)
open LinearGroup (congr_iff_reduce_eq2 congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds)
open LatticeModel.K (roundedWeight_le_scaled)
variable {D : Datum2} {n M N Q R p j : ℕ} {γ β : IntGL D.n} {v : Place2 p} {V : ValuationSubring ℂ} {U U' : SquareMatrix D.n ℤ}

def ConsistentWithZero (N : ℕ) (U : SquareMatrix D.n ℤ) : Prop := ∀ z : SquareMatrix D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → sameValueAt N (U * z) (z * U)
theorem commutator_congr_of_algebraic_projector {z : SquareMatrix D.n ℂ} (a : ∀ i j, IsAlgebraic ℚ (z i j)) (c : scaleFactor5.SpanProjection.IsAdCompatible D z) :
    ForAlmostAllPrimes fun _ V => ∀ N (U : SquareMatrix D.n ℤ), ConsistentWithZero N U → ∀ i j, (ratCastComplexMatrix (intCastRatMatrix U) * z - z * ratCastComplexMatrix (intCastRatMatrix U) : SquareMatrix D.n ℂ) i j ∈ placeDividesInt V N := by
  let W := Submodule.span ℚ (Set.range fun q : _ × _ => z q.1 q.2)
  have : FiniteDimensional ℚ W := .span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ W
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  choose d w _ d0 hw _ using fun k => LinearGroup.exists_common_denominator_matrix (z.map (φ k)) (z.map (φ k))
  have d1 : ∀ k, (d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (d0 k).ne'
  have e : z = ∑ k, ((b k).1 / d k) • ratCastComplexMatrix (intCastRatMatrix (w k)) := Matrix.ext fun i j => by
    have := congrArg Subtype.val (b.sum_repr ⟨z i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    rw [Matrix.sum_apply]
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [show intCastRatMatrix (w k) = _ from hw k, ← b.coord_apply, ← show φ k (z i j) = _ from LinearMap.congr_fun (hφ k) ⟨z i j, _⟩]
    simp [Rat.smul_def]; field_simp [d1 k]
  have hWCommutesAd : ∀ k x, w k * ad D.L ℤ x = ad D.L ℤ x * w k := fun k x => LatticeModel.K.intMatrixToRat_injective (show intCastRatMatrix _ = intCastRatMatrix _ by
    have := c (Int.cast ∘ x)
    rw [show ad D.L ℂ (Int.cast ∘ x) = (ad D.L ℤ x).map Int.cast from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]] at this
    rw [map_mul, map_mul, show intCastRatMatrix (w k) = _ from hw k, smul_mul_assoc, mul_smul_comm]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    have := congrArg (fun A => φ k (A i j)) this
    simp only [mul_apply, map_apply, mul_comm (z _ _), ← zsmul_eq_mul, map_sum, map_zsmul] at this
    simpa [mul_apply, mul_comm] using this.symm)
  refine large_primes_mono_imp (large_primes_forall_index fun k => large_primes_mem_valuation (c := (b k).1 / d k) (mem_algebraicClosure_iff.1 (div_mem ((Submodule.span_le
    (p := AlgNumbers.toSubalgebra.toSubmodule)).2 (by rintro _ ⟨q, rfl⟩; exact mem_algebraicClosure_iff.2 (a _ _)) (b k).2)
      (natCast_mem _ _)))) fun p V _ _ h N U k i j => ?_
  rw [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact dvd_mulVec_apply (h t) (congr_sub_entry_mem_ideal (k _ (hWCommutesAd t)) i j)
def fiberTranslationCentralizer (V : ValuationSubring ℂ) (N : ℕ) (U : SquareMatrix D.n ℤ) : Prop := ∀ x, (∀ i, x i ∈ V) → IsInAdjointKernel D x → ∃ x', (∀ i, x' i ∈ V) ∧ IsInAdjointKernel D x' ∧
  ∀ i, (ratCastComplexMatrix (intCastRatMatrix U) *ᵥ x - x') i ∈ placeDividesInt V N
theorem genericFiberMap (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (D : Datum2) : ForAlmostAllPrimes fun _ V => ∀ N (U : SquareMatrix D.n ℤ), ConsistentWithZero N U → fiberTranslationCentralizer V N U := by
  obtain ⟨e, hECond, al, -⟩ := hIdempotentExists D
  have ce := (scaleFactor5.SpanProjection.slotOf hECond).map Complex.ofRealHom
  replace al : ∀ i j, IsAlgebraic ℚ (e.map Complex.ofRealHom i j) := fun i j => (al i j).algebraMap
  refine large_primes_mono_imp (large_primes_and_max (commutator_congr_of_algebraic_projector al ce) (large_primes_forall_index fun q : _ × _ => large_primes_mem_valuation (al q.1 q.2))) fun p V _ _ ⟨a, b⟩ N U c x hMem75 hSecondMem3 => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.eq_zero_of_ad_eq_zero D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ permutationTags (e.col k)) (g := 0) ?_ i
    rw [L.ad_mul_vec_antisymm, neg_eq_zero, ← mulVec_single_one]
    have := (hECond.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact hSecondMem3 y h
    | zero => rw [show permutationTags (0 : Vec2 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.ad_zero, zero_mulVec]
    | add s t _ _ h h' => rw [show permutationTags (s + t) = permutationTags s + permutationTags t from funext fun _ => Complex.ofReal_add _ _, L.ad_add, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show permutationTags (s • t) = (s : ℂ) • permutationTags t from funext fun _ => Complex.ofReal_mul _ _, L.ad_smul, smul_mulVec, h, smul_zero])
  have hMemAux := mulVec_mem_of_entries_mem (intMatrix_entry_mem U) hMem75
  refine ⟨ratCastComplexMatrix (intCastRatMatrix U) *ᵥ x - e.map Complex.ofRealHom *ᵥ ratCastComplexMatrix (intCastRatMatrix U) *ᵥ x, fun i => sub_mem (hMemAux i) (mulVec_mem_of_entries_mem (fun i k => b (i, k)) hMemAux i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), Datum2.complexAdjoint, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ permutationTags y = permutationTags y from
      (L.complexify_mulVec2 e y).symm.trans (congrArg permutationTags (hECond.1 y h)), sub_self]
  · have := neg_mem (mulVec_mem_ideal_of_matrix_mem (a N U c) hMem75 i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (ratCastComplexMatrix (intCastRatMatrix U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem adapted_mul_of_fiber_centralizer (c : fiberTranslationCentralizer v.V (p ^ j) U) (A : SquareMatrix D.n ℤ) (h : IsAdapted v D j (intCastRatMatrix γ.1) 1) : IsAdapted v D j (intCastRatMatrix (A * γ.1 * U)) (intCastRatMatrix (A * U)) :=
  isAdapted_iff_forall_mem.2 fun x hMem75 hSecondMem3 => by
    obtain ⟨x', a, b, e⟩ := c x hMem75 hSecondMem3
    have := mulVec_mem_ideal_of_vec_mem (intMatrix_entry_mem A) fun i => add_mem (sub_mem (mulVec_mem_ideal_of_vec_mem (intMatrix_entry_mem γ.1) e i) (e i)) (adapted_one_iff.1 h x' a b i)
    convert this using 3
    simp only [map_mul, ← mulVec_mulVec, ← mulVec_sub]
    congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply]; ring
theorem adapted_trans {α β δ : SquareMatrix D.n ℚ} (a : IsAdapted v D j α β) (b : IsAdapted v D j β δ) : IsAdapted v D j α δ := isAdapted_iff_forall_mem.2 fun x m c i => by
  simpa using add_mem (isAdapted_iff_forall_mem.1 a x m c i) (isAdapted_iff_forall_mem.1 b x m c i)
abbrev frameZeroSet (N : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem congr_iff_reduction_eq {A B : SquareMatrix n ℤ} : sameValueAt N A B ↔ frameZeroSet N A = frameZeroSet N B := congr_iff_reduce_eq2
theorem congr_conj_of_left_inv {A B U U' : SquareMatrix n ℤ} (i : sameValueAt N (U * U') 1) (c : sameValueAt N (U * A) (B * U)) : sameValueAt N B (U * A * U') := by
  rw [congr_iff_reduction_eq] at *
  rw [map_mul, c, ← map_mul, mul_assoc, map_mul, i, map_one, mul_one]
theorem congr_conj_symm_of_inv {A B U U' : SquareMatrix n ℤ} (i : sameValueAt N (U * U') 1) (i' : sameValueAt N (U' * U) 1) (c : sameValueAt N (U * A) (B * U)) : sameValueAt N (U' * B) (A * U') := by
  have := congr_conj_of_left_inv i c
  rw [congr_iff_reduction_eq] at *
  rw [map_mul, this, ← map_mul, mul_assoc, ← mul_assoc U', map_mul, i', map_one, one_mul]
theorem sameValueAt_one_of_conj {A B U U' : SquareMatrix n ℤ} (i : sameValueAt N (U * U') 1) (c : sameValueAt N (U * A) (B * U)) (a : sameValueAt N A 1) : sameValueAt N B 1 :=
  sameValueAt_trans (congr_conj_of_left_inv i c) (sameValueAt_trans (by simpa using sameValueAt_mul2 (sameValueAt_mul2 (congr_refl2 (A := U)) a) (congr_refl2 (A := U'))) i)
theorem mem_grading_of_conj_congr (d : N * p ^ j ∣ R) (i : sameValueAt R (U * U') 1) (c : sameValueAt R (U * γ.1) (β.1 * U)) (k : fiberTranslationCentralizer v.V (p ^ j) U') (b : β ∈ D.level2 M)
    (a : γ ∈ affineLineGrading v D N j) : β ∈ affineLineGrading v D N j :=
  have d₁ := (Dvd.intro _ rfl).trans d; have d₂ := (Dvd.intro_left _ rfl).trans d
  ⟨mem_principalCongruenceSubgroup_of_congr b (sameValueAt_one_of_conj (sameValueAt_of_dvd d₁ i) (sameValueAt_of_dvd d₁ c) (congr_one_of_mem_congruence a.1)),
    adapted_trans (adapted_of_congr (sameValueAt_of_dvd d₂ (congr_conj_of_left_inv i c))) (adapted_trans (adapted_mul_of_fiber_centralizer k U a.2) (map_one intCastRatMatrix ▸ adapted_of_congr (sameValueAt_of_dvd d₂ i)))⟩

variable {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {C : D.ThetaFamilyData} {g g' : T.G} {A : Subgroup T.G} {f : T.R} {σ : ℂ ≃+* ℂ} {y y' : Vec2 D.n ℝ}
  {u : ℕ → SquareMatrix D.n ℤ} {Ψ : T.R ≃+* T.R}
theorem exists_congr_twist_of_positiveValues (k : C.GaloisCompatibleData σ y y' u) (hPos46 : 0 < R) (hCubeMul : 3 ∣ M) (d : M ∣ R) (h : γ ∈ D.level2 M) :
    ∃ β ∈ D.level2 M, sameValueAt R (u R * γ.1) (β.1 * u R) := by
  obtain ⟨⟨u', wf, -⟩, w, l, -⟩ := inverse_matching_holds D (correspondenceOfDatum C) σ y y' u k
  obtain ⟨z, v, n, c⟩ := (correspondenceOfDatum C).tot R σ y y' u hPos46 (hCubeMul.trans d) k _ (C.wf _ _ _ _ (l γ (roundedWeight_le_scaled hCubeMul h)).2).1
  obtain ⟨β, b, -, e⟩ := w γ (roundedWeight_le_scaled hCubeMul h) z v n
  have := sameValueAt_trans (sameValueAt_mul2 (sameValueAt_symm c) congr_refl2) (e R hPos46)
  exact ⟨β, mem_principalCongruenceSubgroup_of_congr b (sameValueAt_one_of_conj (sameValueAt_of_dvd d (wf.inv R hPos46).2) (sameValueAt_of_dvd d this) (congr_one_of_mem_congruence h)), this⟩
theorem change_support_weight_bound (hRelation3 : GoodReductionBound2) (is : Is o 1 C M m) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (k : C.GaloisCompatibleData σ y y' u) (a : GroupAction2 C o m M σ u Ψ) (q : 0 < Q)
    (hA : ∀ g, ∀ γ ∈ D.level2 Q, o.mat g = queryKey γ.1 → g ∈ A) (le : A ≤ m.Γ) (hγ : γ ∈ D.level2 M) (hβ : β ∈ D.level2 M) (e : o.mat g = intGLToRatMatrix γ)
    (e' : o.mat g' = intGLToRatMatrix β) (c : sameValueAt (M * Q) (u (M * Q) * γ.1) (β.1 * u (M * Q))) (r : f ∈ T.fixedPoints A) (r' : T.ρ g f ∈ T.fixedPoints A) :
    Ψ (T.ρ g f) = T.ρ g' (Ψ f) := by
  have mv := a.2.2 Q A q hA
  have hEvalSmul : ∀ (t : ℂˣ) x i, T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := fun t x i => (m.hOneLeZ2 i t x).trans (by rw [pow_one])
  have hEvalSigma : ∀ {x x'}, T.SingleStepContraction σ Ψ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => z_mem_invariants m i g (le a), a.2.1]
  have hProjectedRel : ∀ x x' w, C.GaloisCompatibleData σ (o.pr x) (o.pr x') w → sameValueAt (M * Q) (w (M * Q)) (u (M * Q)) →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SingleStepContraction σ Ψ A x x' := fun x x' w a b e => by
    obtain ⟨s, q⟩ := mv x x' w a b
    obtain ⟨I, n, -⟩ := m.theta_tangent_eq_zero_of_proportional x'
    obtain rfl : s = 1 := Units.ext ((mul_eq_right₀ (left_ne_zero_of_mul (map_mul (T.ev x') _ _ ▸ n))).1
      ((hEvalSmul s x' _).symm.trans ((hEvalSigma q _).trans (e _).symm)))
    rwa [one_smul] at q
  have eg : ∀ g ∈ m.Γ, ∀ x i, T.ev (g • x) (m.z i) = T.ev x (m.z i) := fun g a x i => by rw [← T.ev_smul_action g (m.z i) x, z_mem_invariants m i g a]
  refine sub_eq_zero.1 ((hRelation3 T).1 _ fun x' => ?_)
  obtain ⟨x', rfl⟩ := MulAction.surjective g' x'
  obtain ⟨_, w, n, b⟩ := LinearGroup.SubmoduleModel.exists_conj_preimage2 inverse_matching_holds (T := correspondenceOfDatum C) k (Nat.mul_pos M0 q) (hCubeMul.mul_right _) _ (o.im.1.le ⟨x', rfl⟩)
  obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' w n b
  have hOneLeZ2 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [hEvalSmul, ← hEvalSigma q i]
  rw [(o.im.2 x _).2 ⟨Units.map σ.symm.toMonoidHom s⁻¹, rfl⟩] at n
  generalize Units.map σ.symm.toMonoidHom s⁻¹ • x = x at n hOneLeZ2
  rw [map_sub, T.ev_smul_action, hProjectedRel _ _ w n b hOneLeZ2 f r, hProjectedRel (g • x) _ _ (by
    rw [pr_smul_eq_action e, pr_smul_eq_action e']; exact posPowerValues_act_target ((inverse_matching_holds _ (correspondenceOfDatum C) _ _ _ _ n).2.2.1 γ (roundedWeight_le_scaled hCubeMul hγ)).2 (roundedWeight_le_scaled hCubeMul hβ)) (by
      rw [congr_iff_reduction_eq] at b c ⊢
      rw [map_mul, map_mul, b, ← mul_assoc, ← map_mul, ← c, ← map_mul, mul_assoc, γ.mul_inv, mul_one]) (fun i => by
    rw [eg _ ((indicatorWeight is).2 ⟨_, hγ, e⟩), eg _ ((indicatorWeight is).2 ⟨_, hβ, e'⟩), hOneLeZ2]) _ r', T.ev_smul_action, sub_self]

theorem galois_level_congruence_holds (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (hRelation3 : GoodReductionBound2) (size2 : CongruenceSubgroupLevelData) : GaloisActionLevelCongruence := fun D C M T o m M0 hCubeMul is => by
  refine large_primes_mono_imp (large_primes_and_max (genericFiberMap hIdempotentExists D) (size2 D C M T o m M0 hCubeMul is).2.1) fun p V hp _ ⟨cm, size2⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', hEq, -⟩ := size2 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ y y' u k).1
  have hNPPos := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have hMNPPos : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 hNPPos
  have hPos46 := Nat.mul_pos M0 hMNPPos
  have hDvdProp : ∀ {σ y y' u} R, C.GaloisCompatibleData σ y y' u → 0 < R → p ^ j ∣ R → fiberTranslationCentralizer V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => sameValueAt_of_dvd d (eq_zero_of_posDef_conj D C _ _ _ _ k z c R r)
  have hBoundAux := fun {γ β g g' f} => change_support_weight_bound (γ := γ) (β := β) (g := g) (g' := g') (f := f) hRelation3 is M0 hCubeMul k a hMNPPos
    (fun g γ h e => (l g).2 ⟨γ, level_bound h, e⟩) hEq.2.1
  have fx : ∀ f, Ψ f ∈ T.fixedPoints A ↔ f ∈ T.fixedPoints A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (indicatorWeight is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (indicatorWeight is).1 hg'
    obtain ⟨β, hβ, c⟩ := exists_congr_twist_of_positiveValues k hPos46 hCubeMul (Dvd.intro _ rfl) hγ
    obtain ⟨b, hMemB5⟩ := exists_preimage_of_mem_congruence o hβ
    have hMulMem := mul_mem (inv_mem hg') ((indicatorWeight is).2 ⟨β, hβ, hMemB5⟩)
    obtain ⟨s, hsMem, w⟩ := sector_and_auxiliary_inputs (g := g'⁻¹ * b) hEq.1 hEq.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [rho_mul_apply, ← hBoundAux hγ hβ e hMemB5 c r fun s a => by
        rw [← rho_mul_apply, show s * g = g * (g⁻¹ * s * g) by group, rho_mul_apply, r (g⁻¹ * s * g) (hEq.2.2.conj_mem' ⟨s, hEq.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← rho_mul_apply, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (hEq.2.1 hsMem)) hMulMem) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace hsMem := (separates2 (γ := t) l (by rw [map_mul, hMemB5, monoidHom_map_inv_eq_inv, e', ← monoidHom_map_inv_eq_inv, ← map_mul, inv_mul_cancel_left])).1 hsMem
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.action_entry_compatible _ _ hPos46 d).1
    replace c := sameValueAt_trans (sameValueAt_mul2 co congr_refl2) (sameValueAt_trans (sameValueAt_of_dvd d c) (sameValueAt_mul2 congr_refl2 (sameValueAt_symm co)))
    rw [e, e', show queryKey _ * intGLToRatMatrix γ = intCastRatMatrix _ from (map_mul intCastRatMatrix _ _).symm, show intGLToRatMatrix γ' * queryKey _ = intCastRatMatrix _ from (map_mul intCastRatMatrix _ _).symm]
    refine ⟨?_, adapted_trans (adapted_of_congr (sameValueAt_of_dvd (Dvd.intro_left _ rfl) c)) (adapted_mul_of_fiber_centralizer (hDvdProp _ k hNPPos (Dvd.intro_left _ rfl)) γ'.1 hsMem.2)⟩
    choose Z hDataZ using sameValueAt_trans (sameValueAt_of_dvd (Dvd.intro _ rfl) c) (sameValueAt_mul2 (sameValueAt_mul2 (congr_refl2 (A := γ'.1))
      (sameValueAt_of_dvd (Dvd.intro_left _ rfl) (congr_one_of_mem_congruence hsMem.1))) congr_refl2)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (hDataZ s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.exists_finite_valuation_conditions f
    obtain ⟨A₂, o₂, f₂⟩ := T.exists_finite_valuation_conditions (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q hMNPPos
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := roundedWeight_le_scaled (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := exists_congr_twist_of_positiveValues k (Nat.mul_pos M0 q') hCubeMul (Dvd.intro _ rfl) hM
    obtain ⟨b, hMemB5⟩ := exists_preimage_of_mem_congruence o hβ
    exact Ψ.injective ((change_support_weight_bound hRelation3 is M0 hCubeMul k a q' (fun g γ h => hQ g γ (roundedWeight_le_scaled (Dvd.intro _ rfl) h)) inf_le_left hM hβ e hMemB5 c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, mem_grading_of_conj_congr d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (hDvdProp _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, hMemB5⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := roundedWeight_le_scaled (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := exists_congr_twist_of_positiveValues k' hPos46 hCubeMul (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := exists_preimage_of_mem_congruence o hγ
    have := r g ((l g).2 ⟨γ, mem_grading_of_conj_congr (Dvd.intro_left _ rfl) (wf.inv _ hPos46).1 c (hDvdProp _ k hPos46 ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← hBoundAux hγ hM eg e (congr_conj_symm_of_inv (wf.inv _ hPos46).1 (wf.inv _ hPos46).2 c) r (this.symm ▸ r), this]
end PureShimura2.Lattice3.GoodParams
