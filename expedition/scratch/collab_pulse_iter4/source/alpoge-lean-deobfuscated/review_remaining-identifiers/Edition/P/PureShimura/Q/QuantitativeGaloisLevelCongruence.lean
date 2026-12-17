/- Reading edition
Proves with explicit height bounds that bounded expansions in centralizer matrices nearly
commute with centralizer-congruent matrices, and derives the quantitative Galois action
level congruence statement.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.G.GaloisLevelCongruenceViaCentralizers

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Lattice3.GoodParams
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted queryKey ratMatrixToComplex translateWitt affineLineGrading)
open LinearGroup (congr_iff_reduce_eq2 congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds)
open LatticeModel.K (roundedWeight_le_scaled)
variable {D : Datum2} {n M N Q R p j : ℕ} {γ β : IntGL D.n} {v : Place2 p} {V : ValuationSubring ℂ} {U U' : SquareMatrix D.n ℤ}
theorem commutator_congr_of_bounded_expansion {b k : ℕ} {z : SquareMatrix D.n ℂ} {a : Fin k → ℂ} {Y : Fin k → SquareMatrix D.n ℤ} (ha : ∀ i, PureShimuraBounds2.flagWeightsSatisfy b (a i))
    (hY : ∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) (he : z = ∑ i, a i • ratMatrixToComplex (queryKey (Y i))) :
    PureShimuraBounds2.Ab b fun _ V => ∀ N (U : SquareMatrix D.n ℤ), ConsistentWithZero N U → ∀ i j, (ratCastComplexMatrix (intCastRatMatrix U) * z - z * ratCastComplexMatrix (intCastRatMatrix U) : SquareMatrix D.n ℂ) i j ∈ placeDividesInt V N := by
  replace he : z = ∑ t, a t • ratCastComplexMatrix (intCastRatMatrix (Y t)) := he
  refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_forall_index fun t => PureShimuraBounds2.M.large_primes_mem_valuation (ha t)) fun p V _ _ h N U c i j => ?_
  rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact dvd_mulVec_apply (h t) (congr_sub_entry_mem_ideal (c _ (hY t)) i j)
theorem fiber_centralizer_quantitative {ℱ : ℕ → ℕ} (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) {R : ℕ} (s₀ : PureShimuraBounds2.isBoundedDatum D R) :
    PureShimuraBounds2.Ab (ℱ R) fun _ V => ∀ N (U : SquareMatrix D.n ℤ), ConsistentWithZero N U → fiberTranslationCentralizer V N U := by
  obtain ⟨e, hNonneg, -, -⟩ := hIdempotentExists D
  have ce := (scaleFactor5.SpanProjection.slotOf hNonneg).map Complex.ofRealHom
  obtain ⟨al, k₀, a₀, Y₀, ha₀, hSpecAux, he₀⟩ := en D R e s₀ hNonneg
  replace he₀ : e.map Complex.ofRealHom = ∑ i, a₀ i • ratMatrixToComplex (queryKey (Y₀ i)) := he₀
  refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (commutator_congr_of_bounded_expansion ha₀ hSpecAux he₀) (PureShimuraBounds2.M.large_primes_forall_index fun q : _ × _ => PureShimuraBounds2.M.large_primes_mem_valuation (c := e.map Complex.ofRealHom q.1 q.2) (al q.1 q.2)))
    fun p V _ _ ⟨a, b⟩ N U c x hMem hSpan => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.eq_zero_of_ad_eq_zero D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ permutationTags (e.col k)) (g := 0) ?_ i
    rw [L.ad_mul_vec_antisymm, neg_eq_zero, ← mulVec_single_one]
    have := (hNonneg.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact hSpan y h
    | zero => rw [show permutationTags (0 : Vec2 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.ad_zero, zero_mulVec]
    | add s t _ _ h h' => rw [show permutationTags (s + t) = permutationTags s + permutationTags t from funext fun _ => Complex.ofReal_add _ _, L.ad_add, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show permutationTags (s • t) = (s : ℂ) • permutationTags t from funext fun _ => Complex.ofReal_mul _ _, L.ad_smul, smul_mulVec, h, smul_zero])
  have hMemAux := mulVec_mem_of_entries_mem (intMatrix_entry_mem U) hMem
  refine ⟨ratCastComplexMatrix (intCastRatMatrix U) *ᵥ x - e.map Complex.ofRealHom *ᵥ ratCastComplexMatrix (intCastRatMatrix U) *ᵥ x, fun i => sub_mem (hMemAux i) (mulVec_mem_of_entries_mem (fun i k => b (i, k)) hMemAux i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), Datum2.complexAdjoint, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ permutationTags y = permutationTags y from
      (L.complexify_mulVec2 e y).symm.trans (congrArg permutationTags (hNonneg.1 y h)), sub_self]
  · have := neg_mem (mulVec_mem_ideal_of_matrix_mem (a N U c) hMem i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (ratCastComplexMatrix (intCastRatMatrix U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem galois_level_congruence_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hGround3 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (hRelation3 : GoodReductionBound2) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) : PureShimuraBounds2.M.GaloisActionLevelCongruence (PureShimuraBounds2.hxPolar ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, hM0Pos, is, _, _⟩ := z₀.to_combined_input
  have := hGround3.selectCoordinateBlock z₀.sd.1
  refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (fiber_centralizer_quantitative hIdempotentExists en z₀.sd) (size2 D C M T o m R z₀).2.1) fun p V hp _ ⟨cm, size2⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', hEq, -⟩ := size2 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ y y' u k).1
  have hNPPos := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have hMNPPos : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 hNPPos
  have hPos := Nat.mul_pos M0 hMNPPos
  have hDvdProp : ∀ {σ y y' u} R, C.GaloisCompatibleData σ y y' u → 0 < R → p ^ j ∣ R → fiberTranslationCentralizer V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => sameValueAt_of_dvd d (eq_zero_of_posDef_conj D C _ _ _ _ k z c R r)
  have hBoundAux := fun {γ β g g' f} => change_support_weight_bound (γ := γ) (β := β) (g := g) (g' := g') (f := f) hRelation3 is M0 hM0Pos k a hMNPPos
    (fun g γ h e => (l g).2 ⟨γ, level_bound h, e⟩) hEq.2.1
  have fx : ∀ f, Ψ f ∈ T.fixedPoints A ↔ f ∈ T.fixedPoints A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (indicatorWeight is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (indicatorWeight is).1 hg'
    obtain ⟨β, hβ, c⟩ := exists_congr_twist_of_positiveValues k hPos hM0Pos (Dvd.intro _ rfl) hγ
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
    have co := (wf.action_entry_compatible _ _ hPos d).1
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
    obtain ⟨β, hβ, c⟩ := exists_congr_twist_of_positiveValues k (Nat.mul_pos M0 q') hM0Pos (Dvd.intro _ rfl) hM
    obtain ⟨b, hMemB5⟩ := exists_preimage_of_mem_congruence o hβ
    exact Ψ.injective ((change_support_weight_bound hRelation3 is M0 hM0Pos k a q' (fun g γ h => hQ g γ (roundedWeight_le_scaled (Dvd.intro _ rfl) h)) inf_le_left hM hβ e hMemB5 c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, mem_grading_of_conj_congr d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (hDvdProp _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, hMemB5⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := roundedWeight_le_scaled (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := exists_congr_twist_of_positiveValues k' hPos hM0Pos (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := exists_preimage_of_mem_congruence o hγ
    have := r g ((l g).2 ⟨γ, mem_grading_of_conj_congr (Dvd.intro_left _ rfl) (wf.inv _ hPos).1 c (hDvdProp _ k hPos ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← hBoundAux hγ hM eg e (congr_conj_symm_of_inv (wf.inv _ hPos).1 (wf.inv _ hPos).2 c) r (this.symm ▸ r), this]
end PureShimura2.Lattice3.GoodParams
