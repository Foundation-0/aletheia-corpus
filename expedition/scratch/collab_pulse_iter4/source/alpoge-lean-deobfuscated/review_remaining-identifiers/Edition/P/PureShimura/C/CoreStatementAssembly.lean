/- Reading edition
Combines the core hypotheses, including periodicity, torsion generation, subdomain data
and size bounds, into the final core conclusion for the iterated growth function. It also
builds compatible idempotent projections from periodic data.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.G.GeneralPositionDescentIntertwining

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.GeneralPos
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.Lattice3.Q (bounded_mul6)
open PureShimura2.LT.A (B)
open PureShimura2.LinearGroup (weights5 queryKey int_cast_mulVec_rat IsKilledByAd)
open PureShimura2.normProduct (isAdaptedTripleBlock ratMatrixToComplex)
open PureShimura2.Top.KernelBound (ker_ratCast_eq_bot)
variable {Φ : ℕ → ℕ} {S : Scheme2}
theorem exists_adapted_projector (hIdempotentExists : PureShimuraBounds2.M.AlgebraicIdempotentExists Φ) {D : Datum2} {R : ℕ} (s : PureShimuraBounds2.isBoundedDatum D R) :
    ∃ E, IsAdCompatible D E ∧ (∀ x, isPrimrecApproximation D x ↔ E *ᵥ x = x) ∧ PureShimuraBounds2.M.setB (Φ R) fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, hE⟩ := scaleFactor5.SpanProjection.ex D
  obtain ⟨sq, hSqSpec, -⟩ := scaleFactor5.SpanProjection.flip_conjugate_holds D e hE
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have hPermTags : ∀ y, r e *ᵥ permutationTags y = permutationTags (e *ᵥ y) := fun y => (complexify_mulVec2 e y).symm
  replace hSqSpec : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := hSqSpec
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, ad_sub, (hSqSpec x).1, (hSqSpec x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_forall fun i => PureShimuraBounds2.M.valData_forall fun j => PureShimuraBounds2.M.valData_mem ((hIdempotentExists D R e s hE).1 i j)) fun p v _ h i j =>
      sub_mem (one_entry_mem v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [Datum2.complexAdjoint, ← hE.1 y t, ← hPermTags, ← (hSqSpec _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (hSqSpec x).2, ← mulVec_mulVec, show (Pi.single i 1 : Vec2 D.n ℂ) = permutationTags (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [permutationTags, q], hPermTags, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (h y t))) (hE.2 _).1
theorem core_conclusion_of_inputs (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound Φ) (pc : LinearGroup.hasSizeBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) (progression2 : BoundedWeightEigenbasis) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound Φ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality Φ S) (hIdempotentExists : PureShimuraBounds2.M.AlgebraicIdempotentExists Φ)
    (torsionGen : PureShimuraBounds2.M.PrimeToPTorsionGeneration Φ) (sub : PureShimuraBounds2.M.ExistsBoundedSubdomainData Φ) (rc : PureShimuraBounds2.M.BasepointFrobInertiaSpec Φ S) (splitReduction : PureShimuraBounds2.M.BasepointGaloisMatrixCongruence Φ S) : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence (PureShimuraBounds2.hxPolar Φ) S := by
  rintro D C c 𝔱 R - hSpec
  have ch := g.selectCoordinateBlock hSpec.1.1
  have nR : D.n ≤ R := hSpec.1.2.1.1
  have b := hSpec.2.1
  obtain ⟨d, d1, d0, G⟩ := torsionGen D c 𝔱 R hSpec
  obtain ⟨E, ce, kl, hEntriesMem2⟩ := exists_adapted_projector hIdempotentExists hSpec.1
  choose D₁ baseIndex10 φ z l s _ using fun U : {U // isAdaptedTripleBlock c 𝔱 U} => sub D c 𝔱 R hSpec U U.2
  have mk := PureShimuraBounds2.M.valData_forall fun U => PureShimuraBounds2.M.valData_mono_imp (fieldInput2.smul_up_eq_self (Φ (Φ R))) (fun p v _ h σ t =>
    (toPoint2 (D₁ U) _ 3 (Φ R) (s U).1 PureShimuraBounds2.M.logT_three2 (progression2 _ _ _ (l U).one.1.1).1 (s U).2.2.1 σ (h σ t)).2.1) le_rfl
  have r := fun U => rc _ _ _ _ (l U).one.1 rfl (s U)
  have o : harm D.L (1 : SquareMatrix D.n ℚ) ∧ ∀ a, IsKilledByAd D c a → ratMatrixToComplex 1 *ᵥ LT.A.ratVecToComplex a = LT.A.ratVecToComplex a := ⟨fun x => by simp, fun a _ => by rw [rat_cast_single_one, one_mulVec]⟩
  have a := PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and mk hEntriesMem2) (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_coprime d0) (PureShimuraBounds2.M.valData_coprime three_pos))
  refine ⟨⟨PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and a (PureShimuraBounds2.M.valData_of_large_primes (PureShimuraBounds2.M.large_primes_valid_act g (Φ R) D.n d0))) (PureShimuraBounds2.M.valData_forall fun U => (r U).1))
      (fun p v hp ⟨⟨⟨⟨mk, hEntriesMem2⟩, dp, _⟩, al⟩, h⟩ M hMPos σ u F m => charactersAgreeOn_of_descent hp b G dp m ce kl hEntriesMem2 o.1 o.2 (mul_pos hMPos.1 d0) fun U t => ?_) (by omega),
    PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_forall fun U => (r U).2) (PureShimuraBounds2.M.splitData_hypothesis (Φ (Φ R)))) (PureShimuraBounds2.M.valData_to_split_alias a))
      (fun p v hp ⟨⟨h, sp⟩, ⟨mk, hEntriesMem2⟩, dp, hProp⟩ M j hM => ?_) (by omega)⟩,
    PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_forall fun U => splitReduction _ _ _ _ (l U).one.1 rfl (s U)) (PureShimuraBounds2.M.valData_to_split_alias a))
      (fun p v hp ⟨h, ⟨mk, _⟩, dp, _⟩ σ u π F m e => normExponent hp b G dp m ?_ fun U t => ?_) (by omega)⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, sameValueAt_intertwine (l _) overflow_le_bucket_capacity height_bound_of_offdiag pc m₁ m (by simpa using ⟨hMPos.1, d0⟩), h _ _ (mem_validAct_of_le hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (ker_ratCast_eq_bot (l ⟨U, t⟩).ignoreExtra.2.1))) (bounded_mul6 hMPos al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using hM))) d0
    have hMulPos := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => charactersAgreeOn_of_descent hp b G dp m ce kl hEntriesMem2 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      charactersAgreeOn_of_descent hp b G dp m ce kl hEntriesMem2 ty.1.choose_spec.2.1.1 (fun _ => fixes_of_compatible hp hProp b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, sameValueAt_intertwine (l _) overflow_le_bucket_capacity height_bound_of_offdiag pc m₁ m hMulPos, (h ⟨U, t⟩ _ j (hM.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨sp, F⟩)
      obtain ⟨δ₁, t₁, e⟩ := upper_companion (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, sameValueAt_intertwine (l _) overflow_le_bucket_capacity height_bound_of_offdiag pc m₁ m hMulPos, (h ⟨U, t⟩ _ j (hM.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, sameValueAt_intertwine (l _) overflow_le_bucket_capacity height_bound_of_offdiag pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end PureShimura2.Lattice3.GeneralPos
