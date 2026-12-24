/- Reading edition
Gives a finite coloring detecting congruences modulo m in the r-integral ring, shows
elements fixed by all embeddings are rational, and combines these with integral lifts to
derive an extension statement.
-/

import P.PureShimura.S.SymmetricSquareCentralizerLifting
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.X
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.ModPFrobenius NumberField
open normProduct (IsBoundedIsogeny Eqv queryKey ratMatrixToComplex)
open PairingBoxLowerBound (pIntegralClosure map8)
variable {r m : ℕ} (K : TriBits) [FiniteDimensional ℚ K]

theorem upper_companion (p : r.Prime) (z : 0 < m) : ∃ (F : Type) (_ : Finite F) (c : ℂ → F), ∀ x ∈ K, ∀ y ∈ K, x ∈ pIntegralClosure ℂ r → y ∈ pIntegralClosure ℂ r → c x = c y →
    (x - y) / m ∈ pIntegralClosure ℂ r := by
  haveI : NumberField K := {}
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  choose! t h using fun x (a : x ∈ K ∧ x ∈ pIntegralClosure ℂ r) => show ∃ t : 𝓞 K, (x - (t : K)) / m ∈ pIntegralClosure ℂ r by
    obtain ⟨a, k, b⟩ := a
    obtain ⟨e, s, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' r p.one_lt.ne'
    obtain ⟨u, v, w⟩ := (Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 q)).pow_left (m := k)
    refine ⟨⟨⟨_, mul_mem (intCast_mem K u) (mul_mem (pow_mem (natCast_mem K r) k) a)⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
      Subtype.val_injective).1 ((isIntegral_intCast u).mul b)⟩, k + e, ?_⟩
    convert (isIntegral_intCast v).mul b using 1
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [← mul_div_assoc, div_eq_iff m0]
    change _ * (x - u * (r ^ k * x)) = _
    simp at w ⊢
    linear_combination -r ^ (k + e) * x * w
  refine ⟨_, Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simp [z.ne']), fun x => Ideal.Quotient.mk _ (t x),
    fun x a y b a' b' e => ?_⟩
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have e := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) e
  convert add_mem (sub_mem (h x ⟨a, a'⟩) (h y ⟨b, b'⟩)) (show ((s : K) : ℂ) ∈ pIntegralClosure ℂ r from ⟨0, by
    simpa using map_isIntegral_int K.val s.isIntegral_coe⟩) using 1
  simp at e
  field_simp; linear_combination e
theorem embed2 : ∃ τ : (K →ₐ[ℚ] ℂ) → ℂ →+* ℂ, ∀ x ∈ K, (∀ ι, τ ι x = x) → ∃ q, Rat.castHom ℂ q = x := by
  haveI : NumberField K := {}
  choose τ h using fun ι : K →ₐ[ℚ] ℂ => Siegel2.ValuationGaloisDescent.isAut_of Siegel2.F.complex_extensions_and_independence K.toSubfield (Siegel2.ValuationGaloisDescent.countable_of_algebraic2 _ fun _ => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base K) ι.toRingHom
  refine ⟨fun ι => τ ι, fun x a e => ⟨Algebra.trace ℚ K ⟨x, a⟩ / Fintype.card (K →ₐ[ℚ] ℂ), ?_⟩⟩
  rw [map_div₀, show Rat.castHom ℂ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun ι _ => show ι ⟨x, a⟩ = x from (h ι ⟨x, a⟩).symm.trans (e ι)]
  simp [Module.finrank_pos.ne']

theorem ext (hBaseRep2 : ExistsBoundedBaseRep) (isFormula_set_eq : UnitSquareRootsGenerateFiniteField) (progression2 : BoundedWeightEigenbasis) : ResiduePowerLifting := by
  intro D c 𝔱 U D₁ hInput φ z r M f p q M0
  obtain ⟨K, d, _, d0, h⟩ := exists_integral_lift_of_level_one f hBaseRep2 isFormula_set_eq p q
  choose! g g1 g2 hComp10 hComp11 using h
  obtain ⟨F, _, cl, hc⟩ := upper_companion K p (mul_pos M0 (mul_pos d0 d0))
  obtain ⟨τ, hτ⟩ := embed2 K
  obtain ⟨-, -, e, -, he⟩ := progression2 D c 𝔱 f.one.2.1
  have i := fun α a => (mem_closure_properties (g1 α a)).2.1
  have st := ad_span_mem_of_rat_generators (W := degreeBlock U) fun v a x b => Submodule.subset_span ⟨_, f.one.2.2.1.1.2.1 x b v a, rfl⟩
  have hSpanLemma := ad_span_mem_of_rat_generators (W := degreeBlock U) fun v a x b => Submodule.subset_span ⟨_, (ad_mul_vec_antisymm x v).symm ▸ neg_mem (f.one.2.2.2.1 v a x b), rfl⟩
  have hPerIota := fun ι α a => map_mem_unipotentClosure (g1 α a) (τ ι) fun x m => by
    obtain ⟨x, rfl⟩ := pieceRange f ▸ m
    exact pieceRange f ▸ ⟨τ ι ∘ x, .trans (by simp [Function.comp_def]) (modularAction (τ ι) (φ.map Int.cast) x)⟩
  let cs := fun α => (fun ι => (g α)⁻¹ * (g α).map (τ ι), fun i j => cl (d * g α i j))
  have fin : (cs '' {α | PrimePowerDegreeLevelOne D₁ r 3 α}).Finite := ((Set.Finite.pi' fun _ => finite_diagonal_fixing_expClosure (L := D.L) (W := PureShimura2.degreeBlock U) e).prod Set.finite_univ).subset (by
    rintro _ ⟨α, a, rfl⟩
    refine ⟨fun ι => ?_, trivial⟩
    have m := mul_mem (mem_closure_properties (g1 α a)).2.2.1 (hPerIota ι α a)
    have u : (g α)⁻¹ * (g α).map (τ ι) * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) := by
      have := congrArg (·.map (τ ι)) (g2 α a)
      simp only [Matrix.map_mul, map_map, Function.comp_def, map_intCast, map_ratCast] at this
      rw [Matrix.mul_assoc, this, ← g2 α a, nonsing_inv_mul_cancel_left _ _ (i α a)]
    dsimp only [cs]
    generalize (g α)⁻¹ * (g α).map (τ ι) = w at m u
    have u' : ∀ x ∈ PureShimura2.degreeBlock U, w *ᵥ x = x := fun x m => by
      obtain ⟨x, rfl⟩ := pieceRange f ▸ m
      exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) u)
    refine ⟨m, u', fun j => (he j).2 w (mem_closure_properties m).1 fun y k => ?_⟩
    obtain ⟨v, b⟩ := pieceRange f ▸ mulVec_sub_mem_of_ad_mem m st y (hSpanLemma y k)
    rw [← sub_eq_zero, ← b, eq_zero_of_ad_eq_zero D₁.mem (x := v) (mulVec_injective (funext fun x => eq_zero_of_mulVec_eq_zero
      (M := (Int.castRingHom ℂ).mapMatrix (φᴴ * φ)) (fun o => ?_) ?_ |>.trans (zero_mulVec x).symm)), map_zero]
    · obtain ⟨v, v0, o⟩ := exists_mulVec_eq_zero_iff.2 (Int.cast_eq_zero.1 ((RingHom.map_det _ _).trans o))
      exact v0 (f.ignoreExtra.2.1 (((conjTranspose_mul_self_mulVec_eq_zero φ v).1 o).trans (mulVec_zero _).symm))
    have k' : φ.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ PureShimura2.degreeBlock U := pieceRange f ▸ ⟨x, rfl⟩
    have := (mem_closure_properties m).1.monoElt y (φ.map Int.cast *ᵥ x)
    rw [u' _ k', u' _ ((ad_mul_vec_antisymm y _).symm ▸ neg_mem (hSpanLemma y k _ k')), eq_comm, ← sub_eq_zero, ← sub_mulVec, ← ad_sub, ← b, mulVec_mulVec,
      mulVecLin_apply, ← map_mul_ad_eq_ad_mulVec_mul f, ← mulVec_mulVec] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← mulVec_mulVec, Int.coe_castRingHom, this, mulVec_zero])
  have key : ∀ s t, PrimePowerDegreeLevelOne D₁ r 3 s → PrimePowerDegreeLevelOne D₁ r 3 t → cs s = cs t → ∃ α : SquareMatrix D.n ℚ, α.map (Rat.castHom ℂ) = g s * (g t)⁻¹ ∧
      g s * (g t)⁻¹ ∈ PairingBoxLowerBound.CellAssignment D.L ℂ (D.lieCenter U) r M ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s ∧
      (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ β, α * β = 1 → D.Hom D α := fun s t a b u => by
    obtain ⟨u, u'⟩ := Prod.ext_iff.1 u
    have m := mul_mem (g1 s a) (mem_closure_properties (g1 t b)).2.2.1
    choose α hα using fun x y => hτ _ (show (g s * (g t)⁻¹) x y ∈ K by simpa using mul_mem (hComp10 s a).1 (hComp10 t b).2 x y) fun ι => pairEntry
      (show (g s * (g t)⁻¹).map (τ ι) = _ from ((isUnit_iff_isUnit_det _).2 (mem_closure_properties (hPerIota ι t b)).2.1).mul_right_cancel (by
        rw [← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (i t b), mul_assoc, ← show _ * _ = (g t)⁻¹ * _ from congrFun u ι,
          mul_nonsing_inv_cancel_left _ _ (i s a)])) x y
    replace hα : (of α).map (Rat.castHom ℂ) = _ := Matrix.ext hα
    generalize of α = α at hα
    have w : α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s := map_injective (Rat.castHom ℂ).injective (by
      simp only [Matrix.map_mul, hα, map_map, Function.comp_def, map_intCast]
      erw [Matrix.mul_assoc, ← g2 t b, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (i t b), g2 s a]; rfl)
    have k := fun α a x y => mul_mem (natCast_mem K d) (show g α x y ∈ K by simpa using (hComp10 α a).1 x y)
    refine ⟨α, hα, ⟨(mem_closure_properties m).1, fun x n => fixes_span_of_mem_framework m _ (Submodule.subset_span ⟨x, n, cast_ratVec_eq_comp_castHom x⟩), _, ?_, mul_mem9 (A := ((M * (d * d) : ℕ) : ℂ)⁻¹ •
      (d : ℂ) • (g s - g t)) (fun x y => ?_) (hComp11 t b).2⟩, w, fun x n => ?_, fun β o => ?_⟩
    · rw [smul_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show (_ * _ : ℂ) = 1 by
        have := Nat.cast_ne_zero (R := ℂ).2 M0.ne'; have := Nat.cast_ne_zero (R := ℂ).2 d0.ne'; push_cast; field_simp, one_smul, sub_mul,
        mul_nonsing_inv _ (i t b), add_sub_cancel]
    · convert hc _ (k s a x y) _ (k t b x y) ((hComp11 s a).1 x y) ((hComp11 t b).1 x y) (congrFun₂ u' x y) using 1
      simp [div_eq_inv_mul, mul_sub]
    · obtain ⟨π, o⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := mulVec_mem_of_stable m st _ (Submodule.subset_span ⟨x, n, cast_ratVec_eq_comp_castHom x⟩)
      rw [← hα, modularAction] at this
      convert mem_rationalSpan_iff_forall_functional.1 this π using 1
      exact funext fun j => (LinearMap.congr_fun o _).symm
    have hm := LinearGroup.SpecialPointFixing.isHom_intMatrixToReal _ (hα ▸ (mem_closure_properties m).1)
    have y : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
    refine ⟨hm, fun _ => scaleFactor5.SpanProjection.restrictedStabilizer (map8 (Rat.castHom ℝ) hm) ((ratMatrixToReal_mul α β).symm.trans ((congrArg realMatrix o).trans realMatrix_one))
      (f.ignoreExtra.1.mem _ (b.1.choose_spec.2.1.2 _ y)) (Set.mem_of_eq_of_mem ?_ (f.ignoreExtra.1.mem _ (a.1.choose_spec.2.1.2 _ y)))⟩
    have : permutationTags (realMatrix α *ᵥ z) = permutationTags z := (complexify_mulVec2 _ _).trans ((congrArg (· *ᵥ permutationTags z) ((Matrix.ext fun _ _ => Complex.ofReal_ratCast _).trans hα)).trans
      (sub_eq_zero.1 (mulVec_sub_mem_of_ad_mem (W' := ⊥) m (by simp) _ fun x n => by
        obtain ⟨x, rfl⟩ := pieceRange f ▸ n
        have := congrArg (·.map Complex.ofRealHom) f.ignoreExtra.1.lieCenter.1
        simp only [Matrix.map_mul, realMatrix, map_map, Function.comp_def, map_intCast, Rat.cast_intCast, Matrix.map_zero _ (map_zero _)] at this
        erw [ad_mul_vec_antisymm, mulVec_mulVec, ad_complexify, this, zero_mulVec, neg_zero]; rfl)))
    change realMatrix α *ᵥ (_ *ᵥ realMatrix t *ᵥ _ + z) = _ *ᵥ realMatrix s *ᵥ _ + z
    rw [mulVec_add, show realMatrix α *ᵥ z = z from funext fun j => Complex.ofReal_injective (congrFun this j), mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, w]
  refine ⟨_, fin.image (Function.invFunOn cs {α | PrimePowerDegreeLevelOne D₁ r 3 α}), fun s a => ⟨_, ⟨_, ⟨s, a, rfl⟩, rfl⟩, ?_⟩⟩
  obtain ⟨b, u⟩ := Function.invFunOn_pos (f := cs) (s := {α | PrimePowerDegreeLevelOne D₁ r 3 α}) ⟨s, a, rfl⟩
  obtain ⟨α, a1, a2, a3, hKeyAux, hAlphaKey⟩ := key _ _ a b u.symm
  obtain ⟨β, hScaledNOneLe, hNOneLeCapacity, -, -, hBetaKey⟩ := key _ _ b a u
  have hAlphaMulBeta : α * β = 1 := map_injective (Rat.castHom ℂ).injective (by
    simp only [Matrix.map_mul, a1, hScaledNOneLe, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (i _ b), mul_nonsing_inv _ (i _ a)])
  have hBetaMulAlpha := mul_eq_one_comm.1 hAlphaMulBeta
  obtain ⟨-, c2, finiteness_branch_of_auxiliary_results⟩ := PairingBoxLowerBound.congruence_member_rational_properties M0 (a1 ▸ a2)
  obtain ⟨j, ⟨A, finiteness_branch_of_auxiliary_results, hBranchSpec⟩, -, -, hTwiceWidthBound⟩ := (finiteness_branch_of_auxiliary_results.and (PairingBoxLowerBound.congruence_member_rational_properties M0 (hScaledNOneLe ▸ hNOneLeCapacity)).2.2).exists
  exact ⟨b, α, ⟨⟨⟨j, pow_pos p.pos j, hAlphaKey _ hAlphaMulBeta, β, hBetaKey _ hBetaMulAlpha, hBetaMulAlpha, hAlphaMulBeta, fun x y => ⟨hBranchSpec x y, hTwiceWidthBound y x⟩⟩, j, A, finiteness_branch_of_auxiliary_results⟩, hKeyAux, c2⟩, a3⟩

end PureShimura2.Lattice3.X
