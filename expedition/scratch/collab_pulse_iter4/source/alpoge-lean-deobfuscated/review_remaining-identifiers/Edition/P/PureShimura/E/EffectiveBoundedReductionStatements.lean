/- Reading edition
Proves effective versions of basepoint Frobenius, inertia, split-prime Hecke and
local-lift statements, with explicit height bounds tracked by an iterated bound function,
plus bounded dual coordinates for algebraic bases.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.F.FixedPointGaloisCompatibility

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j n : ℕ} {v : Place2 p} {V : ValuationSubring ℂ}
theorem exists_projector {ℱ : ℕ → ℕ} (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) {D : Datum2} {R₀} (s₀ : PureShimuraBounds2.isBoundedDatum D R₀) : ∃ E, KernelProjector D E ∧ PureShimuraBounds2.M.setB (ℱ R₀) fun _ v => IsEquivariantProjection v E := by
  obtain ⟨e, hElementCondition, al, cm, -⟩ := hIdempotentExists D
  obtain ⟨sq, hSquareAux, -⟩ := e2 D e hElementCondition
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have hComplexMapMulVec : ∀ y, r e *ᵥ permutationTags y = permutationTags (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace hSquareAux : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := hSquareAux
  obtain ⟨k, a, Z, a1, hOneLeZ2, hZSpec⟩ := (en D R₀ e s₀ hElementCondition).2
  replace hZSpec : r e = ∑ i, a i • ratMatrixToComplex (queryKey (Z i)) := hZSpec
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_forall fun i => PureShimuraBounds2.M.valData_mem (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [hZSpec]; exact sum_mem fun i _ => mem_integralMatrices_iff.2 fun s t => mul_mem (h i) (mem_integralMatrices_iff.1 (intCast_mem_integralMatrices _) s t)), fun C σ y y' u j N m hPos13 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [Datum2.complexAdjoint, ← hElementCondition.1 y t, ← hComplexMapMulVec, ← (hSquareAux _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (hSquareAux x).2, ← mulVec_mulVec, show (Pi.single i 1 : Vec2 D.n ℂ) = permutationTags (Pi.single i 1) from
      funext fun s => by simp [permutationTags, Pi.single_apply, apply_ite], hComplexMapMulVec, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ permutationTags w = 0) (fun y t => by rw [ad_mul_vec_antisymm, neg_eq_zero]; exact h y t)
      (by rw [show permutationTags 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show permutationTags (w + w') = permutationTags w + permutationTags w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show permutationTags (c • w) = (c : ℂ) • permutationTags w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (hElementCondition.2 _).1
  · obtain ⟨β, -, -, b⟩ := exists_inverse_denomIso h
    have := congrArg r (cm (realMatrix α) ⟨⟨isUnit_det_of_right_inverse ((ratMatrixToReal_mul α β).symm.trans (by rw [b]; exact realMatrix_one)),
      hasHomogeneousRepresentation_map (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (realMatrix α) = ratMatrixToComplex α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, hZSpec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (Db v j) (fun _ _ => Db.add) pDivisible_zero fun i _ => ((pDivisible_sub_of_congr (sameValueAt_of_dvd c (sameValueAt_symm
      (eq_zero_of_posDef_conj D C σ y y' u m _ (hOneLeZ2 i) N hPos13)))).mul_left3 (B := a i • 1) (mem_integralMatrices_iff.2 fun s t => mul_mem (h i) (mem_integralMatrices_iff.1 (one_mem _) s t))).of_dist_le2 ?_
    rw [intMatrixToRat_mul, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
end PureShimura2.Lattice3.Q
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j e : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g g' : T.G}
  {γ γ' : IntGL D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {E : SquareMatrix D.n ℂ} {c y y' : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n}
theorem galois_fixed_field_fixes_point {S R} (z₀ : PureShimuraBounds2.M.Z S R o C 3 m) (σ : ℂ ≃+* ℂ) (f : ∀ a ∈ PureShimuraBounds2.M.boundedAlgField R, σ a = a) (x' : T.X) (k : m.CoordinatesIn (PureShimuraBounds2.M.boundedAlgField R) x') : GaloisCompatibleAt C o m x' σ :=
  ⟨fun i => f _ (k i), fun y y' u n => by
    simpa only [GroupAction2, rational_action_one, Matrix.one_mul, Matrix.mul_one] using z₀.positivePowerValues_transport σ y y' u f n (C.wf _ _ _ _ n).2.2.1⟩
theorem exists_basepoint_with_frobenius_lifts {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (inj : GoodPointStatement) (main_of_good_point_and_comparison : frobenius_lift_of_scaled_point) (hZero5 : hasFamilySizeWithAdvice) (t1 : DiagonalTorsionMultiplicative) (slotLabels : PureShimuraBounds2.M.BasepointFrobeniusLiftOnRatios ℱ S) (tor : PureShimuraBounds2.M.ConditionalRationalTorsionBound ℱ) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) {ρ : firstRadius D 𝔱} {R}
    (project2 : PureShimuraBounds2.M.upperThreshold ρ R) (z₀ : PureShimuraBounds2.M.Z S R o C 3 m) : ∃ x, o.pr x = D.y₀ ∧ PureShimuraBounds2.M.HasBoundedAlgCoords m (ℱ R) x ∧ (PureShimuraBounds2.M.setB (ℱ R) fun p v => TaggedIndex m v.V p ∧ m.MonomialRadical v.V ∧ m.CoordinateFamily v.V x) ∧
      PureShimuraBounds2.M.ExpansionTermIndex (ℱ (ℱ (ℱ R))) fun p v => ∃ δ, IsPrimrecBoundedIndex v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, IsGoodPoint4 m v.V (t • x) I τ → m.CoordinatesIn AlgNumbers (t • x) →
        ∃ s Φ, hBound6 m v.V p s δ Φ (t • x) I τ) ∧ ∀ (N : ℕ) j A, N.Coprime p → Enumerates2 v o (3 * N) j A → logT m A → m.EtaleIdentityChart v.V A := by
  have one := project2.1
  have := isGrowth.selectCoordinateBlock z₀.sd.1
  obtain ⟨d, x, _, d0, projectiveNumerator, xs, h⟩ := slotLabels D 𝔱 ρ C 3 T o m R project2 z₀
  have r' := xs.embed2
  refine ⟨x, projectiveNumerator, xs, PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_of_large_primes h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_hypothesis (ℱ R))
    (tor D _ 𝔱 (3 * d) (ℱ (ℱ R)) (project2.exists_model_with_given_periods z₀.sd).up (by positivity) (isGrowth.mul _))) (PureShimuraBounds2.M.valData_to_split (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_of_large_primes h) PureShimuraBounds2.M.valData_ne_three)
      ((size2 D C 3 T o m R z₀).2.2 _ 𝔱 (project2.exists_model_with_given_periods z₀.sd))))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, hStep16⟩, size2⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (of_integral_eigenbasis ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := exists_residue_field G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := main_of_good_point_and_comparison T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ degreeBlock 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ DiagonalTorsion v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [ad_zero]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using absoluteHeight_self D⟩, fun a _ => one_mulVec a, eqv_refl, fun y k l hIndexCondition a b => ?_⟩
        rw [ad_zero, zero_mulVec, eq_comm, smul_eq_zero_iff_left hIndexCondition, Int.cast_eq_zero] at a
        rw [rat_cast_single_one, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ hIndexCondition ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [ad_add, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp hStep16
          (of_integral_eigenbasis ρ.e (ρ.tor _) (w _)) (of_integral_eigenbasis ρ.e k.1.1 k.1.2) (of_dvd6 (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : IsPrimrecBoundedIndex v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • permutationTags D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.reduction_main2.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.CoordinateFamily v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact hZero5 T m v.V p G _ _ _ _ _ _ A B L (size2 N j A _ c l ty)
theorem basepoint_frob_inertia_effective {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (pairModel_property : isBoundedMeasurable2.KummerInertiaRootGeneration) (inj : GoodPointStatement) (main_of_good_point_and_comparison : frobenius_lift_of_scaled_point) (hZero5 : hasFamilySizeWithAdvice) (twisted_minor_bound_holds : factorial_power_intertwined_mod_subgroup) (t1 : DiagonalTorsionMultiplicative)
    (cnAux : CentralizerSimilitudeCongr) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) (hDim10 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S) (roots : PureShimuraBounds2.M.ExistsBoundedBaseRep ℱ) (slotLabels : PureShimuraBounds2.M.BasepointFrobeniusLiftOnRatios ℱ S) (tor : PureShimuraBounds2.M.ConditionalRationalTorsionBound ℱ) (unramBound : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S)
    (thirdBound : PureShimuraBounds2.M.GaloisActionLevelCongruence ℱ S) (cn : PureShimuraBounds2.M.CentralizerSimilitudeCongr ℱ) : PureShimuraBounds2.M.BasepointFrobInertiaSpec (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D C 𝔱 R one e₀ hSetup18
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have := hSetup18.1.2.1.1
  obtain ⟨ρ, project2⟩ := roots D 𝔱 R one hSetup18
  obtain ⟨T, o, m, z₀⟩ := hDim10.slotDegree e₀ hSetup18.1 PureShimuraBounds2.M.logT_three2
  have is := z₀.is
  obtain ⟨x, projectiveNumerator, xs, h1, h2⟩ := exists_basepoint_with_frobenius_lifts isGrowth inj main_of_good_point_and_comparison hZero5 t1 slotLabels tor size2 project2 z₀
  have r := xs.embed2
  have rK : m.CoordinatesIn (PureShimuraBounds2.M.boundedAlgField (ℱ (ℱ R))) x := xs.hFirstCoord2
  have fx := galois_fixed_field_fixes_point (R := (ℱ (ℱ R))) z₀.up
  obtain ⟨E, P, h3⟩ := exists_projector hIdempotentExists e2 eq_zero_of_posDef_conj en hSetup18.1
  have h := PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and h1 h3) (PureShimuraBounds2.M.valData_and (unramBound.smul_up_eq_self (ℱ (ℱ R))) PureShimuraBounds2.M.valData_ne_three)) (PureShimuraBounds2.M.valData_and (size2 D C 3 T o m _ z₀).2.1 (thirdBound D C 3 T o m _ z₀))
  choose N₀ hPos13 cm using fun g : T.G => cnAux D 3 _ three_pos dvd_rfl (finiteIndex m m g).factorial_pos one.2.1
  obtain ⟨N₁, _, hLevelCondition, c1⟩ := cn D 3 R hSetup18.1 PureShimuraBounds2.M.logT_three2 one.2.1
  have hFactorialAtOne : (finiteIndex m m 1).factorial = 1 := by
    rw [finiteIndex, map_one, show m.Γ.comap (1 : MulAut T.G).toMonoidHom = m.Γ from rfl, Subgroup.relIndex_self]; rfl
  rw [← projectiveNumerator] at h2 ⊢
  refine ⟨PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_and h (PureShimuraBounds2.M.valData_of_large_primes (PureShimuraBounds2.M.large_primes_valid_act isGrowth (ℱ R) D.n hLevelCondition))) ?_, PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.valData_to_split h) (PureShimuraBounds2.M.splitData_and h2 (PureShimuraBounds2.M.splitData_hypothesis (ℱ (ℱ R))))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, hStep16⟩, size2, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u n).1
    obtain ⟨A, l, L, finiteIndex, -⟩ := size2 _ 0 (coprime_of_mem hp (bounded_mul6 a al))
    have := (c1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using absoluteHeight_self D) (by rw [map_one]; exact eqv_refl) hStep16 wf (eq_zero_of_posDef_conj D C σ _ _ u n)).1 M a.1
      (hFactorialAtOne.subst (motive := fun e => HasBoundedDuplicationModel v 3 e (M * N₁) 0 (o.mat 1) u) <| exists_dominated_config P i twisted_minor_bound_holds is G cp mk (base_case inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x rK) n (coprime_of_mem hp (bounded_mul6 a al)) l L
        (pairModel_property T m v.V p G A L (finiteIndex rfl (bounded_mul6 a al))))
    exact ⟨by simpa using this, castMatrix_one3 (n := D.n) ▸ adapted_level_zero P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, hStep16⟩, size2, mk⟩, ⟨δ, ty, b, intervalProjection2⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, hBound6 m v.V (p ^ e) s g Φ x I τ → IsBoundedIsogeny D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, BoundedGraphInput v.V (p ^ e) σ → ∀ a ∈ PureShimuraBounds2.M.boundedAlgField (ℱ (ℱ R)), σ a = a) → SameCoset v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, hPNotDvdCofactor⟩ := Nat.exists_eq_pow_mul_and_not_dvd (hPos13 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → HasBoundedDuplicationModel v 3 (finiteIndex m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := size2 N j c; exists_dominated_config P i twisted_minor_bound_holds is G cp mk B F (fx σ (f σ F) x rK) n c l L (intervalProjection2 N j A c l L)
    have := cm g p v w N₁ k _ u u' hp hPNotDvdCofactor hk ev hStep16 wf (eq_zero_of_posDef_conj D C σ _ _ u n)
    exact (agree_iff_eqv_and_adapted P i hp (pos_of_coprime_prime hp a) (action_entry_compatible n)).2 ⟨this.1 M (pos_of_coprime_prime hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have hKeyAtZero := key 0 _ _ _ 0 (base_case inj G t r) (by simpa using absoluteHeight_self D) (by rw [map_one]; exact eqv_refl) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using hKeyAtZero, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (projectiveNumerator ▸ one.1 : IsAdaptedSelfCentralizingSubspace D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp hStep16 cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)
end PureShimura2.Lattice3.Q
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j e : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g g' : T.G}
  {γ γ' : IntGL D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {E : SquareMatrix D.n ℂ} {c y y' : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n}
open PureShimura2.normProduct (LocalAlgebraicChart IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible)
theorem exists_effective_reduction_data {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (mk : PureShimuraBounds2.M.GaloisActionLevelCongruence ℱ S) {R}
    (z₀ : PureShimuraBounds2.M.Z S R o C 3 m) : ∃ E, PureShimuraBounds2.M.setB (ℱ R) fun _ v => consistentBlockSum C o m E v := by
  obtain ⟨-, -, is, _, _⟩ := z₀.to_combined_input
  have := isGrowth.selectCoordinateBlock z₀.sd.1
  obtain ⟨E, P, h⟩ := exists_projector hIdempotentExists e2 eq_zero_of_posDef_conj en z₀.sd
  exact ⟨E, PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and h (PureShimuraBounds2.M.valData_of_large_primes (PureShimuraBounds2.M.large_primes_valid_act isGrowth R D.n three_pos))) (exists_model_with_given_periods D C 3 T o m R z₀).2)
    (PureShimuraBounds2.M.valData_and (size2 D C 3 T o m R z₀).2.1 (mk D C 3 T o m R z₀))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
theorem special_point_frobenius_fixed {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S) {R} (z₀ : PureShimuraBounds2.M.Z S R o C 3 m) (xs : PureShimuraBounds2.M.HasBoundedAlgCoords m R x) (cm : D.IsSpecialPoint (o.pr x))
    (cs : PureShimuraBounds2.hasBoundedCoords ℝ R (o.pr x)) : (PureShimuraBounds2.M.setB (ℱ (ℱ R)) fun _ v => ∀ σ, BoundedGraphInput v.V 1 σ → StronglyGaloisFixed C o m x σ) ∧ PureShimuraBounds2.M.ExpansionTermIndex (ℱ (ℱ R)) fun p v => ∀ σ, BoundedGraphInput v.V p σ → StronglyGaloisFixed C o m x σ := by
  have := isGrowth.selectCoordinateBlock z₀.sd.1
  have rK : m.CoordinatesIn (PureShimuraBounds2.M.boundedAlgField (ℱ R)) x := xs.hFirstCoord2
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ PureShimuraBounds2.M.boundedAlgField (ℱ R), σ a = a) → StronglyGaloisFixed C o m x σ := fun σ f => by
    have a := toPoint2.at z₀.eq z₀.sd z₀.affineLineGrading cm cs σ f
    have b := galois_fixed_field_fixes_point z₀.up σ f
    refine ⟨a.1, a.2.1, b x rK, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.hOneLeZ2 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ PureShimuraBounds2.M.boundedAlgField (ℱ R))) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (rK i)) (rK l))
  exact ⟨PureShimuraBounds2.M.valData_mono_imp (fieldInput2.smul_up_eq_self (ℱ R)) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.valData_to_split (fieldInput2.smul_up_eq_self (ℱ R))) (PureShimuraBounds2.M.splitData_hypothesis (ℱ R))) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem split_prime_hecke_effective {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (pairModel_property : isBoundedMeasurable2.KummerInertiaRootGeneration) (inj : GoodPointStatement) (framework_mem_of_intertwine : exists_adapted_valuation_of_chart) (exists_good_translate_holds : exists_translate_compatible_reduction) (period_matrices_of_integral_pairing : FrobeniusLiftingProperty) (progression2 : BoundedWeightEigenbasis) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ)
    (al : PureShimuraBounds2.M.GoodReductionAndHeckeBounds ℱ S) (hDim10 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (mk : PureShimuraBounds2.M.GaloisActionLevelCongruence ℱ S) (rec : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence ℱ S)
    (mulVec_mem2 : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) (levelSubgroupEtaleReduction_holds : PureShimuraBounds2.M.LevelSubgroupEtaleReduction ℱ S) : PureShimuraBounds2.M.SplitPrimeAllLevelHeckeSpec (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D c 𝔱 R hSetup18
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have hundred_le_lam := hSetup18.2.1
  obtain ⟨T, o, m, z₀⟩ := hDim10.slotDegree rfl hSetup18.1 PureShimuraBounds2.M.logT_three2
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (exists_model_with_given_periods D _ 3 T o m _ z₀).1 c (progression2 D c 𝔱 hundred_le_lam).1 (PureShimuraBounds2.M.coords_bounded_mono hSetup18.2.2.1)
  have r := xs.embed2
  obtain ⟨E, ev⟩ := exists_effective_reduction_data isGrowth hIdempotentExists e2 eq_zero_of_posDef_conj en exists_model_with_given_periods size2 mk z₀
  have h := PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and ev (PureShimuraBounds2.M.valData_of_large_primes xs.point2)) (special_point_frobenius_fixed isGrowth fieldInput2 toPoint2 z₀.up xs (progression2 D _ 𝔱 hundred_le_lam).1 (PureShimuraBounds2.M.coords_bounded_mono hSetup18.2.2.1)).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 R rfl hSetup18
  refine ⟨PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_and h r1) ?_, PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and r2 (levelSubgroupEtaleReduction_holds D _ 𝔱 3 T o m _ hSetup18.up z₀))
    (PureShimuraBounds2.M.valData_to_split (PureShimuraBounds2.M.valData_and h (PureShimuraBounds2.M.valData_and (mulVec_mem2 D _ 3 T o m _ z₀) (PureShimuraBounds2.M.valData_preserves_relation al rfl hSetup18.1))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, finiteIndex, -⟩ := ev.size2 M 0 (coprime_of_mem hp a)
    exact formallyUnramified_finiteType_of_generators inj framework_mem_of_intertwine exists_good_translate_holds period_matrices_of_integral_pairing ev r pt fx (rc _ (bounded_mul6 ev.hStep16 a)) (coprime_of_mem hp a) l L (pairModel_property T m v.V p ev.G A L (finiteIndex rfl a))
  rintro p v hp ⟨⟨rc, intervalProjection2⟩, ⟨⟨ev, pt⟩, fx⟩, mulVec_mem2, hLocalSpec⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.size2 M j k
  have hEvalResult := ev.exists_model_with_given_periods M j A k l (intervalProjection2 M j A k l)
  refine ⟨hEvalResult.1, formallyUnramified_finiteType_of_generators inj framework_mem_of_intertwine exists_good_translate_holds period_matrices_of_integral_pairing ev r pt fx (rc _ j ((coprime_of_mem hp ev.hStep16).mul_left k)).1 k l L (intervalProjection2 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have hProductCoprime := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.size2 _ j hProductCoprime
  obtain ⟨t, t', cg⟩ := ((ev.exists_model_with_given_periods _ j A' hProductCoprime l' (intervalProjection2 _ j A' hProductCoprime l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (mulVec_mem2 hLocalSpec d k' (.inr fun N => intervalProjection2 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (hEvalResult.2 _ _).2 ⟨t, t', T.stabilizer_proj_eq_of_cond_indep η t z ▸ T.stabilizer_proj_eq_of_cond_indep η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [ev_rho, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.mem_integral_iff.2 ⟨fun a q => by
    rw [← rho_mul_apply, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, rho_mul_apply,
      (m.mem_integral_iff.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.mem_integral_iff.1 ((iso.1 _).1 ((rho_rho_inv η f).symm ▸ mem_of_le4 bot_le h))).2⟩)
theorem local_lift_frame_effective {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (exists_good_translate_holds : exists_translate_compatible_reduction) (period_matrices_of_integral_pairing : FrobeniusLiftingProperty) (progression2 : BoundedWeightEigenbasis) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S)
    (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (mk : PureShimuraBounds2.M.GaloisActionLevelCongruence ℱ S) (rec : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence ℱ S) (levelSubgroupEtaleReduction_holds : PureShimuraBounds2.M.LevelSubgroupEtaleReduction ℱ S) : PureShimuraBounds2.M.LocalLiftToCongruenceFrame (PureShimuraBounds2.hxPolar ℱ) S := by
  rintro D c 𝔱 _ T o m R hSetup18 z₀ rfl
  obtain ⟨M0, hBaseLevel, is, -⟩ := z₀.to_combined_input
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have hundred_le_lam := hSetup18.2.1
  obtain ⟨x₀, rfl, xs⟩ := (exists_model_with_given_periods D _ 3 T o m R z₀).1 c (progression2 D c 𝔱 hundred_le_lam).1 hSetup18.2.2.1
  have r := xs.embed2
  obtain ⟨E, ev⟩ := exists_effective_reduction_data isGrowth hIdempotentExists e2 eq_zero_of_posDef_conj en exists_model_with_given_periods size2 mk z₀
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (rec D (S.C D) _ 𝔱 R rfl hSetup18).1.2 (levelSubgroupEtaleReduction_holds D _ 𝔱 3 T o m R hSetup18 z₀))
    (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.valData_to_split ev) (special_point_frobenius_fixed isGrowth fieldInput2 toPoint2 z₀.up xs (progression2 D _ 𝔱 hundred_le_lam).1 (PureShimuraBounds2.M.coords_bounded_mono hSetup18.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, intervalProjection2⟩, ev, fx⟩ s δ Φ x I τ w y ty projectiveNumerator hOneLeZ2 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (conj_mem_open m.op.1 δ)
  obtain ⟨g, a, k⟩ := exists_gamma_translate_on exists_good_translate_holds ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.ev_smul_action η, (m.mem_integral_iff.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.size2 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (conj_mem_open L.1 δ))
  have le : A ⊓ powAct δ A ≤ m.Γ ⊓ powAct δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, hEpsilonSpec⟩ := h _ (mul_mem b.1 a) (on_mono2 le on)
  obtain ⟨γ, d, d'⟩ := (mem_gamma_iff_congruence is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (mem_gamma_iff_congruence is (g := δ * η * δ⁻¹)).1 b.2
  have F' : BoundedGraphInput v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, hBetaSpec⟩ := translate_congr_of_integral_pairing (e := 1) period_matrices_of_integral_pairing ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ projectiveNumerator hOneLeZ2) (projectiveNumerator ▸ (fx σ F').2.1)
    (by simpa [projectiveNumerator] using (rc _ j ((coprime_of_mem hp ev.hStep16).mul_left c)).2 _ ty) c l L (intervalProjection2 M j A c l) le_rfl d (pr_smul_eq_arithmeticAction d' y) on p1
    ⟨ε, mem_of_le4 le e1, e2, fun i => mem_of_le4 le (hEpsilonSpec i)⟩ (fun f h => by simpa using F _ (ev_mem on.1.1 h)) n
  rw [show queryKey β.1 * o.mat δ * queryKey γ.1 = queryKey (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, intMatrixToRat_mul, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp hBetaSpec
  exact ⟨_, mul_mem q f, by rwa [← mulVec_castInt_eq, ← rational_action_mul], (agree_iff_eqv_and_adapted ev.P ev.i hp (Nat.mul_pos three_pos (pos_of_coprime_prime hp c)) (action_entry_compatible n)).1 hBetaSpec⟩
end PureShimura2.Lattice3.Q
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j e : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g g' : T.G}
  {γ γ' : IntGL D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {E : SquareMatrix D.n ℂ} {c y y' : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n}
theorem torsion_reduction_effective {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (inj : GoodPointStatement) (framework_mem_of_intertwine : exists_adapted_valuation_of_chart) (progression2 : BoundedWeightEigenbasis) (t1 : DiagonalTorsionMultiplicative) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) (hDim10 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S)
    (tor : PureShimuraBounds2.M.ConditionalRationalTorsionBound ℱ) (chainStep4 : PureShimuraBounds2.M.LocalFrobLiftFromOrbit ℱ S) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S) (rec : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence ℱ S) (primePowerOrbit : PureShimuraBounds2.M.GeneralPrimePowerOrbit ℱ S) (splitInput : PureShimuraBounds2.M.ResidueClosureAndUnitTranslation ℱ S)
    (valInput : PureShimuraBounds2.M.SplitPrimeAllLevelHeckeSpec ℱ S) (hFamilyAux15 : PureShimuraBounds2.M.LocalLiftToCongruenceFrame ℱ S) : PureShimuraBounds2.M.NestedSplitFrobSimilitude (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D c 𝔱 R hSetup18 m₀ m0' hParameterCondition
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have hundred_le_lam := hSetup18.2.1
  obtain ⟨T, o, m, z₀⟩ := hDim10.slotDegree rfl hSetup18.1 PureShimuraBounds2.M.logT_three2
  have is := z₀.is
  obtain ⟨modelWitness, hSecondBound⟩ := exists_model_with_given_periods D _ 3 T o m _ z₀
  obtain ⟨x, rfl, xs⟩ := modelWitness c (progression2 D c 𝔱 hundred_le_lam).1 (PureShimuraBounds2.M.coords_bounded_mono hSetup18.2.2.1)
  have r := xs.embed2
  obtain ⟨E, P, hEP⟩ := exists_projector hIdempotentExists e2 eq_zero_of_posDef_conj en hSetup18.1
  obtain ⟨f1, f2⟩ := special_point_frobenius_fixed isGrowth fieldInput2 toPoint2 z₀.up xs (progression2 D _ 𝔱 hundred_le_lam).1 (PureShimuraBounds2.M.coords_bounded_mono hSetup18.2.2.1)
  have rc := rec D (S.C D) _ 𝔱 R rfl hSetup18
  refine ⟨PureShimuraBounds2.M.valData_mono (valInput D _ 𝔱 R hSetup18).1, PureShimuraBounds2.M.splitData_mono_imp_gt (PureShimuraBounds2.M.splitData_and (splitInput D _ 𝔱 R hSetup18 m₀ m0' hParameterCondition) (primePowerOrbit D _ 𝔱 3 T o m _ hSetup18.up z₀)) fun l _ lp _ ⟨d1, d2⟩ => ?_⟩
  have := isGrowth.selectCoordinateBlock (show 65536 ≤ l by omega)
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and d1 (tor D _ 𝔱 (3 * m₀) (ℱ R) hSetup18.up
      (by positivity) (isGrowth.mul _))) (PureShimuraBounds2.M.splitData_and (valInput D _ 𝔱 R hSetup18).2 (hFamilyAux15 D _ 𝔱 3 T o m _ hSetup18.up z₀ rfl)))
      (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and rc.1.2 rc.2) (PureShimuraBounds2.M.splitData_and f2 (chainStep4 D _ 3 T o m (ℱ l) z₀.up _ 𝔱 l hSetup18.up rc.up lp (by omega) d2))))
      (PureShimuraBounds2.M.valData_to_split (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and hSecondBound hEP) (PureShimuraBounds2.M.valData_coprime three_pos)) (PureShimuraBounds2.M.valData_and f1 (PureShimuraBounds2.M.valData_of_large_primes xs.point2))))) ?_
  rintro p v hp ⟨⟨⟨⟨hDown, tr⟩, slotDegree, fr⟩, ⟨rc, hWeight⟩, f2, hMinBound⟩, ⟨⟨⟨G, hOrbit5, -, hIndexBound, -⟩, i⟩, hStep16⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 hundred_le_lam).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : IsPrimrecBoundedIndex v (o.pr x) 𝔱 (o.mat δ) := of_dvd6 (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have hOneLeZ2 := (valuation_eq_one_at_basepoint G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at hOneLeZ2
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.hOneLeZ2 l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := exists_chart_of_unit_scale c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [hOneLeZ2])
  obtain ⟨s, Φ, B, h⟩ := hMinBound δ _ I τ ty' (pr_smul2 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := framework_mem_of_intertwine T m v.V p G _ I τ c
  obtain ⟨j, f, hMapCondition, fd, hMapAux, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (hIndexBound rfl).2 j f hMapCondition fd
  have hExponentOne : ∀ {σ}, v.IsInertiaOnAlgebraic σ → BoundedGraphInput v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (hExponentOne F)).imp_right And.left,
    hDown.1, slotDegree, ⟨fun σ y' u F n M j a => ?_, k, H, H1, pr_smul2 _ x ▸ (H2 _ c.1).2 hMapAux, fun y un => ?_⟩, fun σ u π F => hWeight σ u π (hExponentOne F)⟩,
    hDown.2, (hIndexBound rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := exists_congr_relating_targets n₀ n
    have M0 := Nat.mul_pos three_pos (pos_of_coprime_prime hp a)
    obtain ⟨g, g1, g2⟩ := exists_gamma_lift_of_congruence is b
    refine ⟨β, b, ?_, (agree_iff_eqv_and_adapted P i hp M0 (action_entry_compatible n)).1 (agree_trans P i (agree_intMatrix_mul_left P i β.1 ((rc _ j (hStep16.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (intMatrixToRat_mul β.1 _ ▸ agree_of_congr_mul_pow P i (sameValueAt_symm (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← pr_smul2 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← pr_smul2 s, B.pb.2, ← pr_smul_eq_arithmeticAction g2]
    exact subFamily_refl_of_chart ((hOrbit5 _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (hOrbit5 z).1 ⟨_, un.choose_spec.1⟩
    rw [← pr_smul2 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (pr_smul2 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.mem_invariants_of_mem_A hMapCondition g b, T.ev_smul_action]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (mem_gamma_iff_congruence is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩
end PureShimura2.Lattice3.Q
namespace PureShimura2.Lattice3.polynomialGrowthLiftSubring
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius PureShimura2.Lattice3.Q MvPowerSeries
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup (queryKey congr_refl2 sameValueAt_symm correspondenceOfDatum)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv ratMatrixToComplex translateWitt)
variable {D : Datum2} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : IsIntegralAutomorph T} {I : LayeredIndex m} {τ : ExponentVector T} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}
theorem exists_bounded_dual_coordinates {ℱ : ℕ → ℕ} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) {n R} {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (Vec2 n ℂ)) (a : ∀ i j, PureShimuraBounds2.flagWeightsSatisfy R (e i j))
    (l : n ≤ R) (B : PureShimuraBounds2.ScaleAtLeast65536 R) : ∃ N : ι → Fin n → ℂ, (∀ i b, PureShimuraBounds2.flagWeightsSatisfy (ℱ R) (N i b)) ∧ ∀ (Δ : SquareMatrix n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  obtain ⟨N, -, h⟩ := exists_algebraic_dual_coords e fun i j => PureShimuraBounds2.M.is_algebraic_of_bounded (a i j)
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨N, fun i b => ε.symm_apply_apply i ▸ isGrowth.bounded_inverse_entries (E := of fun s t => e (ε.symm t) s) (E' := of fun t s => N (ε.symm t) s)
    (fun _ _ => a _ _) (mul_eq_one_comm.1 (Matrix.ext fun s t => ?_)) ((Fintype.card_fin n).trans_le l) B (ε i) b, h⟩
  rw [h 1 s t, Matrix.mul_apply, ← ε.symm.sum_comp]
  simp
theorem basepoint_split_reduction_effective {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (m0 : LinearGroup.FrobeniusNorm) (fn : GaloisTransportOfHomomorphisms) (t1 : StabilizerFixesCentralizerModLevel) (hkBound6 : isBoundedMeasurable2.LevelTransport) (intervalGrading : GoodReductionBound2) (inj : GoodPointStatement) (tan : torus_fixed_point_tangent_eigenvalues) (etale_integrality_holds : integral_expansion_and_rigid_ring_maps)
    (main_of_good_point_and_comparison : frobenius_lift_of_scaled_point) (hZero5 : hasFamilySizeWithAdvice) (norm_charpoly_root_le : SimultaneousDiagonalization) (exists_homogeneous_criterion : div_prime_integral_of_galois_fixed) (statement_of_lifted_pi_expansion : SymplecticValuationCriterion) (algebraic_transfer : FrobLiftConjugatesGenerators) (progression2 : BoundedWeightEigenbasis) (orbitInput : DiagonalTorsionMultiplicative) (hDim10 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S) (exists_finite_fiber_values : PureShimuraBounds2.M.ExistsBoundedBaseRep ℱ)
    (slotLabels : PureShimuraBounds2.M.BasepointFrobeniusLiftOnRatios ℱ S) (tor : PureShimuraBounds2.M.ConditionalRationalTorsionBound ℱ) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (torus_similitude_padic_approx_holds : PureShimuraBounds2.M.TorusSimilitudePadicApprox ℱ) (rc : PureShimuraBounds2.M.BasepointFrobInertiaSpec ℱ S) : PureShimuraBounds2.M.BasepointGaloisMatrixCongruence (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D C 𝔱 R one e₀ hSetup18
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  obtain ⟨ρ, project2⟩ := exists_finite_fiber_values D 𝔱 R one hSetup18
  obtain ⟨T, o, m, z₀⟩ := hDim10.slotDegree e₀ hSetup18.1 PureShimuraBounds2.M.logT_three2
  have is := z₀.is
  obtain ⟨x, projectiveNumerator, xs, h1, h2⟩ := exists_basepoint_with_frobenius_lifts isGrowth inj main_of_good_point_and_comparison hZero5 orbitInput slotLabels tor size2 project2 z₀
  have r := xs.embed2
  have ae : ∀ i b, PureShimuraBounds2.flagWeightsSatisfy (ℱ R) (ρ.e i b) := fun i b => project2.2.2.1 i (b, ())
  obtain ⟨N, hNProp, hN⟩ := exists_bounded_dual_coordinates isGrowth ρ.e ae z₀.sd.2.1.1 z₀.sd.1
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and h2 (PureShimuraBounds2.M.splitData_and (rc D C 𝔱 R one e₀ hSetup18).2 (torus_similitude_padic_approx_holds D 𝔱 R one hSetup18))) (PureShimuraBounds2.M.valData_to_split (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and h1 (PureShimuraBounds2.M.valData_and PureShimuraBounds2.M.valData_ne_three
    (special_point_frobenius_fixed isGrowth fieldInput2 toPoint2 z₀.up xs (projectiveNumerator ▸ (progression2 D _ 𝔱 one.1).1) (projectiveNumerator ▸ PureShimuraBounds2.M.coords_bounded_mono hSetup18.2.2.1)).1)) (PureShimuraBounds2.M.valData_and (size2 D C 3 T o m _ z₀).2.1
      (PureShimuraBounds2.M.valData_forall fun i => PureShimuraBounds2.M.valData_forall fun b => PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_mem (ae i b)) (PureShimuraBounds2.M.valData_mem (hNProp i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, hDeltaAux, intervalProjection2⟩, rc, torus_similitude_padic_approx_holds⟩, ⟨⟨G, cp, pt⟩, hStep16, fx⟩, size2, hFinalCond⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((valuation_eq_one_at_basepoint G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := exists_chart_of_unit_scale c (t := (Units.mk0 _ z0)⁻¹) (by simp [(valuation_eq_one_at_basepoint G c).2])
  obtain ⟨s, Φ, B⟩ := hDeltaAux _ I τ c fun i => (ev_smul_z _ x i).symm.subst (motive := (· ∈ AlgNumbers)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (ev_smul_z _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (pr_smul2 _ x) z
  have hInvAction := (pr_smul2 (Units.mk0 _ z0)⁻¹ x).trans projectiveNumerator
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, BoundedGraphInput v.V 1 σ → C.GaloisCompatibleData σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → sameValueAt M (u M) 1 := fun σ u F n M k =>
    sameValueAt_symm (congr_of_eqv_of_coprime k (by simpa only [castMatrix_one3, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, hTangent⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y hInvAction
  obtain ⟨P, hP, eg⟩ := norm_charpoly_root_le T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := hTangent δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (eq_one_of_ev_fixed (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (correspondenceOfDatum C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, hW, q⟩ := torus_similitude_padic_approx_holds u u' (2 * i + 1) wf (compatible_on_torus t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := hTangent θ hW
  have al := (scalar_inverse_algebraic_of_fixed G c B.center2.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (intervalGrading T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := size2 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := size2 _ 0 (k.pow_left 2)
  have E := intervalProjection2 _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := hkBound6 T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (isogenyBound_inv hθ) r)
    fun x => iff_of_true (hCompact2 cp _) (hCompact2 cp _)
  have hOrbit5 := (etale_integrality_holds T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hComparison := statement_of_lifted_pi_expansion T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (squareZeroMap fn exists_homogeneous_criterion algebraic_transfer is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [projectiveNumerator] at n; exact ⟨hInvAction.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' hP, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using ad_mulVec_basis_eigen ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) hOrbit5 hπ pb f₂ (fun j => hOrbit5 _ (by
      obtain ⟨j', t⟩ := exists_unit_coordinate ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, ev_smul_z, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.mem_integral_iff.2 ⟨mem_invariants_of_le (le θ hθ) (fixed_of_mem_invariant pb (m.z_mem_invariants j)), (m.mem_integral_iff (A := ⊥)).1 ?_ |>.2⟩
      rw [map_coord_eq_scalar_mul_act pb al]
      exact mul_mem (m.A_top_le_B bot_le (m.algebraMap_mem5 this)) ((iso.1 _).1 (by rw [rho_rho_inv]; exact m.A_top_le_B bot_le (m.z_mem2 _ j)))))
    F (fx' σ F).1 fun a r => exists_scalar_galois_ev fn m0 is hp v hStep16 (fx' σ F) (hInvAction.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ hW) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have hEntryValLtOne : ∀ {X : SquareMatrix D.n ℂ}, Db v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (mem_integralMatrices_iff.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := ratMatrixToComplex (o.mat θ)) (g' := ratMatrixToComplex (o.mat θ⁻¹)) (fun i a => (hFinalCond i a).1) (hEntryValLtOne ?_) (hasHomogeneousRepresentation_map (Rat.castHom ℂ) hθ.2.1.1) (by rw [← rat_cast_int_matrix_mulVec, mat_mul_mat_inv, rat_cast_single_one])
      (fun _ => mulVec_fixed_on_span hW (ρ.tor _)) e₂ (fun j => eigenvalue_close_of_matrix_close hP (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) hComparison (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (hFinalCond j b).2))
  · have t : o.mat θ - queryKey (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • queryKey W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((pDivisible_sub_of_congr (show sameValueAt (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact action_entry_compatible n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (Db.neg2 ⟨_, hOrderAux (ratCast_mem2 hp k _) (hBoxOrth W), ((congrArg ratMatrixToComplex t).trans (cast_nat_smul _ _)).trans (by rw [pow_one]; rfl)⟩)).of_dist_le2 ?_
    rw [ratMatrixCast_sub]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [ratMatrixCast_sub, rat_cast_single_one, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))
end PureShimura2.Lattice3.polynomialGrowthLiftSubring
