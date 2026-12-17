/- Reading edition
Supplies small helper facts, namely coprimality, residue fields of prime ideals, existence
of level functions, divisibility monotonicity of diagonal torsion, and trivial heights,
then assembles all inputs into the main statement.
-/

import P.PureShimura.S.SubgroupFrameworkAndOrbitStatements
import P.PureShimura.G.GroupActionPreservesReductionProperty
import P.PureShimura.V.ValuativeReductionToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate.Assembly3
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 PureShimura2.Lattice3.Reduction25
open normProduct (Place2 IsBoundedIsogeny DiagonalTorsion coprimeLevelSet inSomeLocalChart)

variable {D : Datum2} {p M N : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {T : AuxiliaryBounds} {m : T.termModel} {𝔱 : RationalSubspace D.n}
theorem coprime_of_mem {n : ℕ} (hp : p.Prime) (h : N ∈ coprimeLevelSet n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem gateVar_of_integral_eigenbasis {ι : Type} (b : Module.Basis ι ℂ (Vec2 D.n ℂ)) {h} (a : h ∈ degreeBlock 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    GateVarIndex 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem exists_residue_field_of_prime {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] : ∃ (κ : Type) (_ : Field κ) (r : A →+* κ),
    (∀ a, r a = 0 ↔ a ∈ I) ∧ ∀ b, ∃ a a', b = r a / r a' := by
  refine ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I), fun a =>
    (map_eq_zero_iff (algebraMap (A ⧸ I) _) (IsFractionRing.injective (A ⧸ I) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem exists_levelFunction (G : TaggedIndex m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), LevelFunction r :=
  let ⟨_, _, _, _, _, h⟩ := G; haveI := h.paired_common_condition_proof; exists_residue_field_of_prime (m.toFamily2 V ⊤)
theorem diagonalTorsion_of_dvd {h δ} (k : M ∣ N) (t : DiagonalTorsion v 𝔱 N h δ) : DiagonalTorsion v 𝔱 M h δ := by
  obtain ⟨c, rfl⟩ := k
  obtain ⟨a, b, ⟨j, A, e⟩, f⟩ := t
  exact ⟨a, b, ⟨j, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩, f⟩
theorem splitData_hypothesis (K : TriBits) [f : FiniteDimensional ℚ K] : FunctionalTranscendence fun p v => IteratedContraction K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem absoluteHeight_self (D : Datum2) : IsBoundedIsogeny D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y h => by rwa [Matrix.map_one _ (by simp) (by simp), one_mulVec]⟩
  exact ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => by constructor <;> (rw [one_apply]; split_ifs <;> simp)⟩

theorem eq_of_points (slotLabels : DiagonalAbsoluteValueEstimates) (nb : RepSubgroupConjAndIndex) (ta : torus_fixed_point_tangent_eigenvalues) (div : valuationTransfer) (tor : ConditionalRationalTorsionBound) (gp : QuadraticFieldExtensionBound) (den : ThetaHeightBoundOfGeneratingSet) (coprime_similitude_spec_holds : CoprimeSimilitudeZpowersSpec) (model_chart_reduction_bridge_holds : ModelChartReductionBridge)
    (pairModel_property : Lattice3.isBoundedMeasurable2.KummerInertiaRootGeneration) : DynamicalSetting2 := by
  intro D 𝔱 ρ C M T o m on M0 hCommCondition is
  obtain ⟨K, d, x, _, d0, hNumerator, hRelationZero, h⟩ := slotLabels D 𝔱 ρ C M T o m on M0 hCommCondition is
  have r' : m.CoordinatesIn AlgNumbers x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, hRelationZero i⟩ : K)).algHom K.val)
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 hCommCondition is x hNumerator
  refine splitData_mono_imp (gp D 𝔱 ρ C M T o m on M0 hCommCondition is) fun r _ hr gp => splitData_mono_imp (splitData_and (splitData_and (splitData_hypothesis K)
    (tor D _ 𝔱 (M * d) on.1 (Nat.mul_pos M0 d0))) (splitData_and (splitData_pow_valid_act D.n hr.pos) (splitData_and (splitData_and (splitData_and (splitData_of_large_primes h)
      (splitData_of_large_primes (nb D 𝔱 ρ M M0 hCommCondition on.2.1))) (valData_to_split_alias gp)) (splitData_and (valData_to_split_alias (coprime_similitude_spec_holds D C M T o m M0 hCommCondition is)) (valData_to_split_alias (model_chart_reduction_bridge_holds D C M T o m M0 hCommCondition is).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, hGroupBound, -, hElementCondition, -⟩ Δ y hDeltaCondition hDenominator hNewPoint
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (gateVar_of_integral_eigenbasis ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := exists_levelFunction G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have hInvDeltaLeSucc : ∀ j, finiteIndex m m (δ j)⁻¹ ≤ p + 1 := fun j => (IsRelated2.group_compatibility_of_lifts hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (absoluteHeight_self D) (mul_one _)
      (Commute.one_left _) (diagonalTorsion_of_dvd (by simp) (h' j)))
  have cr : ∀ j, CoordStepRel m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, hLocalCondition, hLocalBound, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := exists_ev_ne_zero m (δ j • x)
    have q := ev_smul_coord (m := m) t (δ j • x) i
    have q' := ev_smul_coord (m := m) (s j) (δ j • x) i
    rw [hLocalBound] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, hInvDeltaLeSucc j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation hLocalCondition⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← ev_rho]
    exact div_mem (r' _) (embed2 r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ hDeltaCondition fun j => ⟨diagonalTorsion_of_dvd (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have hDenEstimate := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((hDeltaCondition η).1 (le a)).1
    refine hGroupBound (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_of_mem hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : normProduct.translateWitt α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (hElementCondition x').2 (hCompact2 cp x')) g hInvDeltaLeSucc fun j => ⟨(l j).1, pairModel_property T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (hNumerator.trans hDenominator.symm)
  refine fun a va => hDenEstimate a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, valuation_eq_one_of_wittFamily_smul pt hNewPoint])
  rwa [T.stabilizer_proj_eq_of_cond_indep, mul_smul, inv_smul_smul] at this

end PureShimura2.keyEstimate.Assembly3
