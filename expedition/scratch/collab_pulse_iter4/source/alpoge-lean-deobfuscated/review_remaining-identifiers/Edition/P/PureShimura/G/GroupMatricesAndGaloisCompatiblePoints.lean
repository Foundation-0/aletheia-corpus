/- Reading edition
Relates group elements to integral matrices in congruence subgroups, defines Galois
compatibility at a point, and combines local valuation data to produce a base point with
algebraic coordinates and bounded fields.
-/

import P.PureShimura.L.LevelCongruenceMatrixEquivalence
import P.PureShimura.F.FrobeniusClosenessAndUnitScaling

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j e : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g g' : T.G}
  {γ γ' : IntGL D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {E : SquareMatrix D.n ℂ} {c y y' : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n}

theorem mat_mul_eq (h : o.mat g = queryKey γ.1) (k : o.mat g' = queryKey γ'.1) : o.mat (g * g') = queryKey (γ * γ').1 := by rw [map_mul, h, k, ← intMatrixToRat_mul]; rfl
theorem mat_inv_eq (h : o.mat g = queryKey γ.1) : o.mat g⁻¹ = queryKey γ⁻¹.1 :=
  left_inv_eq_right_inv (a := queryKey γ.1) (by rw [← h, ← map_mul, inv_mul_cancel, map_one]) (cast_integral_matrix_inv_products (R := ℚ) γ).1
theorem mat_pow_eq_cast (h : o.mat g = queryKey γ.1) (n : ℕ) : o.mat (g ^ n) = queryKey (γ ^ n).1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one]; exact castMatrix_one3.symm
  | succ n i => rw [pow_succ, pow_succ]; exact mat_mul_eq i h
theorem pr_smul_eq_arithmeticAction (h : o.mat g = queryKey γ.1) (x : T.X) : o.pr (g • x) = act2 γ (o.pr x) := by rw [o.eqv, h, mulVec_castInt_eq]
theorem pr_smul2 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem pr_mem_domain3 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem mem_gamma_iff_congruence (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.level2 M, o.mat g = queryKey γ.1 := by simpa using is.level2 g
theorem exists_gamma_lift_of_congruence (is : Is o 1 C M m) (h : γ ∈ D.level2 M) : ∃ g ∈ m.Γ, o.mat g = queryKey γ.1 :=
  let ⟨g, e⟩ := (o.inj.2 _).2 (exists_denomIso_of_mem_congruence h); ⟨g, (mem_gamma_iff_congruence is).2 ⟨γ, h, e⟩, e⟩
theorem absoluteHeight_self (D : Datum2) : IsBoundedIsogeny D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩
theorem expTower (hDim10 : ExistsJointDomainModels) (C : D.ThetaFamilyData) : ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D) (m : T.termModel), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := hDim10 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨⟨1, absoluteHeight_self D⟩, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem eq_one_of_ev_fixed {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 := by
  obtain ⟨c, k, n⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.mapSub.1.ne (by simpa using m.mapSub.2 _ k))
  exact Units.ext ((mul_eq_right₀ (n i r)).1 (by simpa using (m.hOneLeZ2 i t x).symm.trans (h i)))
theorem coprime_of_mem {n : ℕ} (hp : p.Prime) (h : N ∈ coprimeLevelSet n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem pos_of_coprime_prime (hp : p.Prime) (h : N.Coprime p) : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hp.one_lt.ne' (by simpa using h))
theorem base_case (inj : GoodPointStatement) (G : TaggedIndex m V p) {I τ} (c : IsGoodPoint4 m V x I τ) (r : m.CoordinatesIn AlgNumbers x) : hBound6 m V (p ^ 0) 1 1 AlgEquiv.refl x I τ :=
  ⟨⟨c, r⟩, ⟨fun _ _ => by simp, by simp⟩, fun i => ⟨integral_tau inj G c (m.z_mem2 V i), fun j a => by simp [mul_comm]⟩⟩
def GaloisCompatibleAt (C : D.ThetaFamilyData) (o : TorsionExponents T D) (m : T.termModel) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) ∧
  ∀ y y' u, C.GaloisCompatibleData σ y y' u → ∃ Ψ, GroupAction2 C o m 3 σ u Ψ
theorem exists_number_field_fixing (is : Is o 1 C 3 m) (r : m.CoordinatesIn AlgNumbers x) : ∃ K : TriBits, FiniteDimensional ℚ K ∧ m.CoordinatesIn K x ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) →
    ∀ x', m.CoordinatesIn K x' → GaloisCompatibleAt C o m x' σ := by
  obtain ⟨ζ, a, h⟩ := is.positivePowerValues_transport
  refine ⟨.adjoin ℚ (Set.range fun i : Option m.κ => i.elim ζ fun i => T.ev x (m.z i)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 (Option.forall.2 ⟨a.isIntegral, fun i => (mem_algebraicClosure_iff.1 (r i)).isIntegral⟩)),
    fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩, fun σ f x' k => ⟨fun i => f _ (k i), fun y y' u n => ?_⟩⟩
  simpa only [GroupAction2, rational_action_one, Matrix.one_mul, Matrix.mul_one] using
    h σ y y' u (f _ (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩)) n (C.wf _ _ _ _ n).2.2.1
def CombinedMaskIndex (C : D.ThetaFamilyData) (o : TorsionExponents T D) (m : T.termModel) (v : Place2 p) : Prop := ∀ σ y y' u Ψ (N : ℕ) j A, C.GaloisCompatibleData σ y y' u → sameValueAt 3 (u 3) 1 →
  GroupAction2 C o m 3 σ u Ψ → N.Coprime p → Enumerates2 v o (3 * N) j A → (∀ f, Ψ f ∈ T.fixedPoints A ↔ f ∈ T.fixedPoints A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.fixedPoints A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → IsRelated2 v N j (queryKey (u (N * p ^ j)) * o.mat d) (o.mat d' * queryKey (u (N * p ^ j)))
section
variable (P : KernelProjector D E) (i : IsEquivariantProjection v E)
include P i
theorem mem_of_congruence_level (l : Enumerates2 v o N j A) (g : T.G) : ∀ γ ∈ D.level2 (N * p ^ j), o.mat g = queryKey γ.1 → g ∈ A := fun γ h e =>
  (l g).2 ⟨γ, ⟨roundedWeight_le_scaled (Dvd.intro _ rfl) h, castMatrix_one3 (n := D.n) ▸ (agree_of_congr_mul_pow P i (congr_one_of_mem_congruence h)).2⟩, e⟩
theorem agree_iff_eqv_and_adapted (hp : p.Prime) (hPos13 : 0 < N) (k : LinearGroup.IsCoherentSeq u) {α} :
    IsRelated2 v N j α (queryKey (u (N * p ^ j))) ↔ Eqv p N α (queryKey (u N)) ∧ IsAdapted v D j α (queryKey (u (p ^ j))) := by
  have z := Nat.mul_pos hPos13 (pow_pos hp.pos j)
  have a := eqv_of_same_value (l := p) (k N _ z (Dvd.intro _ rfl))
  have b := (pDivisible_sub_of_congr (v := v) (k (p ^ j) _ z (Dvd.intro_left _ rfl))).r i.1
  rw [IsRelated2, isAdapted_iff_heightDominated P i, isAdapted_iff_heightDominated P i]
  exact and_congr ⟨fun h => eqv_trans h (eqv_symm a), fun h => eqv_trans h a⟩
    ⟨fun h => (h.add b.neg2).of_dist_le2 (by noncomm_ring), fun h => (h.add b).of_dist_le2 (by noncomm_ring)⟩
theorem coordinate_field_bounds_of_compatible (hp : p.Prime) (mk : CombinedMaskIndex C o m v) (f : GaloisCompatibleAt C o m x σ) (n : C.GaloisCompatibleData σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : Enumerates2 v o (3 * N) j A) (le : A ≤ m.Γ) {Ψ} (a : GroupAction2 C o m 3 σ u Ψ) : IsCompatibleTwist m σ Ψ A x := by
  obtain ⟨s, h⟩ := a.2.2 _ A (Nat.mul_pos (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (pow_pos hp.pos j)) (mem_of_congruence_level P i l) x x u n congr_refl2
  obtain rfl := eq_one_of_ev_fixed (t := s) fun i => by rw [← f.1, ← h _ (mem_invariants_of_le le (m.z_mem_invariants i)), a.2.1]
  exact ⟨a.1, a.2.1, (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).1, by rwa [one_smul] at h⟩
theorem exists_dominated_config (twisted_minor_bound_holds : factorial_power_intertwined_mod_subgroup) (is : Is o 1 C 3 m) (G : TaggedIndex m v.V p) (cp : m.MonomialRadical v.V) (mk : CombinedMaskIndex C o m v) {s Φ I τ}
    (B : hBound6 m v.V (p ^ e) s g Φ x I τ) (F : BoundedGraphInput v.V (p ^ e) σ) (f : GaloisCompatibleAt C o m x σ) (n : C.GaloisCompatibleData σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : Enumerates2 v o (3 * N) j A) (L : logT m A) (intervalProjection2 : m.EtaleIdentityChart v.V A) : HasBoundedDuplicationModel v 3 (finiteIndex m m g).factorial N j (o.mat g) u := fun γ h => by
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  obtain ⟨g₀, r, q⟩ := exists_gamma_lift_of_congruence is h
  obtain ⟨d, d1, d2, d3⟩ := twisted_minor_bound_holds T m v.V p G e s g Φ x I τ σ Ψ A B F (coordinate_field_bounds_of_compatible P i G.1 mk f n k l L.2.1 a) L intervalProjection2 cp g₀ r
  obtain ⟨b, -, hBSpec⟩ := (mem_gamma_iff_congruence is).1 d1.1
  obtain ⟨b', -, hConjBSpec⟩ := (mem_gamma_iff_congruence is (g := g * d * g⁻¹)).1 d1.2
  obtain ⟨w, hWBound, hWEq⟩ := (l _).1 d2
  obtain rfl : b⁻¹ * γ ^ _ = w := Units.ext (intMatrixToRat_injective ((mat_mul_eq (mat_inv_eq hBSpec) (mat_pow_eq_cast q _)).symm.trans hWEq))
  have := (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).2 d d1.1 _ d1.2 d3
  refine ⟨b, b', ⟨roundedWeight_le_scaled (Dvd.intro_left _ rfl) hWBound.1, hWBound.2⟩, show queryKey b'.1 * _ = _ * queryKey b.1 from ?_, ?_⟩
  · rw [← hBSpec, ← hConjBSpec, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rwa [hBSpec, show o.mat ((MulAut.conj g).toMonoidHom d) = _ from hConjBSpec] at this
end
theorem of_integral_eigenbasis {ι : Type} (b : Module.Basis ι ℂ (Vec2 D.n ℂ)) {h} (a : h ∈ degreeBlock 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    GateVarIndex 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem exists_residue_field (G : TaggedIndex m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), LevelFunction r := by
  obtain ⟨-, _, _, _, -, h⟩ := G
  haveI := h.paired_common_condition_proof
  refine ⟨FractionRing (m.A V ⊤ ⧸ m.toFamily2 V ⊤), inferInstance, (algebraMap (m.A V ⊤ ⧸ m.toFamily2 V ⊤) _).comp (Ideal.Quotient.mk _), fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (m.A V ⊤ ⧸ m.toFamily2 V ⊤) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := m.A V ⊤ ⧸ m.toFamily2 V ⊤) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem of_dvd6 {h δ} (k : M ∣ N) (t : DiagonalTorsion v 𝔱 N h δ) : DiagonalTorsion v 𝔱 M h δ := ⟨t.1, t.2.1, eqv_of_dvd k t.2.2.1, t.2.2.2⟩
theorem valData_ne_three : HasBoundedProjectiveCoords fun p _ => p ≠ 3 := valData_mono_imp (valData_coprime three_pos) fun p _ _ h => by rintro rfl; simp at h
theorem exists_base_point_with_local_data (inj : GoodPointStatement) (slotLabels : DiagonalAbsoluteValueEstimates) (main_of_good_point_and_comparison : frobenius_lift_of_scaled_point) (hZero5 : hasFamilySizeWithAdvice) (tor : ConditionalRationalTorsionBound) (t1 : DiagonalTorsionMultiplicative) (size2 : CongruenceSubgroupLevelData) (one : One D 𝔱) (ρ : firstRadius D 𝔱)
    (is : Is o 1 C 3 m) : ∃ x, o.pr x = D.y₀ ∧ m.CoordinatesIn AlgNumbers x ∧ (HasBoundedProjectiveCoords fun p v => TaggedIndex m v.V p ∧ m.MonomialRadical v.V ∧ m.CoordinateFamily v.V x) ∧ FunctionalTranscendence fun p v =>
      ∃ δ, IsPrimrecBoundedIndex v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, IsGoodPoint4 m v.V (t • x) I τ → m.CoordinatesIn AlgNumbers (t • x) → ∃ s Φ, hBound6 m v.V p s δ Φ (t • x) I τ) ∧
        ∀ (N : ℕ) j A, N.Coprime p → Enumerates2 v o (3 * N) j A → logT m A → m.EtaleIdentityChart v.V A := by
  obtain ⟨K, d, x, _, d0, projectiveNumerator, r, h⟩ := slotLabels D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is
  have r' : m.CoordinatesIn AlgNumbers x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, r i⟩ : K)).algHom K.val)
  refine ⟨x, projectiveNumerator, r', valData_mono_imp (valData_of_large_primes h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, splitData_mono_imp (splitData_and (splitData_and (splitData_hypothesis K)
    (tor D _ 𝔱 (3 * d) one.1 (by positivity))) (valData_to_split (valData_and (valData_and (valData_of_large_primes h) valData_ne_three)
      ((size2 D C 3 T o m three_pos dvd_rfl is).2.2 _ 𝔱 one.1)))) ?_⟩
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
theorem main_reduction_assembly3 (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) : BasepointFrobInertiaAssembly := by
  intro _ hBase hDim10 hStructure _ inj roots slotLabels main_of_good_point_and_comparison hZero5 twisted_minor_bound_holds tor unramified_split_prime_bound_holds _ _ t1 size2 galois_level_congruence_holds centralizer_congr_of_span D C 𝔱 one
  obtain ⟨ρ⟩ := roots D 𝔱 one
  obtain ⟨T, o, m, is⟩ := expTower hDim10 C
  obtain ⟨x, projectiveNumerator, r, h1, h2⟩ := exists_base_point_with_local_data inj slotLabels main_of_good_point_and_comparison hZero5 tor t1 size2 one ρ is
  obtain ⟨K, _, hKSpec, fx⟩ := exists_number_field_fixing is r
  obtain ⟨E, P, h3⟩ := consequence_of_common_and_shared hIdempotentExists e2 hBase D
  have h := valData_and (valData_and (valData_and h1 h3) (valData_and (unramified_split_prime_bound_holds.1 K ‹_›) valData_ne_three))
    (valData_and (size2 D C 3 T o m three_pos dvd_rfl is).2.1 (galois_level_congruence_holds D C 3 T o m three_pos dvd_rfl is))
  choose N₀ hPos13 cm using fun g : T.G => centralizer_congr_of_span D 3 _ three_pos dvd_rfl (finiteIndex m m g).factorial_pos one.2.1
  rw [← projectiveNumerator] at h2 ⊢
  refine ⟨valData_mono_imp (valData_and h (valData_of_large_primes (large_primes_valid_act D.n (hPos13 1)))) ?_, splitData_mono_imp (splitData_and (valData_to_split h) (splitData_and h2 (splitData_hypothesis K))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, hStep16⟩, size2, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u n).1
    obtain ⟨A, l, L, finiteIndex, -⟩ := size2 _ 0 (coprime_of_mem hp (bounded_mul6 a al))
    have := (cm 1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using absoluteHeight_self D) (by rw [map_one]; exact eqv_refl) hStep16 wf (hBase D C σ _ _ u n)).1 M a.1
      (exists_dominated_config P i twisted_minor_bound_holds is G cp mk (base_case inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x hKSpec) n (coprime_of_mem hp (bounded_mul6 a al)) l L
        (hStructure T m v.V p G A L (finiteIndex rfl (bounded_mul6 a al))))
    exact ⟨by simpa using this, castMatrix_one3 (n := D.n) ▸ adapted_level_zero P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, hStep16⟩, size2, mk⟩, ⟨δ, ty, b, intervalProjection2⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, hBound6 m v.V (p ^ e) s g Φ x I τ → IsBoundedIsogeny D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, BoundedGraphInput v.V (p ^ e) σ → ∀ a ∈ K, σ a = a) → SameCoset v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, hPNotDvdCofactor⟩ := Nat.exists_eq_pow_mul_and_not_dvd (hPos13 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → HasBoundedDuplicationModel v 3 (finiteIndex m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := size2 N j c; exists_dominated_config P i twisted_minor_bound_holds is G cp mk B F (fx σ (f σ F) x hKSpec) n c l L (intervalProjection2 N j A c l L)
    have := cm g p v w N₁ k _ u u' hp hPNotDvdCofactor hk ev hStep16 wf (hBase D C σ _ _ u n)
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
