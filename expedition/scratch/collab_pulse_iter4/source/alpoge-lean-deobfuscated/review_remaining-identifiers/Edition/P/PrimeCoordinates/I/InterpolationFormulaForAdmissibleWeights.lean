/- Reading edition
Proves the fibre interpolation formula for every admissible weight by establishing it for
step functions and passing to uniform limits, and constructs finitary transvections moving
coordinate bases.
-/

module

public import P.PrimeCoordinates.A.AdmissibleFieldsOrthogonalCone

public import P.PrimeCoordinates.L.LipschitzHomogenizedProfiles

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.ImportedGap

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

private theorem isAdmissibleWeight_zero : isAdmissibleWeight p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

private theorem isAdmissibleWeight_smul {γ : ℝ → NNReal} (c : NNReal) (hγ : isAdmissibleWeight p γ) :
    isAdmissibleWeight p (c • γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ⟨hγ.1.const_smul c, ⟨c * C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact mul_le_mul' le_rfl (hC ⟨μ, hμ, rfl⟩)⟩⟩

private theorem isAdmissibleWeight_add {γ γ' : ℝ → NNReal} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    isAdmissibleWeight p (γ + γ') := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ⟨hγ.1.add hγ'.1, ⟨C + C', by
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)⟩⟩

private theorem companion_ne_self (t : OnePoint (ZMod p)) : companionPoint t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem projectiveVector_ne_zero (s : OnePoint (ZMod p)) : projectiveVector s ≠ 0 := by
  simpa using (projectiveVectors_independent (companion_ne_self s).symm).ne_zero 0

private theorem ratio_add_eq_box (B : TransportedFamily p M) {γ γ' : ℝ → NNReal} (hγ : isAdmissibleWeight p γ)
    (hγ' : isAdmissibleWeight p γ') (t : OnePoint (ZMod p)) :
    ratio_scalar_descends B (γ + γ') t = AuxiliaryTheory.MetricCone.box (ratio_scalar_descends B γ t) (ratio_scalar_descends B γ' t) :=
  TransportedFamily.F_add_weight B hγ hγ' (projectiveVector_ne_zero t)

private theorem ratio_smul_weight (B : TransportedFamily p M) {γ : ℝ → NNReal} (hγ : isAdmissibleWeight p γ) (c : NNReal)
    (t : OnePoint (ZMod p)) : ratio_scalar_descends B (c • γ) t = c • ratio_scalar_descends B γ t :=
  TransportedFamily.F_smul_weight B hγ c (projectiveVector_ne_zero t)

private theorem dist_fibreInterp_le_sum (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : dist (fibreInterp p N z s) (fibreInterp p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have h := dist_supportFiberLimit_le p (Finset.map (embed2 p) N) (fun v => z (Function.invFun (embed2 p) v))
    (fun v => z' (Function.invFun (embed2 p) v)) (embed2 p s)
  simp only [Finset.sum_map, Function.leftInverse_invFun (embed2 p).injective _] at h
  exact h

private theorem fibreInterp_orthogonal (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : AuxiliaryTheory.Filtration2.IsOpposite n n')
    (hz : ∀ v ∈ N, AuxiliaryTheory.MetricCone.Orthogonal2 n n' (z v)) : AuxiliaryTheory.MetricCone.Orthogonal2 n n' (fibreInterp p N z s) := by
  refine (hn.compatible_iff_params_ok).mp (support_fiber_cancels_on_steps p _ _ _ hn fun v hWitness => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hWitness
  rw [Function.leftInverse_invFun (embed2 p).injective u]
  exact (hn.compatible_iff_params_ok).mpr (hz u hu)

private theorem fibreInterp_box_smul (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : AuxiliaryTheory.Filtration2.IsOpposite n n')
    (hz : ∀ v ∈ N, AuxiliaryTheory.MetricCone.Orthogonal2 n n' (z v)) (c : NNReal) :
    fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (z v) (c • n)) s =
      AuxiliaryTheory.MetricCone.box (fibreInterp p N z s) (((N.card : NNReal) * c) • n) := by
  have h := support_fiber_add_smul p (Finset.map (embed2 p) N) (fun v => z (Function.invFun (embed2 p) v))
    (embed2 p s) hn (fun v hWitness => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hWitness
      rw [Function.leftInverse_invFun (embed2 p).injective u]
      exact (hn.compatible_iff_params_ok).mpr (hz u hu)) (fun _ => c)
  simpa [fibreInterp, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using h

private theorem cancelsOnTriple_of_slotNonneg {B : TransportedFamily p M} {γ : ℝ → NNReal}
    (hγ : isAdmissibleWeight p γ) {y : M.F} (hy : ImportedGap.SlotIndex B γ y) :
    cancelsOnTriple (fun v => ImportedGap.coordinateSetoid B γ (Function.invFun (embed2 p) v)) y := by
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p u) = u :=
    Function.leftInverse_invFun (embed2 p).injective
  have h0 : Function.invFun (embed2 (K := PrimeFieldClosure p) p) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((0 : ZMod p) : OnePoint (ZMod p))]; congr 1
    exact congrArg Option.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p))).symm
  have h1 : Function.invFun (embed2 (K := PrimeFieldClosure p) p) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((1 : ZMod p) : OnePoint (ZMod p))]; congr 1
  have hi : Function.invFun (embed2 (K := PrimeFieldClosure p) p) (OnePoint.infty : OnePoint (PrimeFieldClosure p)) =
      OnePoint.infty := by
    rw [← hinv OnePoint.infty]; congr 1
  have hCoeZeroNeOne : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, hi]
  · exact SlotIndex.cancels_projective_midpoints hγ hy hCoeZeroNeOne
  · exact SlotIndex.cancels_projective_midpoints hγ hy (OnePoint.coe_ne_infty _)
  · exact SlotIndex.cancels_projective_midpoints hγ hy (OnePoint.coe_ne_infty _)

private theorem fibreInterp_indicator_smul {B : TransportedFamily p M} {γ : ℝ → NNReal} (hγ : isAdmissibleWeight p γ)
    {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : NNReal) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ImportedGap.SlotIndex B γ (y v))
    (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (ω • ImportedGap.ratio_scalar_descends B γ v) (y v)) s =
      AuxiliaryTheory.MetricCone.box
        (AuxiliaryTheory.MetricCone.box ((((N.card : NNReal) * ω - uniformLimitDensity N ω) / 2) • ImportedGap.V B γ)
          (uniformLimitDensity N ω • ImportedGap.ratio_scalar_descends B γ (squareInterp N ω s)))
        (fibreInterp p N y s) := by
  have hVVPrimeCondition : AuxiliaryTheory.Filtration2.IsOpposite (ImportedGap.V B γ) (ImportedGap.V' B γ) :=
    opposite_V B hγ
  have hOrthogonal : ∀ v, AuxiliaryTheory.MetricCone.Orthogonal2 (ImportedGap.V B γ) (ImportedGap.V' B γ)
      (ImportedGap.coordinateSetoid B γ v) := fun v => (orthogonal_plane_pair B hγ hγ v).1
  have hOrthogonalOnN : ∀ v ∈ N, AuxiliaryTheory.MetricCone.Orthogonal2 (ImportedGap.V B γ) (ImportedGap.V' B γ) (y v) :=
    fun v hWitness => SlotIndex.orthogonal_plane_pair hγ (hy v hWitness)
  have hRatioEq8 : ∀ (c : NNReal) v, c • ImportedGap.ratio_scalar_descends B γ v =
      AuxiliaryTheory.MetricCone.box (c • ImportedGap.coordinateSetoid B γ v) ((c * (1 / 2)) • ImportedGap.V B γ) := by
    intro c v
    rw [← (midpoint_box_half_plane B hγ v).1, AuxiliaryTheory.MetricCone.smul_box, smul_smul]
  have hz : ∀ v ∈ N, AuxiliaryTheory.MetricCone.Orthogonal2 (ImportedGap.V B γ) (ImportedGap.V' B γ)
      (AuxiliaryTheory.MetricCone.box (ω • ImportedGap.coordinateSetoid B γ v) (y v)) :=
    fun v hWitness => AuxiliaryTheory.MetricCone.Orthogonal2.box hVVPrimeCondition ((hOrthogonal v).smul ω) (hOrthogonalOnN v hWitness)
  have hCover18 : ∀ v ∈ N, AuxiliaryTheory.MetricCone.box (ω • ImportedGap.ratio_scalar_descends B γ v) (y v) =
      AuxiliaryTheory.MetricCone.box (AuxiliaryTheory.MetricCone.box (ω • ImportedGap.coordinateSetoid B γ v) (y v))
        ((ω * (1 / 2)) • ImportedGap.V B γ) := fun v hWitness => by
    rw [hRatioEq8]
    exact box_smul_swap_of_orthogonal hVVPrimeCondition ((hOrthogonal v).smul ω) (hOrthogonalOnN v hWitness) _
  rw [projective_op_congr N s hCover18, fibreInterp_box_smul N s hVVPrimeCondition hz]
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p u) = u :=
    Function.leftInverse_invFun (embed2 p).injective
  have hFiniteSetAux := support_fiber_limit_weighted_add p (mass_eq_one B)
    (isProjectiveTripleExtension_of_indicator hγ hI) N
    (fun v => y (Function.invFun (embed2 p) v))
    (fun v hWitness => by simpa only [hinv] using cancelsOnTriple_of_slotNonneg hγ (hy v hWitness))
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  simp only [hinv] at hFiniteSetAux
  change fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (ω • ImportedGap.coordinateSetoid B γ v) (y v)) s =
    AuxiliaryTheory.MetricCone.box (uniformLimitDensity N ω • ImportedGap.coordinateSetoid B γ (squareInterp N ω s)) (fibreInterp p N y s) at hFiniteSetAux
  have hA := (hOrthogonal (squareInterp N ω s)).smul (uniformLimitDensity N ω)
  have hY := fibreInterp_orthogonal N s hVVPrimeCondition hOrthogonalOnN
  rw [hFiniteSetAux, hRatioEq8, AuxiliaryTheory.MetricCone.box_comm (_ • ImportedGap.V B γ),
    (AuxiliaryTheory.MetricCone.Orthogonal2.box_smul_add_and_cancel hVVPrimeCondition hA _ _).1,
    ← box_smul_swap_of_orthogonal hVVPrimeCondition hA hY]
  have hle : uniformLimitDensity N ω ≤ (N.card : NNReal) * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using limitDensity_le_sum N fun _ => ω
  congr 3
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hle]
  ring

private theorem map_zero6 (B : TransportedFamily p M) : ImportedGap.V B 0 = 0 := by
  have h := V_smul B (isAdmissibleWeight_zero (p := p)) 0
  rwa [zero_smul, AuxiliaryTheory.MetricCone.zero_smul2] at h

private theorem ratio_mem_orthogonalCore (B : TransportedFamily p M) {γ : ℝ → NNReal} (hγ : isAdmissibleWeight p γ)
    (v : OnePoint (ZMod p)) :
    ImportedGap.ratio_scalar_descends B γ v ∈ AuxiliaryTheory.MetricCone.orthogonalCore (projectivePairs B fun _ => v) := by
  classical
  have hConstantCase2 : AdmissibleScale (fun _ : ℝ => v) 0 (fun t => if t = v then γ else 0) := by
    refine ⟨isAdmissibleWeight_zero, fun t => ?_, fun t μ hμ => ?_⟩
    · split_ifs
      exacts [hγ, isAdmissibleWeight_zero]
    · split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
  have h := AdmissibleScale.mem_hom_iff_intertwines B hConstantCase2
  rw [AdmissibleScale.field_eq_of_single_point_support B hConstantCase2 (s := v)
    fun u hu μ _ => by simp [hu]] at h
  simpa [map_zero6, AuxiliaryTheory.MetricCone.zero_box] using h

private theorem preimage_indicator_admissible {q : ℕ} {κ : ℝ → ℕ} (hκ : Measurable κ) (n : ℕ) :
    isAdmissibleWeight q ((κ ⁻¹' {n}).indicator Real.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator (hκ (measurableSet_singleton n)), ⟨(q : NNReal), ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ κ ⁻¹' {n}
  · simpa [h, Real.toNNReal_le_iff_le_coe] using hμ.2.le
  · simp [h]

private noncomputable def twistFamily2 (B : TransportedFamily p M) (g : finitaryGL p) : TransportedFamily p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    size2 := fun ι _ S => (B.size2 ι _).trans (B.a.size2 g ι S) }

private theorem twistFamily_F (B : TransportedFamily p M) (g : finitaryGL p) (γ : ℝ → NNReal) {d : CoordSpace p} (hd : d ≠ 0) :
    (twistFamily2 B g).F γ d = B.F γ ((g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p) d) := by
  unfold TransportedFamily.F
  split_ifs with h
  · exact congrArg (AuxiliaryTheory.FiniteRankModel.mapFiltration B.φ (B.size2 Unit)) ((B.B.weight3 ⟨γ, h⟩).F_equivariant2 g d hd)
  · rfl

private theorem twistFamily_H (B : TransportedFamily p M) (g : finitaryGL p) (γ : ℝ → NNReal) {φ : CoordDual p}
    (hφ : IsAdmissibleForm p φ) :
    (twistFamily2 B g).H γ φ =
      B.H γ (φ ∘ₗ ((g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p).symm : CoordSpace p →ₗ[ZMod p] CoordSpace p)) := by
  unfold TransportedFamily.H
  split_ifs with h
  · exact congrArg (AuxiliaryTheory.FiniteRankModel.mapFiltration B.φ (B.size2 Unit)) ((B.B.weight3 ⟨γ, h⟩).H_equivariant g φ hφ)
  · rfl

private theorem admissibleForm_comp_symm (g : finitaryGL p) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    IsAdmissibleForm p (φ ∘ₗ ((g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p).symm : CoordSpace p →ₗ[ZMod p] CoordSpace p)) := by
  refine ⟨fun h0 => hφ.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have h1 := LinearMap.congr_fun h0 ((g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p) v)
    simpa using h1
  · filter_upwards [hφ.2, (g⁻¹).2] with n hn hg
    have hg' : (g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p).symm (e p n) = e p n := hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hg', hn]

private theorem eventually_eq_zero_atTop (v : CoordSpace p) : ∀ᶠ n in atTop, v n = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact v.support.finite_toSet.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

private theorem e_apply_eq_ite (i j : ℕ) : e p i j = if i = j then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private def transvectionEquiv (ψ : CoordDual p) (w : CoordSpace p) (hw : ψ w = 0) : CoordSpace p ≃ₗ[ZMod p] CoordSpace p where
  toFun v := v + ψ v • w
  invFun v := v - ψ v • w
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv v := by simp only [map_add, map_smul, hw, smul_eq_mul, mul_zero, add_zero, add_sub_cancel_right]
  right_inv v := by simp only [map_sub, map_smul, hw, smul_eq_mul, mul_zero, sub_zero, sub_add_cancel]

private def finitaryTransvection (ψ : CoordDual p) (w : CoordSpace p) (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0) : finitaryGL p :=
  ⟨transvectionEquiv ψ w hw, by
    change ∀ᶠ n in atTop, e p n + ψ (e p n) • w = e p n
    filter_upwards [hψ] with n hn
    rw [hn, zero_smul, add_zero]⟩

private theorem finitaryTransvection_apply {ψ : CoordDual p} {w : CoordSpace p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    (v : CoordSpace p) : (finitaryTransvection ψ w hw hψ).1 v = v + ψ v • w := rfl

private theorem dualAction_transvection_coordForm {ψ : CoordDual p} {w : CoordSpace p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    {m : ℕ} (hm : w m = 0) : dualAction (finitaryTransvection ψ w hw hψ) (coordForm2 p m) = coordForm2 p m := by
  refine LinearMap.ext fun v => ?_
  change (v - ψ v • w) m = v m
  simp [hm]

private theorem exists_dual_extension (i : ℕ) {d : CoordSpace p} {φ : CoordDual p} (hφ : ∀ᶠ n in atTop, φ (e p n) = 0)
    (hd : φ d = 1) :
    ∃ g : finitaryGL p, g.1 (e p i) = d ∧ dualAction g (coordForm2 p i) = φ ∧
      (∀ j < i, φ (e p j) = 0 → g.1 (e p j) = e p j) ∧
      (∀ᶠ m in atTop, g.1 (e p m) = e p m) ∧ ∀ᶠ m in atTop, dualAction g (coordForm2 p m) = coordForm2 p m := by
  obtain ⟨k, hik, hdk, hPhiAtK⟩ :=
    ((eventually_gt_atTop i).and ((eventually_eq_zero_atTop d).and hφ)).exists
  have hik' : i ≠ k := hik.ne
  have h1 : coordForm2 p i (e p k) = 0 := by simp [coordForm_e, hik']
  have hCoordEventually : ∀ᶠ n in atTop, coordForm2 p i (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [coordForm_e, hn.ne]
  let t₁ := finitaryTransvection (coordForm2 p i) (e p k) h1 hCoordEventually
  let ψ : CoordDual p := φ + (1 - φ (e p i)) • coordForm2 p k
  have hψ : ∀ v, ψ v = φ v + (1 - φ (e p i)) * v k := fun v => rfl
  have h2 : ψ (d - (e p i + e p k)) = 0 := by
    rw [hψ]
    simp only [map_sub, map_add, hd, hPhiAtK, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      hdk, e_apply_eq_ite, hik', ↓reduceIte]
    ring
  have hPsiEventually : ∀ᶠ n in atTop, ψ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn hUpper13
    simp [hψ, hn, e_apply_eq_ite, hUpper13.ne']
  let t₂ := finitaryTransvection ψ (d - (e p i + e p k)) h2 hPsiEventually
  have hProdFixesBasis : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁).1 (e p j) = e p j := by
    intro j hji hjk hJRelation2
    change t₂.1 (t₁.1 (e p j)) = e p j
    rw [finitaryTransvection_apply, finitaryTransvection_apply]
    simp [coordForm_e, Ne.symm hji, hψ, hJRelation2, e_apply_eq_ite, hjk]
  have hg₁ : (t₂ * t₁).1 (e p i) = d := by
    change t₂.1 (t₁.1 (e p i)) = d
    have hs : coordForm2 p i (e p i) = 1 := by simp [coordForm_e]
    have hc : ψ (e p i + e p k) = 1 := by
      rw [hψ]
      simp only [map_add, hPhiAtK, Finsupp.coe_add, Pi.add_apply, e_apply_eq_ite, hik', ↓reduceIte]
      ring
    rw [finitaryTransvection_apply, finitaryTransvection_apply, hs, one_smul, hc, one_smul, add_sub_cancel]
  let χ : CoordDual p := coordForm2 p i - φ ∘ₗ (t₂ * t₁).1.toLinearMap
  have h3 : χ (e p i) = 0 := by
    change coordForm2 p i (e p i) - φ ((t₂ * t₁).1 (e p i)) = 0
    rw [hg₁, hd]
    simp [coordForm_e]
  have hChiEventually : ∀ᶠ n in atTop, χ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn hUpper13
    change coordForm2 p i (e p n) - φ ((t₂ * t₁).1 (e p n)) = 0
    rw [hProdFixesBasis n (hik.trans hUpper13).ne' hUpper13.ne' hn, hn]
    simp [coordForm_e, (hik.trans hUpper13).ne]
  let t₃ := finitaryTransvection χ (e p i) h3 hChiEventually
  have hfix : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁ * t₃).1 (e p j) = e p j := by
    intro j hji hjk hJRelation2
    change (t₂ * t₁).1 (t₃.1 (e p j)) = e p j
    have : χ (e p j) = 0 := by
      change coordForm2 p i (e p j) - φ ((t₂ * t₁).1 (e p j)) = 0
      rw [hProdFixesBasis j hji hjk hJRelation2, hJRelation2]
      simp [coordForm_e, Ne.symm hji]
    rw [finitaryTransvection_apply, this, zero_smul, add_zero, hProdFixesBasis j hji hjk hJRelation2]
  refine ⟨t₂ * t₁ * t₃, ?_, ?_, ?_, ?_, ?_⟩
  · change (t₂ * t₁).1 (t₃.1 (e p i)) = d
    rw [finitaryTransvection_apply, h3, zero_smul, add_zero, hg₁]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (t₂ * t₁ * t₃).1.surjective v
    change coordForm2 p i ((t₂ * t₁ * t₃).1.symm ((t₂ * t₁ * t₃).1 w)) = φ ((t₂ * t₁).1 (t₃.1 w))
    rw [LinearEquiv.symm_apply_apply, finitaryTransvection_apply, map_add, map_smul, hg₁, map_add, map_smul, hd]
    change coordForm2 p i w = φ ((t₂ * t₁).1 w) + (coordForm2 p i w - φ ((t₂ * t₁).1 w)) • 1
    rw [smul_eq_mul, mul_one, add_sub_cancel]
  · intro j hj hJRelation2
    exact hfix j hj.ne (hj.trans hik).ne hJRelation2
  · filter_upwards [hφ, eventually_gt_atTop k] with m hm hkm2
    exact hfix m (hik.trans hkm2).ne' hkm2.ne' hm
  · filter_upwards [eventually_eq_zero_atTop d, eventually_gt_atTop k] with m hdm hkm2
    have hmi : i ≠ m := (hik.trans hkm2).ne
    change dualAction t₂ (dualAction t₁ (dualAction t₃ (coordForm2 p m))) = coordForm2 p m
    rw [dualAction_transvection_coordForm _ _ (by simp [e_apply_eq_ite, hmi]), dualAction_transvection_coordForm _ _ (by simp [e_apply_eq_ite, hkm2.ne]),
      dualAction_transvection_coordForm _ _ (by simp [hdm, e_apply_eq_ite, hmi, hkm2.ne])]

private theorem exists_finitary_of_independent_pair {d d' : CoordSpace p} (hRatioEq8 : LinearIndependent (ZMod p) ![d, d']) :
    ∃ g : finitaryGL p, g.1 (e p 0) = d ∧ g.1 (e p 1) = d' := by
  rw [LinearIndependent.pair_iff] at hRatioEq8
  obtain ⟨l, hl⟩ : ∃ l, d l ≠ 0 := by
    by_contra h
    push Not at h
    have hDEqZero : d = 0 := Finsupp.ext fun l => by simpa using h l
    exact one_ne_zero (hRatioEq8 1 0 (by simp [hDEqZero])).1
  have hφ : ((d l)⁻¹ • coordForm2 p l) d = 1 := inv_mul_cancel₀ hl
  have hScaledCoordEventuallyZero : ∀ᶠ n in atTop, ((d l)⁻¹ • coordForm2 p l) (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [coordForm_e, hn.ne]
  obtain ⟨g₂, hg₂, -, -, -, -⟩ := exists_dual_extension 0 hScaledCoordEventuallyZero hφ
  obtain ⟨u, rfl⟩ := g₂.1.surjective d'
  have hRemainderNeZero : u - u 0 • e p 0 ≠ 0 := by
    intro h
    have hu : u 0 • e p 0 = u := (sub_eq_zero.1 h).symm
    have := (hRatioEq8 (u 0) (-1) (by rw [← hg₂, ← map_smul, hu, neg_one_smul, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨l', hl'⟩ : ∃ l', (u - u 0 • e p 0) l' ≠ 0 := by
    by_contra h
    push Not at h
    exact hRemainderNeZero (Finsupp.ext fun l => by simpa using h l)
  have hLPrimeNeZero : l' ≠ 0 := by
    rintro rfl
    simp [e_apply_eq_ite] at hl'
  have hχ : (((u - u 0 • e p 0) l')⁻¹ • coordForm2 p l') (u - u 0 • e p 0) = 1 := inv_mul_cancel₀ hl'
  have hRemCoordEventuallyZero : ∀ᶠ n in atTop, (((u - u 0 • e p 0) l')⁻¹ • coordForm2 p l') (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l'] with n hn
    simp [coordForm_e, hn.ne]
  obtain ⟨h, hh₁, -, hfix, -, -⟩ := exists_dual_extension 1 hRemCoordEventuallyZero hχ
  have hh₀ : h.1 (e p 0) = e p 0 := hfix 0 one_pos (by simp [coordForm_e, hLPrimeNeZero])
  have ht : coordForm2 p 1 (u 0 • e p 0) = 0 := by simp [coordForm_e]
  have hCoordOneEventuallyZero : ∀ᶠ n in atTop, coordForm2 p 1 (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [coordForm_e, hn.ne]
  refine ⟨g₂ * h * finitaryTransvection (coordForm2 p 1) (u 0 • e p 0) ht hCoordOneEventuallyZero, ?_, ?_⟩
  · change g₂.1 (h.1 (e p 0 + coordForm2 p 1 (e p 0) • (u 0 • e p 0))) = d
    simp [coordForm_e, hh₀, hg₂]
  · change g₂.1 (h.1 (e p 1 + coordForm2 p 1 (e p 1) • (u 0 • e p 0))) = g₂.1 u
    have hs : coordForm2 p 1 (e p 1) = 1 := by simp [coordForm_e]
    rw [hs, one_smul, map_add, hh₁, map_smul, hh₀, sub_add_cancel]


def ratIndicator (γ : ℝ → ℝ≥0) : M.F := field B (hom (base_proof N) γ) fun t => hom (fiberDensity N s t) γ

def weightTarget (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := squareInterp N (γ μ / μ.toNNReal) s

theorem admissibleScale_of_agree_on_support (hγ : isAdmissibleWeight p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    AdmissibleScale (weightTarget N s γ') (hom (base_proof N) γ) fun t => hom (fiberDensity N s t) γ := by
  refine ⟨ZeroPreservingLipschitz.admissible_hom (zeroPreservingLipschitz_baseProof N) hγ,
    fun t => ZeroPreservingLipschitz.admissible_hom (zeroPreservingLipschitz_importedGapProof N s t) hγ, fun t μ hμ => ?_⟩
  obtain ⟨h0, ht⟩ := target_eq_of_hom_pointCoeff_ne_zero N s t hμ
  simp only [weightTarget]
  rw [← h μ h0]
  exact ht

theorem admissibleScale_weightTarget (hγ : isAdmissibleWeight p γ) : AdmissibleScale (weightTarget N s γ) (hom (base_proof N) γ) fun t => hom (fiberDensity N s t) γ := by
  exact admissibleScale_of_agree_on_support N s hγ fun _ _ => rfl

theorem admissibleScales_of_disjoint (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    AdmissibleScale (weightTarget N s (γ + γ')) (hom (base_proof N) γ) (fun t => hom (fiberDensity N s t) γ) ∧
      AdmissibleScale (weightTarget N s (γ + γ')) (hom (base_proof N) γ') fun t => hom (fiberDensity N s t) γ' := by
  refine ⟨admissibleScale_of_agree_on_support N s hγ fun μ hμ => ?_, admissibleScale_of_agree_on_support N s hγ' fun μ hμ => ?_⟩
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_left hμ]
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_right hμ]

theorem interpField_add_of_disjoint (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    ratIndicator B N s (γ + γ') = ratIndicator B N s γ ⊞₂ ratIndicator B N s γ' := by
  obtain ⟨h1, h2⟩ := admissibleScales_of_disjoint N s hγ hγ' h0
  rw [ratIndicator, ratIndicator, ratIndicator, ← AdmissibleScale.field_add B h1 h2,
    ZeroPreservingLipschitz.hom_add_of_disjoint (zeroPreservingLipschitz_baseProof N) h0]
  congr 1
  funext t
  exact ZeroPreservingLipschitz.hom_add_of_disjoint
    (zeroPreservingLipschitz_importedGapProof N s t) h0

theorem interpField_smul_indicator {I : Set ℝ} (hγ : isAdmissibleWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    ratIndicator B N s (ω • γ) = base_proof N ω • V B γ ⊞₂ uniformLimitDensity N ω • ratio_scalar_descends B γ (squareInterp N ω s) := by
  have hConstantCase2 := admissibleScale_of_agree_on_support N s (isAdmissibleWeight_smul ω hγ) (γ' := ω • γ) fun _ _ => rfl
  have hhom : ∀ f : NNReal → NNReal, f 0 = 0 → hom f (ω • γ) = f ω • γ := fun f hf => by
    subst hI
    exact hom_smul_indicator f hf ω I
  have hHomSmul : ∀ t, hom (fiberDensity N s t) (ω • γ) = fiberDensity N s t ω • γ := fun t =>
    hhom _ (zeroPreservingLipschitz_importedGapProof N s t).zero
  rw [ratIndicator, AdmissibleScale.field_eq_of_single_point_support B hConstantCase2 (s := squareInterp N ω s)
    fun u hu μ _ => ?_]
  · rw [hhom _ (zeroPreservingLipschitz_baseProof N).zero, hHomSmul,
      V_smul B hγ, ratio_smul_weight B hγ]
    simp [fiberDensity]
  · rw [hHomSmul]
    simp [fiberDensity, Ne.symm hu]

private theorem transportedInterp_zero (B : TransportedFamily p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    ratIndicator B N s 0 = 0 := by
  have h := interpField_smul_indicator B N s isAdmissibleWeight_zero (Set.indicator_empty _).symm (0 : NNReal)
  rw [zero_smul, (zeroPreservingLipschitz_baseProof N).zero,
    uniformLimitDensity_zero N, AuxiliaryTheory.MetricCone.zero_smul2, AuxiliaryTheory.MetricCone.zero_smul2,
    AuxiliaryTheory.MetricCone.box_zero] at h
  exact h

theorem dist_rat_indicator_le (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (ratIndicator B N s γ) (ratIndicator B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key : ∀ f : NNReal → NNReal, ZeroPreservingLipschitz (N.card : NNReal) f → ∀ μ ∈ Set.Ico 1 (p : ℝ),
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε := fun f hf μ hμ => by
    have h1 := ZeroPreservingLipschitz.hom_lipschitz_of_pos (γ := γ) (γ' := γ') hf
      (by linarith [hμ.1] : (0 : ℝ) < μ)
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact AdmissibleScale.dist_field_le B (admissibleScale_of_agree_on_support N s hγ fun _ _ => rfl)
    (admissibleScale_of_agree_on_support N s hγ' fun _ _ => rfl) (by positivity)
    (key _ (zeroPreservingLipschitz_baseProof N))
    fun t => key _ (zeroPreservingLipschitz_importedGapProof N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.isCancelledAll (y v))

def HasInterpolationFormula (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  fibreInterp p N (fun v => ratio_scalar_descends B γ v ⊞₂ y v) s = ratIndicator B N s γ ⊞₂ fibreInterp p N y s

theorem interpolationFormula_zero : HasInterpolationFormula B N s y 0 := by
  have hl : ∀ v, B.F 0 (projectiveVector v) = 0 := fun v =>
    F_eq_zero_of_zero_on_interval B isAdmissibleWeight_zero (projectiveVector_ne_zero v) fun _ _ => rfl
  simp only [HasInterpolationFormula, ImportedGap.ratio_scalar_descends, hl, AuxiliaryTheory.MetricCone.zero_box, transportedInterp_zero]

include hy

theorem HasInterpolationFormula.add_disjoint_smul_indicator {I : Set ℝ} (hγ : isAdmissibleWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : HasInterpolationFormula B N s y γ') : HasInterpolationFormula B N s y (ω • γ + γ') := by
  have hSupport15 := isAdmissibleWeight_smul ω hγ
  have hDisjointProd : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (γ μ), h0 μ, mul_zero]
  have hCover18 : ∀ v ∈ N, AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B (ω • γ + γ') v) (y v) =
      AuxiliaryTheory.MetricCone.box (ω • ImportedGap.ratio_scalar_descends B γ v)
        (AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ' v) (y v)) := fun v hWitness => by
    rw [ratio_add_eq_box B hSupport15 hγ' v, ← ratio_smul_weight B hγ ω v]
    exact AuxiliaryTheory.MetricCone.orthogonalCore.box_assoc2 (ratio_mem_orthogonalCore B hSupport15 v)
      (AuxiliaryTheory.MetricCone.orthogonalCore.admissibleMultiplicityFamilies (ratio_mem_orthogonalCore B hγ' v))
      (defectBound_of_cancelled (hy v hWitness) _)
  have hpos : ∀ v ∈ N, SlotIndex B γ (AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ' v) (y v)) := fun v hWitness =>
    SlotIndex.box (nonneg_grams_point_of_disjoint hγ' hγ h0 v)
      (nonneg_grams_of_cancelled hγ (hy v hWitness))
  have hX : AuxiliaryTheory.MetricCone.box ((((N.card : NNReal) * ω - uniformLimitDensity N ω) / 2) • V B γ)
      (uniformLimitDensity N ω • ImportedGap.ratio_scalar_descends B γ (squareInterp N ω s)) = ratIndicator B N s (ω • γ) :=
    (interpField_smul_indicator B N s hγ hI ω).symm
  have hY : fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ' v) (y v)) s =
      AuxiliaryTheory.MetricCone.box (ratIndicator B N s γ') (fibreInterp p N y s) := h
  obtain ⟨h1, h2⟩ := admissibleScales_of_disjoint N s hSupport15 hγ' hDisjointProd
  unfold HasInterpolationFormula
  rw [projective_op_congr N s hCover18, fibreInterp_indicator_smul hγ hI ω N hpos s, hX,
    hY, interpField_add_of_disjoint B N s hSupport15 hγ' hDisjointProd]
  exact (AuxiliaryTheory.MetricCone.orthogonalCore.box_assoc2 (AdmissibleScale.mem_hom_iff_intertwines B h1)
    (AuxiliaryTheory.MetricCone.orthogonalCore.admissibleMultiplicityFamilies (AdmissibleScale.mem_hom_iff_intertwines B h2))
    (defectBound_of_cancelled
      ((TransportedFamily.isFibreClosedCone_cancelled B).fib N y s hy) _)).symm

theorem interpolationFormula_simple_weight {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    isAdmissibleWeight p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      HasInterpolationFormula B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    have h : (fun μ => if κ μ < 0 then c (κ μ) * μ.toNNReal else 0) = (0 : ℝ → NNReal) := by
      funext μ
      simp
    rw [h]
    exact ⟨isAdmissibleWeight_zero, interpolationFormula_zero B N s⟩
  | succ n ih =>
    have h : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal +
          fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with hl | he | hg
      · simp [hl, Nat.lt_succ_of_lt hl, hl.ne]
      · simp [he]
      · simp [show ¬ κ μ < n + 1 by omega, show κ μ ≠ n by omega, show ¬ κ μ < n by omega]
    rw [h]
    have hb := preimage_indicator_admissible (q := p) hκ n
    refine ⟨isAdmissibleWeight_add (isAdmissibleWeight_smul _ hb) ih.1,
      HasInterpolationFormula.add_disjoint_smul_indicator B N s hy hb rfl (c n) ih.1 (fun μ => ?_) ih.2⟩
    by_cases hμ : κ μ = n <;> simp [hμ]

omit hy [Fact p.Prime] in
theorem exists_measurable_weight_approx (hγ : isAdmissibleWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨fun μ => ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1, ?_, fun μ hμ => ?_⟩
  · exact Nat.measurable_floor.comp
      (hγ.1.coe_nnreal_real.div (measurable_const.mul measurable_id))
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hDeltaCastPos : (0 : ℝ) < δ := hδ
  have hDeltaMuPos : 0 < (δ : ℝ) * μ := mul_pos hDeltaCastPos hμ0
  have hx0 : 0 ≤ (γ μ : ℝ) / (δ * μ) := div_nonneg (NNReal.coe_nonneg _) hDeltaMuPos.le
  have hGammaMuLeC : (γ μ : ℝ) ≤ C := NNReal.coe_le_coe.mpr (hC ⟨μ, hμ, rfl⟩)
  have hCCastNonneg : (0 : ℝ) ≤ C := C.2
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · rw [div_le_div_iff₀ hDeltaMuPos hDeltaCastPos]
    have h1 : (γ μ : ℝ) * δ ≤ C * δ := mul_le_mul_of_nonneg_right hGammaMuLeC hDeltaCastPos.le
    have h2 : (C : ℝ) * δ ≤ C * (δ * μ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hDeltaCastPos.le hμ.1) hCCastNonneg
    linarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ))
    rw [le_div_iff₀ hDeltaMuPos] at h1
    rw [div_lt_iff₀ hDeltaMuPos] at h2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hμ.2]

theorem interpolationFormula_of_admissible (hγ : isAdmissibleWeight p γ) : HasInterpolationFormula B N s y γ := by
  set R := √(B.m.real Set.univ)
  set k : ℝ := (Fintype.card (OnePoint (ZMod p)) : ℝ)
  set K : ℝ := (p : ℝ) * (N.card * R) + (2 + k) * (N.card * p * R) with hKEq
  have hK : 0 ≤ K := by positivity
  have key : ∀ δ : NNReal, 0 < δ →
      dist (fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ v) (y v)) s)
        (AuxiliaryTheory.MetricCone.box (ratIndicator B N s γ) (fibreInterp p N y s)) ≤ δ * K := by
    intro δ hδ
    obtain ⟨κ, n, hκ, hk⟩ := exists_measurable_weight_approx hγ hδ
    set γ' : ℝ → NNReal := fun μ => if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
      with hIndicator4
    have hGammaPrimeConditions : isAdmissibleWeight p γ' ∧ HasInterpolationFormula B N s y γ' :=
      interpolationFormula_simple_weight B N s hy hκ (fun j => (j : NNReal) * δ) n
    obtain ⟨hγ', hf'⟩ := hGammaPrimeConditions
    have hd : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      obtain ⟨hlt, hb⟩ := hk μ hμ
      simp only [hIndicator4, hlt, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by linarith [hμ.1] : (0 : ℝ) ≤ μ)]
      exact hb
    have hε : (0 : ℝ) ≤ δ * p := by positivity
    have hL : dist (fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ v) (y v)) s)
        (fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ' v) (y v)) s) ≤
          N.card * (δ * p * R) := by
      refine (dist_fibreInterp_le_sum N _ _ s).trans ?_
      calc ∑ v ∈ N, dist (AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ v) (y v))
            (AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ' v) (y v))
          ≤ ∑ _v ∈ N, δ * p * R := Finset.sum_le_sum fun v _ => by
            refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
            rw [dist_self, add_zero]
            exact dist_embed_le_sqrt_sum B hγ hγ' (projectiveVector_ne_zero v) hε hd
        _ = N.card * (δ * p * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBoxDistBound : dist (AuxiliaryTheory.MetricCone.box (ratIndicator B N s γ') (fibreInterp p N y s))
        (AuxiliaryTheory.MetricCone.box (ratIndicator B N s γ) (fibreInterp p N y s)) ≤ (2 + k) * (N.card * (δ * p) * R) := by
      refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero, dist_comm]
      exact dist_rat_indicator_le B N s hγ hγ' hε hd
    have hf'' : fibreInterp p N (fun v => AuxiliaryTheory.MetricCone.box (ImportedGap.ratio_scalar_descends B γ' v) (y v)) s =
        AuxiliaryTheory.MetricCone.box (ratIndicator B N s γ') (fibreInterp p N y s) := hf'
    calc _ ≤ _ := dist_triangle _ (AuxiliaryTheory.MetricCone.box (ratIndicator B N s γ') (fibreInterp p N y s)) _
      _ ≤ N.card * (δ * p * R) + (2 + k) * (N.card * (δ * p) * R) :=
          add_le_add (by rw [← hf'']; exact hL) hBoxDistBound
      _ = δ * K := by rw [hKEq]; ring
  unfold HasInterpolationFormula
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hδ : 0 < (ε / (K + 1)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  refine (key _ hδ).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

omit hy in
theorem fibreInterp_eq_interpField (hγ : isAdmissibleWeight p γ) : fibreInterp p N (ratio_scalar_descends B γ) s = ratIndicator B N s γ := by
  have h := interpolationFormula_of_admissible B N s (y := fun _ => 0)
    (fun _ _ => (TransportedFamily.isFibreClosedCone_cancelled B).cone.zero) hγ
  have h0 : fibreInterp p N (fun _ => (0 : M.F)) s = 0 := supportFiberLimit_zero p _ _
  unfold HasInterpolationFormula at h
  simpa only [AuxiliaryTheory.MetricCone.box_zero, h0] using h

omit hy in
theorem exists_renaming_transport {d d' : CoordSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : TransportedFamily p M, B'.m = B.m ∧
    (∀ y, B.isCancelledAll y → B'.isCancelledAll y) ∧ ∀ γ, isAdmissibleWeight p γ → ∀ v, B.F γ (pencilLine p d d' v) = ratio_scalar_descends B' γ v := by
  obtain ⟨g, hg0, hg1⟩ := exists_finitary_of_independent_pair hd
  refine ⟨twistFamily2 B g, rfl, fun y hy d₁ φ hφ hAux => ?_, fun γ _ v => ?_⟩
  · have hd₁ : d₁ ≠ 0 := fun h => hAux (by rw [h, map_zero])
    rw [twistFamily_F B g 1 hd₁, twistFamily_H B g 1 hφ]
    exact hy _ _ (admissibleForm_comp_symm g hφ) (by simpa using hAux)
  · change B.F γ (pencilLine p d d' v) = (twistFamily2 B g).F γ (projectiveVector v)
    rw [twistFamily_F B g γ (projectiveVector_ne_zero v)]
    congr 1
    rcases v with _ | t
    · simp [projectiveVector, pencilLine, hg1]
    · simp [projectiveVector, pencilLine, hg0, hg1]

end AuxiliaryTheory.PrimeCoordinates.ImportedGap
