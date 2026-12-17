/- Reading edition
Combines digit extension identities and projection commutation to establish iterated level
estimates, identifies diagonal partitions, and constructs equivariant shift models.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

private theorem symmetric_up_succ {x : LevelFunction W j} (hx : EquivariantPolarFamily x) : EquivariantPolarFamily (x.up (j + 1)) :=
  ⟨hx.eqv.comp (balanced_reduce (Nat.le_succ j)), fun _ hE =>
      hx.inFixedPolar _ (hE.comp (balanced_reduce (Nat.le_succ j)))⟩

private theorem prependDigit_eq_pre_one (x : LevelFunction W j) : prependDigit x = pre 1 x := funext fun L => by simp [prependDigit, pre]

private theorem up_prependDigit_eq_prependDigit_up (x : LevelFunction W j) : (prependDigit x).up (j + 1 + 1) = prependDigit (x.up (j + 1)) :=
  funext fun L => by
  have low : basePDigit p 0 ∘ reduce2 p (j + 1) ∘ L = basePDigit p 0 ∘ L :=
      funext fun ω => digit_reduce (by omega) (by omega) _
  have high : down3 p j ∘ reduce2 p (j + 1) ∘ L = reduce2 p j ∘ down3 p (j + 1) ∘ L :=
    funext fun ω => (DigitPartitionGeometry.reduce_down (Nat.le_succ j) _).symm
  simp only [LevelFunction.up, prependDigit, low, high]

theorem preserve_relation_under_pre (hSmulBox : PreLineDecomposition) (hPreTransform : PreTransformBounds) :
    PrependDigitComparisonLift := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨hXPolar, hNormSq, hPolar⟩, ⟨lx, hLy, lq⟩, split⟩ := h
  have one : ∀ {k} {y : LevelFunction W k}, Le y (partitionValue W) → Le y fun E => (1 : ℝ≥0) • partitionValue W E := fun hy => by
    simpa using hy
  have hXPolarBound := hPreTransform hXPolar (one lx)
  have hNormSqBound := hPreTransform hNormSq (one hLy)
  have hPolarBound := hPreTransform hPolar lq
  have nu := symmetric_up_succ hNormSq
  refine ⟨⟨prependDigit_eq_pre_one x ▸ hXPolarBound.1, prependDigit_eq_pre_one x' ▸ hNormSqBound.1, hPolarBound.1⟩, ⟨?_, ?_, hPolarBound.2.1⟩, ?_⟩
  · rw [prependDigit_eq_pre_one]
    simpa using hXPolarBound.2.1
  · rw [prependDigit_eq_pre_one]
    simpa using hNormSqBound.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : Uniform2 (pair2 (pair2 (basePDigit p 0 ∘ A₁) (basePDigit p 0 ∘ A₂))
      (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂))) :=
    (DigitPartitionGeometry.nondegenerate_comp_bijective hA ((digit_zero_down_bijective (j + 1)).prodMap
        (digit_zero_down_bijective (j + 1)))).comp
      (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := uniform_pair_iff.1 all
  have hPairIndep : Indep (pair2 (pair2 (basePDigit p 0 ∘ A₁) (basePDigit p 0 ∘ A₂))
      (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂))) Z :=
    hi.mono (DigitPartitionGeometry.determined_comp (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((basePDigit p 0 a.1, basePDigit p 0 a.2), (down3 p (j + 1) a.1, down3 p (j + 1) a.2)))
          (pair2 A₁ A₂)) fun _ _ e => e
  have hIndepSplit := indep_pair_of_pair_indep hNB hPairIndep
  have hDownPairIndepZ := TowerApproximation.indep_of_determined_left hPairIndep (TowerApproximation.snd_factors_through_pair _ _)
  have hDownLeftDetermined : determinedBy (down3 p (j + 1) ∘ A₁) (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have hDownRightDetermined : determinedBy (down3 p (j + 1) ∘ A₂) (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have hShiftAux : ∀ (y : LevelFunction W (j + 1)), EquivariantPolarFamily y → ∀ s : ℤ,
      Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z)
              (y (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.invariant_of_uniform (uniform_pair_iff.1 (nondegenerate_line_point_pair hB s)).1).mono (line_point_factors_through hDownLeftDetermined hDownRightDetermined s)
  have hEquivMono := (nu.eqv.invariant_of_uniform (uniform_pair_iff.1 hB).2.1).mono hDownRightDetermined
  have hCFixed : ∀ v, Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (TowerApproximation.snd_factors_through_pair _ _)
  have hTripleFixed : ∀ v : Fin 3, Invariant2 (pair2 (pair2 (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂)) Z)
      ((l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1)
          (down3 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => fixed_box (fixed_box (fixed_smul (hShiftAux x hXPolar _) l) (fixed_smul hEquivMono l)) (hCFixed v)
  have label : ∀ v : Fin 3, (l • prependDigit x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • partitionValue W (pair2 (basePDigit p 0 ∘ A₁) (basePDigit p 0 ∘ A₂)) ⊞₂
        ((l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1)
            (down3 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [up_prependDigit_eq_prependDigit_up, prependDigit_eq_pre_one, prependDigit_eq_pre_one, ← smul_box, hSmulBox hXPolar (one lx) nu A₁ A₂ hA,
        one_smul, smul_box, smul_box]
    exact (dist_box_and_assoc_of_indep hIndepSplit ((polar_partitionElement hN.1).smul l) (fixed_smul (partitionElement_fixedByStabilizer hN.1) l)
      (fixed_box (fixed_smul (hShiftAux x hXPolar _) l) (fixed_smul hEquivMono l)) (hCFixed v)).2.symm
  have hLiftedSum : (cutThreePointAtSix θ fun v => (l • prependDigit x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • (prependDigit x').up (j + 1 + 1) A₂)
      ⊞₂ c v) =
      R • partitionValue W (pair2 (basePDigit p 0 ∘ A₁) (basePDigit p 0 ∘ A₂)) ⊞₂ cutThreePointAtSix θ fun v =>
        (l • x (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) (sampleDegrees v)) ⊞₂ l • x'.up (j + 1)
            (down3 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have hTripleSubTheta : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [cutThreePointAtSix, eval_int_add_indep_partition (injective_cast_zero_two_three hp) hN hIndepSplit hTripleFixed l 6, Nat.cast_ofNat,
      weight_cut_scaled_partition_box hN hIndepSplit (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hTripleFixed 6) weight, hTripleSubTheta]
  have hPreCutEq : (pre R q (linearCombo A₁ A₂ 6) ⊞₂ R • (prependDigit x').up (j + 1 + 1) A₂) ⊞₂ cutThreePointAtSix θ c =
      R • partitionValue W (pair2 (basePDigit p 0 ∘ A₁) (basePDigit p 0 ∘ A₂)) ⊞₂
        ((q (linearCombo (down3 p (j + 1) ∘ A₁) (down3 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1)
            (down3 p (j + 1) ∘ A₂)) ⊞₂ cutThreePointAtSix θ c) := by
    have hSmulPrepend : R • prependDigit (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [prependDigit, pre, smul_box]
    rw [up_prependDigit_eq_prependDigit_up, hSmulPrepend, hSmulBox hPolar lq (DigitPartitions.symmetric_smul nu R) A₁ A₂ hA 6]
    exact (dist_box_and_assoc_of_indep hIndepSplit ((polar_partitionElement hN.1).smul R) (fixed_smul (partitionElement_fixedByStabilizer hN.1) R)
      (fixed_box (hShiftAux q hPolar 6) (fixed_smul hEquivMono R)) (fixed_cut_three_point hp hIndepSplit.2.1 hCFixed θ)).2.symm
  rw [hLiftedSum, hPreCutEq]
  exact (pow_le_pow_left₀ dist_nonneg (EquivariantPartitions.dist_box_le_right _ _ _) 2).trans
      (split _ _ Z c hB hDownPairIndepZ hc)

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

private theorem nondegenerate_of_inverse_maps {α β : Type} [Fintype α] [Fintype β] {V : SampleDomain → α} (h : Uniform2 V)
    (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : Uniform2 fun ω => f (V ω) :=
  DigitPartitionGeometry.nondegenerate_comp_bijective h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem independent_box_rotate {Γ Δ : Type} {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]
    {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y)
    (hy' : Invariant2 Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [box_comm y' (x ⊞₂ y), (dist_box_and_assoc_of_indep h hN hx hy hy').2]

theorem commute_pre_and_scaling : ProjectionPreCommutation := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', hEProp, ind⟩ := exists_uniform_indep (ZMod (p ^ (j + 1))) hE.1
  have u : Uniform2 (pair2 E E') := uniform_pair_iff.2 ⟨hE, hEProp, ind.symm⟩
  obtain ⟨κ, hκ⟩ := exists_down_add_carry (p := p) j
  have four : Uniform2 fun ω => ((basePDigit p 0 (E ω), basePDigit p 0 (E' ω)), (down3 p j (E ω), down3 p j (E' ω))) :=
    (DigitPartitionGeometry.nondegenerate_comp_bijective u ((digit_zero_down_bijective j).prodMap (digit_zero_down_bijective j))).comp
      (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))
  let N : SampleDomain → ZMod p := basePDigit p 0 ∘ E
  let N' : SampleDomain → ZMod p := basePDigit p 0 ∘ E'
  let L : SampleDomain → ZMod (p ^ j) := down3 p j ∘ E
  let L' : SampleDomain → ZMod (p ^ j) := down3 p j ∘ E'
  let S : SampleDomain → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : Uniform2 (pair2 N (pair2 N' (pair2 L' S))) :=
      nondegenerate_of_inverse_maps four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : Uniform2 (pair2 N' (pair2 N (pair2 S L'))) :=
      nondegenerate_of_inverse_maps four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : Uniform2 (pair2 N (pair2 N' (pair2 L L'))) := nondegenerate_of_inverse_maps four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨hNondegA, hA₁, iA⟩ := uniform_pair_iff.1 hA
  obtain ⟨hFirst, hA₂, hIndepPair⟩ := uniform_pair_iff.1 hA₁
  obtain ⟨hNondegenerate, uS, -⟩ := uniform_pair_iff.1 hA₂
  obtain ⟨-, hB₁, hIndepB⟩ := uniform_pair_iff.1 hB
  obtain ⟨-, -, iB'⟩ := uniform_pair_iff.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := uniform_pair_iff.1 hC
  obtain ⟨-, hNondegC, hIndepC⟩ := uniform_pair_iff.1 hC₁
  obtain ⟨hFirstMem, -, hPairBound⟩ := uniform_pair_iff.1 (DigitPartitionGeometry.nondegenerate_pair_add_left u)
  have hDetFwd : determinedBy (pair2 N' fun ω => E ω + E' ω) (pair2 N' (pair2 N S)) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (digit_zero_down_bijective j).1 ?_⟩
    simp only [Prod.mk.injEq, digit_zero_add, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have hDetBwd : determinedBy (pair2 N' (pair2 N S)) (pair2 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (basePDigit p 0) e.2
    have h := congrArg (down3 p j) e.2
    rw [digit_zero_add, digit_zero_add, e.1] at d
    have hCancel := add_right_cancel d
    rw [hκ, hκ, e.1, hCancel] at h
    exact ⟨e.1, hCancel, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (rename2 g E)
    rw [smul_comm, hq.eqv g E hE]
  have hEqvSmul : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (uniform_pair_iff (E := basePDigit p 0 ∘ E) (E' := down3 p j ∘ E)).1
      (DigitPartitionGeometry.nondegenerate_comp_bijective hE (digit_zero_down_bijective j))
    show g • ρ • pre R q E = ρ • pre R q (rename2 g E)
    rw [smul_comm, pre, pre, smul_box2, smul_comm g R, smul_partitionElement g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := partitionValue W N'
  set Q := ρ • q L'
  set F' := l • partitionValue W fun ω => E ω + E' ω with hF'
  have hPolar2 : InFixedPolar a := polar_partitionElement hFirst.1
  have fa : Invariant2 N' a := partitionElement_fixedByStabilizer hFirst.1
  have nb : InFixedPolar (l • partitionValue W N) := (polar_partitionElement hNondegA.1).smul l
  have fb : Invariant2 N (l • partitionValue W N) := (stabilizer_fixed_closed_subcone N).1.smul l _ (partitionElement_fixedByStabilizer hNondegA.1)
  have hFixedS : Invariant2 S (l • partitionValue W S) := (stabilizer_fixed_closed_subcone S).1.smul l _ (partitionElement_fixedByStabilizer uS.1)
  have hFixedQ : Invariant2 L' Q := (stabilizer_fixed_closed_subcone L').1.smul ρ _ (hq.eqv.invariant_of_uniform hNondegenerate)
  have hPolarF : InFixedPolar F' := (polar_partitionElement hFirstMem.1).smul l
  have hFixedF : Invariant2 (fun ω => E ω + E' ω) F' := (stabilizer_fixed_closed_subcone _).1.smul l _ (partitionElement_fixedByStabilizer hFirstMem.1)
  have hDetN : determinedBy N' E' := fun _ _ e => congrArg (basePDigit p 0) e
  have hDetL : determinedBy L' E' := fun _ _ e => congrArg (down3 p j) e
  have hSmulMem : ∀ c : ℝ≥0, Invariant2 N' (c • a) := fun c => (stabilizer_fixed_closed_subcone N').1.smul c _ fa
  have hFixedBox : Invariant2 E' (Q ⊞₂ s • a) := (stabilizer_fixed_closed_subcone E').1.box _ (hFixedQ.mono hDetL) _ ((hSmulMem s).mono hDetN)
  have key : ρ • pre R q E' ⊞₂ F' = l • partitionValue W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • partitionValue W S)) := by
    have hIndep : Indep N' (pair2 N S) := hIndepB.mono (EquivariantIndependence.factors_through_self _) fun _ _ e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • partitionValue W N ⊞₂ l • partitionValue W S) := by
      rw [hF', ← smul_box, ← smul_box, ← smul_box,
          ← (partitionElement_pair_of_indep (hPairBound.symm.mono hDetN (EquivariantIndependence.factors_through_self _))).1,
        partitionElement_eq_of_refines hDetFwd hDetBwd, (partitionElement_pair_of_indep hIndep).1,
            (partitionElement_pair_of_indep (iB'.mono (EquivariantIndependence.factors_through_self _) (EquivariantIndependence.fst_factors_through_pair _ _))).1]
    have o₁ : determinedBy S (pair2 N' (pair2 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : determinedBy N' (pair2 N' (pair2 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have hDetPair : determinedBy L' (pair2 N' (pair2 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have hPartitionSumFixed : Invariant2 (pair2 N' (pair2 L' S)) (l • partitionValue W S ⊞₂ l • a) :=
        (stabilizer_fixed_closed_subcone _).1.box _ (hFixedS.mono o₁) _ ((hSmulMem l).mono o₂)
    have hQSumFixed : Invariant2 (pair2 N' (pair2 L' S)) (Q ⊞₂ s • a) :=
        (stabilizer_fixed_closed_subcone _).1.box _ (hFixedQ.mono hDetPair) _ ((hSmulMem s).mono o₂)
    have prod := (indep_product_formulas hIndepPair (hPolar2.smul l) (hPolar2.smul s) (by rw [smul_box_smul_same]; exact hPolar2.smul _)
        (hSmulMem l) (hSmulMem s)
      (hFixedS.mono (EquivariantIndependence.snd_factors_through_pair _ _)) (hFixedQ.mono (EquivariantIndependence.fst_factors_through_pair _ _))).2.2
    rw [pre, smul_box, smul_smul, box_comm _ Q, ← hs, ← MetricCone2.box_smul_box_smul_add,
      box_comm (Q ⊞₂ s • a ⊞₂ l • a) F', box_comm (Q ⊞₂ s • a) (l • a),
      ← independent_box_rotate hPairBound hPolarF hFixedF ((hSmulMem l).mono hDetN) hFixedBox, box_comm F' (l • a), split,
      independent_box_rotate iA nb fb (hFixedS.mono o₁) ((hSmulMem l).mono o₂), independent_box_rotate iA nb fb hPartitionSumFixed hQSumFixed,
          box_comm (l • partitionValue W S) (l • a),
      box_comm Q (s • a), prod, smul_box_smul_same, add_comm l s, box_comm (l • partitionValue W S) Q]

  have fU : Invariant2 (pair2 L L') (Q ⊞₂ l • partitionValue W S) :=
      (stabilizer_fixed_closed_subcone _).1.box _ (hFixedQ.mono (EquivariantIndependence.snd_factors_through_pair _ _)) _
    (hFixedS.mono fun _ _ e => by simp only [pair2, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have hDetE : determinedBy E (pair2 N L) := fun _ _ e => (digit_zero_down_bijective j).1 e
  have hDetNL : determinedBy (pair2 N L) E := fun _ _ e => by simp only [pair2, N, L, Function.comp, e]
  calc projectedShift W l (fun E => ρ • pre R q E) E = stabilizerProj E (ρ • pre R q E' ⊞₂ F') := projected_shift_eq_of_pair hEqvSmul l u
    _ = stabilizerProj (pair2 N L) (l • partitionValue W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • partitionValue W S))) := by
      rw [key, stabilizer_proj_eq_of_mutual_dep hDetE hDetNL]
    _ = l • partitionValue W N ⊞₂ stabilizerProj L (Q ⊞₂ l • partitionValue W S) :=
      pair_proj_nested_box_of_indep iC hIndepC (EquivariantIndependence.fst_factors_through_pair _ _) nb fb (hPolar2.smul _) (hSmulMem _) fU
    _ = pre l (projectedShift W l fun E => ρ • q E) E := by rw [pre, projected_shift_eq_of_pair eqv l hNondegC]

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

private theorem slot_compression_down_nondegenerate_indep {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    Uniform2 (basePDigit p 0 ∘ L) ∧ Uniform2 (down3 p j ∘ L) ∧ Indep (basePDigit p 0 ∘ L) (down3 p j ∘ L) :=
  uniform_pair_iff.1 (DigitPartitionGeometry.nondegenerate_comp_bijective hL (digit_zero_down_bijective j))

private theorem partition_eq_first_digit_box_tail {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    partitionValue W L = partitionValue W (basePDigit p 0 ∘ L) ⊞₂ partitionValue W (down3 p j ∘ L) := by
  rw [← (partitionElement_pair_of_indep (slot_compression_down_nondegenerate_indep hL).2.2).1]
  exact partitionElement_eq_of_refines (fun _ _ e => (digit_zero_down_bijective j).1 e) fun _ _ e => by
    simp only [pair2, Function.comp, e]

private theorem iterated_prepend_diagonal {D : WeightedSupportSystem W} {η l : ℝ} (L : OrderedLevels D η l) :
    ∀ j (E : SampleDomain → ZMod (p ^ j)), Uniform2 E → prependedLevel L j j E = partitionValue W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show prependedLevel L 0 0 = L.G 0 from rfl, L.zero]
    exact ((partitionElement_eq_of_refines (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans
        (partitionElement_const ())).symm
  | j + 1, E, hE => by
    rw [partition_eq_first_digit_box_tail hE, ← iterated_prepend_diagonal L j _ (slot_compression_down_nondegenerate_indep hE).2.1]
    rfl

theorem diagonal_identity : DiagonalPartitionIdentity := by
  intro p _ _ W _ j l η D L E hE
  exact iterated_prepend_diagonal L j E hE

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace IteratedPreEstimate
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [Fintype Γ]

theorem symmetric_congr_nondegenerate {x y : (SampleDomain → Γ) → W.M.F} (h : ∀ E, Uniform2 E → x E = y E) (hy : EquivariantPolarFamily y) : EquivariantPolarFamily x where
  eqv g E hE := by rw [h E hE, h _ (hE.rename2 g), hy.eqv g E hE]
  inFixedPolar E hE := h E hE ▸ hy.inFixedPolar E hE

theorem le_congr_nondegenerate [AddCommGroup Γ] {x y z : (SampleDomain → Γ) → W.M.F} (h : ∀ E, Uniform2 E → x E = y E)
    (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show Uniform2 fun ω => E ω + E' ω from (hE.pair_add_function_of_snd id).uniform_fst), h E hE.uniform_fst,
                      hy E E' hE]

theorem symmetric_smul {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  inFixedPolar E hE := (hx.inFixedPolar E hE).smul c

theorem pre_one_eq_prependDigit {j : ℕ} (x : LevelFunction W j) : pre 1 x = prependDigit x :=
  funext fun L => by simp only [pre, prependDigit, one_smul]

theorem pre_smul_eq_smul_prependDigit {j : ℕ} (c : ℝ≥0) (x : LevelFunction W j) : pre c (fun E => c • x E) = fun E => c • prependDigit x E :=
  funext fun L => by simp only [pre, prependDigit, MetricCone.smul_box]

theorem iterated_prepend_succ_succ {D : WeightedSupportSystem W} {η l : ℝ} (L : OrderedLevels D η l) (i j : ℕ) :
    prependedLevel L (i + 1) (j + 1) = prependDigit (prependedLevel L i j) := by
  simp only [prependedLevel]

theorem iterated_prepend_symmetric_le [NeZero p] [W.IsDense] (hPreTransform : PreTransformBounds) {D : WeightedSupportSystem W} {η l : ℝ}
    (growthLabelVertex : PrimeCoordinates.WindowParams p η l)
    (L : OrderedLevels D η l) : ∀ i j, EquivariantPolarFamily (prependedLevel L i j) ∧ Le (prependedLevel L i j) (partitionValue W)
  | 0, j => ⟨(L.good j).symmetric2, (L.good j).le_partition growthLabelVertex⟩
  | i + 1, 0 => ⟨(L.good 0).symmetric2, (L.good 0).le_partition growthLabelVertex⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := iterated_prepend_symmetric_le hPreTransform growthLabelVertex L i j
    have h := hPreTransform (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one_eq_prependDigit, one_smul] at h
    rw [iterated_prepend_succ_succ]
    exact ⟨h.1, h.2.1⟩

end IteratedPreEstimate

open IteratedPreEstimate in
theorem iterate_pre (hLevelComparison : PrependDigitLevelComparison) (hPreTransform : PreTransformBounds)
    (hComparisonLift : PrependDigitComparisonLift) (hProjectionCommutes : ProjectionPreCommutation) : IteratedPreEstimate := by
  intro p _ _ W _ n i j l ρ t J η D L hN growthLabelVertex hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, hLevelComparison L hN growthLabelVertex hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (upperScaleNN η l) q, hComparisonLift hN.seven_le_p hN.sum hq, ?_⟩
    have eq := hProjectionCommutes (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.symmetric2.2.2
    have hu := iterated_prepend_symmetric_le hPreTransform growthLabelVertex L i (j + 1)
    have h := hPreTransform hm (projected_shift_le_scaled_partition (hq.symmetric2.2.2.eqv.smul ρ) l)
    refine ⟨symmetric_congr_nondegenerate eq h.1, le_congr_nondegenerate eq ?_⟩
    have := h.2.2 _ (symmetric_smul hu.1 l) hle
    rwa [pre_smul_eq_smul_prependDigit] at this

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShiftLevelExistence

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Q : ℕ} {Δ : Type}

theorem smul_projected_shift2 {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (hDataZ : Loc Z) (ha : Invariant2 Z a)
    {V : SampleDomain → ℤ} (hV : Loc V) {g : RenamingGroup} (hg : rename2 g Z = Z) :
    g • projectedShift2 Z x a l V = projectedShift2 Z x a l (rename2 g V) := by
  have loc : Loc (shift2 (x ∘ Z) V) := (hDataZ.pair2 hV).of_determined fun ω ω' h => by
    simp only [pair2, shift2, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [projectedShift2, projectedShift2, smul_stabilizer_proj, smul_box2, ha g hg, smul_comm, smul_partitionElement g loc]
  have move : rename2 g (shift2 (x ∘ Z) V) = shift2 (x ∘ rename2 g Z) (rename2 g V) := rfl
  rw [move, hg]

end ShiftLevelExistence

open ShiftLevelExistence in
theorem choose_model : ShiftLevelExistence := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := exists_uniform_indep (ZMod (p ^ j)) hs.loc
  have hLiftSpec : Invariant2 E₀ (projectedShift2 Z x a l (lift2 E₀)) :=
    (fixed_proj (lift2 E₀) _).mono fun ω ω' h => by simp only [lift2, h]
  obtain ⟨eqv, -⟩ := orbit_extension_eqv_and_base h₀ hLiftSpec
  refine ⟨orbitExtension E₀ (projectedShift2 Z x a l (lift2 E₀)), eqv, fun E hE hEAux => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.pair2 i₀.2.1) (hEAux.1.pair2 hEAux.2.1)
    (Locality.same_law_pair_of_indep i₀ hEAux (Locality.same_law_of_uniform h₀ hE) fun _ => rfl)
  have hRenameEZero : rename2 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have hRenameZ : rename2 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← hRenameEZero, orbit_extension_apply_smul hLiftSpec, smul_projected_shift2 l hs.loc hs.fix
      (i₀.1.of_determined fun ω ω' h => by simp only [lift2, h]) hRenameZ]
  rfl

end ArithmeticCore.E.Admissible9

end

end
