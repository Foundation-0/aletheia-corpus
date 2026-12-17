/- Reading edition
Develops finite box sums over flat subcones, Gram identities for averaged sequences with
an orthogonal noise bound, the equivalence-relation properties of controlled
approximation, and support facts for signed digit expansions.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions

open MetricCone CompleteCATZeroSpace

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type}

private theorem foldr_box_eq_ite_of_eq_zero [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · rw [hu b (List.mem_cons_self) hb, zero_box]
      simp [Ne.symm hb]

theorem finsetBoxSum_congr {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    coneSum s u = coneSum s v := by
  unfold coneSum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem finsetBoxSum_pair [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    coneSum {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hnd := ({a, b} : Finset σ).nodup_toList
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold coneSum
  match ({a, b} : Finset σ).toList, hlen, hnd, hmem with
  | [x, y], _, hnd, hmem =>
    have hxy : x ≠ y := by simpa using hnd
    have hx := (hmem x).1 (by simp)
    have hy := (hmem y).1 (by simp)
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [box_comm]

theorem finsetBoxSum_split_pair (u : Fin 2 → X) : coneSum Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact finsetBoxSum_pair (by decide) u

theorem finsetBoxSum_eq_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : coneSum s u = 0 := by
  rw [finsetBoxSum_congr (v := fun _ => 0) h, coneSum]
  induction s.toList <;> simp_all [box_zero]

theorem finsetBoxSum_eq_single {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : coneSum s u = u a := by
  classical
  rw [coneSum, foldr_box_eq_ite_of_eq_zero s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem FlatSubcone.box_box_comm {𝒦 : Set X} (h : FlatSubcone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.box_assoc2 ha hb (h.box c hc d hd), ← h.box_assoc2 hb hc hd, box_comm b c,
    h.box_assoc2 hc hb hd, ← h.box_assoc2 ha hc (h.box b hb d hd)]

theorem finsetBoxSum_box {𝒦 : Set X} (h : FlatSubcone 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (hWitness : ∀ i ∈ s, v i ∈ 𝒦) :
    coneSum s u ⊞₂ coneSum s v = coneSum s fun i => u i ⊞₂ v i := by
  classical
  have hc : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [coneSum, box_zero]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [finset_box_sum_insert_of_flat h ha hu, finset_box_sum_insert_of_flat h ha hWitness,
      finset_box_sum_insert_of_flat h ha fun i hi => h.box _ (hu i hi) _ (hWitness i hi),
      FlatSubcone.box_box_comm h (hu a ha') (hc.coneSum (hs hu)) (hWitness a ha') (hc.coneSum (hs hWitness)),
      ih (hs hu) (hs hWitness)]

theorem gram_box_self_right (ξ x : X) : pairing2 ξ (x ⊞₂ ξ) = pairing2 ξ x + norm2 ξ ^ 2 := by
  rw [box_comm, pairing2, normOf_box_sq, dist_self_box]
  ring

theorem gram_box_zero_of_cancel {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : pairing2 x n = 0 ∧ pairing2 x n' = 0)
    (hy : pairing2 y n = 0 ∧ pairing2 y n' = 0) : pairing2 (x ⊞₂ y) n = 0 ∧ pairing2 (x ⊞₂ y) n' = 0 := by
  have e1 := inner_box_left_of_compatible n x y; have e2 := inner_box_left_of_compatible n' x y; have hInnerBoxSumLeft := inner_box_left_of_compatible (x ⊞₂ y) n n'
  rw [h, inner_zero_right2] at hInnerBoxSumLeft
  simp only [inner_comm n, inner_comm n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem norm_average_le (u : ℕ → X) (N : ℕ) : (N + 1) * norm2 (prefixBarycenter u N) ≤ norm2 (boxSum u (N + 1)) := by
  have self := (inner_barycenter_bounds _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * pairing2 (u i) (prefixBarycenter u N) = norm2 (prefixBarycenter u N) ^ 2 at self
  have up := (sum_inner_le_inner_sum (prefixBarycenter u N) u (N + 1)).trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [inner_comm (prefixBarycenter u N), self] at up
  rcases (normOf_nonneg (prefixBarycenter u N)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact normOf_nonneg _
  · nlinarith

theorem average_box_norm_bound {ξ : X} {P N : ℕ → X} (of_equiv2 : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, pairing2 ξ (N i) = 0 ∧ pairing2 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → pairing2 (N i') (N i) = 0 ∧ pairing2 (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, norm2 (N i) ^ 2 = C) (n : ℕ) :
    norm2 (prefixBarycenter (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm2 ξ ^ 2 + C / (n + 1) ∧
      dist (prefixBarycenter (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, pairing2 x (N i) = 0 ∧ pairing2 x (P i) = 0 → MetricCone.Orthogonal2 (N i) (P i) x := fun hx => by
    rw [MetricCone.Orthogonal2, hx.1, hx.2, add_zero]
  have step : ∀ m, (∀ i, m ≤ i → pairing2 (boxSum w m) (N i) = 0 ∧ pairing2 (boxSum w m) (P i) = 0) ∧
      pairing2 ξ (boxSum w m) = m * norm2 ξ ^ 2 ∧ norm2 (boxSum w m) ^ 2 = m ^ 2 * norm2 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [boxSum]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := gram_box_zero_of_cancel (of_equiv2 m) (o m le_rfl) (hξ m)
      have e : boxSum w (m + 1) = boxSum w m ⊞₂ ξ ⊞₂ N m := by
        rw [boxSum, hw, MetricCone.Orthogonal2.box_assoc2 (of_equiv2 m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact gram_box_zero_of_cancel (of_equiv2 i) (gram_box_zero_of_cancel (of_equiv2 i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, MetricCone.Orthogonal2.inner_box_left_of_compatible (of_equiv2 m) (par q) (par (hξ m)), gram_box_self_right, (hξ m).1, normOf_box_sq,
        normOf_box_sq, q.1, hC, inner_comm _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : norm2 (prefixBarycenter w n) ^ 2 ≤ norm2 ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (normOf_nonneg _)) (norm_average_le w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (uniform_barycenter_properties w n).1 ξ
  have hGramEqNormSq : ∀ i, pairing2 (w i) ξ = norm2 ξ ^ 2 := fun i => by
    show pairing2 (ξ ⊞₂ N i) ξ = _
    rw [inner_comm, box_comm, gram_box_self_right, (hξ i).1, zero_add]
  simp only [hGramEqNormSq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [dist_sq_eq_norm_sq_sub_inner]; linarith⟩

theorem prefix_congr {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : prefixBarycenter u N = prefixBarycenter v N := by
  have := (uniform_barycenter_properties u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end Cone

section Ray

variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K}

theorem orthogonal_of_opposite_cancels_on_steps {a a' x : M.F} (h : Filtration2.IsOpposite a a') (hx : Filtration2.CancelsOnSteps a a' x) :
    MetricCone.Orthogonal2 a a' x :=
  h.compatible_iff_params_ok.1 hx

theorem is_opposite_symm {a a' : M.F} (h : Filtration2.IsOpposite a a') : Filtration2.IsOpposite a' a :=
  h.symm

theorem flat_cancels_on_steps {a a' : M.F} (h : Filtration2.IsOpposite a a') : IsBoxCone {x | Filtration2.CancelsOnSteps a a' x} :=
  ⟨by simpa using h.compatible_smul h.compatible_left 0, fun c x hx => h.compatible_smul hx c,
    fun x hx y hy => h.compatible_box hx hy⟩

theorem controlled_refl (Ξ x : M.F) : ControlledApprox Ξ x x :=
  controlled_approx_of_eq (t := 0) rfl

theorem controlled_approx_symm {Ξ x y : M.F} (h : ControlledApprox Ξ x y) : ControlledApprox Ξ y x :=
  (asymptotic_dist_comm Ξ y x).trans h

theorem controlled_trans {Ξ x y z : M.F} (h : ControlledApprox Ξ x y) (h' : ControlledApprox Ξ y z) : ControlledApprox Ξ x z := by
  have := asymptotic_dist_triangle Ξ x y z
  rw [show asymptoticDist Ξ x y = 0 from h, show asymptoticDist Ξ y z = 0 from h', add_zero] at this
  exact le_antisymm this (asymptotic_dist_nonneg Ξ x z)

theorem controlled_smul {Ξ x y : M.F} (h : ControlledApprox Ξ x y) (c : ℝ≥0) : ControlledApprox Ξ (c • x) (c • y) := by
  show asymptoticDist Ξ (c • x) (c • y) = 0
  rw [asymptotic_dist_smul, show asymptoticDist Ξ x y = 0 from h, mul_zero]

theorem asymptoticDist_le_of_dist_le {Ξ x y : M.F} {targetElement x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • targetElement) (y' ⊞₂ t • targetElement)) :
    asymptoticDist Ξ x y ≤ asymptoticDist targetElement x' y' := by
  unfold asymptoticDist
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

end Ray

section Model

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ : Type}

theorem copySupport_on_iff {I : Finset CoordSlot} {y : W.M.F} : (SignedDigitExpansion.copySupport I).On2 y ↔ SupportedOn I y := by
  simp [SignedDigitExpansion.On2, SignedDigitExpansion.copySupport]

theorem copySupport_adapted_iff {I : Finset CoordSlot} {y : W.M.F} : (SignedDigitExpansion.copySupport I).IsAdapted W y ↔ StepsDisjointGenerated W I y := by
  simp [SignedDigitExpansion.IsAdapted, SignedDigitExpansion.copySupport]

theorem copySupport_neg (I : Finset CoordSlot) : (SignedDigitExpansion.copySupport I).neg2 W = indexElement W I := by
  simp [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport]

theorem expansion_union_split (g : RenamingGroup) {I J : Finset CoordSlot} (h : Disjoint I J) :
    (SignedDigitExpansion.mk g (I ∪ J)).Split2 ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smul_eq_of_on {X : Type} [MulAction RenamingGroup X] {B : SignedDigitExpansion} {y : X} (hy : B.On2 y) {γ : RenamingGroup}
    (h₁ : ∀ ω, B.coord3 (γ.1 ω) ω) (h₂ : ∀ a b, B.offBlockPartition a b → B.offBlockPartition (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, hIndexJ⟩ := (B.g⁻¹ * γ * B.g).2
  have hConjRenaming : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (hIndexJ.1 ω) ⟨n.1, fun hIndexJ => n.2 (Finset.mem_sdiff.2 ⟨hIndexJ, hn⟩)⟩
    · obtain ⟨hMemJ, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : SampleDomain := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩
      have e₂ := congrFun (hIndexJ.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, hMemJ⟩
      exact e₁.trans e₂
  have := hy _ _ hConjRenaming Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]

theorem orthogonal_top_neg {B : SignedDigitExpansion} {y : W.M.F} (h : B.On2 y) : MetricCone.Orthogonal2 (B.top W) (B.neg2 W) y :=
  (SignedDigitExpansion.of_equiv2 B).compatible_iff_params_ok.1 (SignedDigitExpansion.cancelsOnSteps_of_on h)

omit [W.IsDense] in
theorem neg_box_top2 (B : SignedDigitExpansion) : B.neg2 W ⊞₂ B.top W = 0 :=
  (box_comm _ _).trans (SignedDigitExpansion.of_equiv2 B)

omit [W.IsDense] in
private theorem tangent_realization_ray (x : W.M.F) : IsBoxCone (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, MetricCone.zero_smul2 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul_same a b x).symm⟩

theorem gram_box_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InFixedPolar x)
    (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hu : Invariant2 Z' u) : pairing2 (x ⊞₂ y) u = pairing2 y u := by
  obtain ⟨B, hB, hB'⟩ := h.exists_representative_of_blocks
  have := (orthogonal_subcones_box_identities (tangent_realization_ray x) (SignedDigitExpansion.isCone_and_isClosed_adapted B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [inner_smul_left2, gram_eq_zero_of_on_adapted hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.agreeOff hB') (hu.agreeOff hB')).2.1
  simpa using this

theorem asymptoticDist_box_disjoint {I J : Finset CoordSlot} (hd : Disjoint J I) {Ξ shiftVec x y : W.M.F} (hN : InFixedPolar shiftVec)
    (h₂ : SupportedOn J shiftVec) (hOpposite6 : SupportedOn I Ξ) (hx : SupportedOn I x) (hy : SupportedOn I y) :
    asymptoticDist (Ξ ⊞₂ shiftVec) x y = asymptoticDist Ξ x y := by
  have c := fun (t : ℝ≥0) {z w : W.M.F} (hz : SupportedOn I z) (hw : SupportedOn I w) =>
    dist_box_and_assoc_of_adapted (B := SignedDigitExpansion.copySupport J) (hN.smul t) (copySupport_on_iff.2 ((supported_on_closed_subcone J).1.smul t _ h₂))
      (copySupport_adapted_iff.2 (hz.agreeOff hd)) (copySupport_adapted_iff.2 (hw.agreeOff hd))
  have hI : ∀ (t : ℝ≥0) {z}, SupportedOn I z → SupportedOn I (z ⊞₂ t • Ξ) := fun t _ hz =>
    (supported_on_closed_subcone I).1.box _ hz _ ((supported_on_closed_subcone I).1.smul t _ hOpposite6)
  have key : ∀ (t : ℝ≥0) z, SupportedOn I z → z ⊞₂ t • (Ξ ⊞₂ shiftVec) = t • shiftVec ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
      rw [smul_box, box_comm z, box_comm (t • Ξ), ← (c t ((supported_on_closed_subcone I).1.smul t _ hOpposite6) hz).2,
        box_comm z]
  unfold asymptoticDist
  exact iInf_congr fun t => by rw [key t x hx, key t y hy]; exact (c t (hI t hx) (hI t hy)).1

end Model

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
