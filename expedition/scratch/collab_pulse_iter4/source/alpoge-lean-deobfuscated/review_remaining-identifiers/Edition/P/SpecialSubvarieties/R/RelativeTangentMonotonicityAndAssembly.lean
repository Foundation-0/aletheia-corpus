/- Reading edition
Shows that enlarging the bounds shrinks the relative tangent space. Uses the
tangent dimension estimates and a Laurent polynomial bound to control the height
of the point in terms of the parameters, field degree and log root discriminant.
-/

import P.SpecialSubvarieties.D.DerivationHeightBoundAssembly

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Siegel2 MixedShimura2 Siegel2.FrobeniusProjectiveFiltration
open GrowthBounds (ScaleAtLeast65536 slotDegree E Le)
open MixedShimura2.Special2 (ComplexSubfield ht logRootDiscriminant2 LaurentPoly)
open MixedShimura2.Special2.ResidueBox

section
variable {γ γ' ν Φ F : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype Φ] [Field F] {X Y Y' : ℕ} {κ : γ → F} {x : ν → F}
theorem relTangent_antitone {κ' : γ' → F} (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') : relativeTangent Y' κ' x ≤ relativeTangent Y κ x :=
  fun _ h => relative_tangent_comp h l hκ id
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem range_subset_range_sum_elim_left (κ : γ → F) (η : γ' → F) : Set.range κ ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inl i, e⟩
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem taggedConsistencyRows (κ : γ → F) (η : γ' → F) : Set.range η ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inr i, e⟩
theorem finrank_relTangent_eq_of_injective [CharZero F] {y : Φ → F} (h : HasLocalProductExpansion X Y (Sum.elim κ (Sum.elim x y)))
    (inj : ∀ φ, Sum.elim (0 : ν → F) φ ∈ relativeTangent (slotDegree 4 X) κ (Sum.elim x y) → φ = 0) :
    Module.finrank F (relativeTangent (slotDegree 4 X) κ (Sum.elim x y)) = Module.finrank F (relativeTangent (slotDegree 4 X) κ x) := by
  have r : ∀ v ∈ relativeTangent (slotDegree 4 X) κ (Sum.elim x y), v ∘ .inl ∈ relativeTangent (slotDegree 4 X) κ x := fun v h => by
    have := relative_tangent_comp h le_rfl subset_rfl Sum.inl
    rwa [Sum.elim_comp_inl] at this
  let f : relativeTangent (slotDegree 4 X) κ (Sum.elim x y) →ₗ[F] relativeTangent (slotDegree 4 X) κ x :=
    ⟨⟨fun v => ⟨v.1 ∘ .inl, r _ v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => ?_, fun w => ?_⟩).finrank_eq
  · have e' : v.1 = Sum.elim (0 : ν → F) (v.1 ∘ .inr) := funext (Sum.rec (congrFun (congrArg Subtype.val e)) fun _ => rfl)
    exact Subtype.ext (e'.trans (by rw [inj (v.1 ∘ .inr) (by rw [← e']; exact v.2)]; exact Sum.elim_zero_zero))
  · obtain ⟨φ, a⟩ := h.exists_extension_mem_relTangent w.2
    exact ⟨⟨_, relTangent_antitone h.le subset_rfl a⟩, rfl⟩
end

theorem le_tower_mul_of_nested_bound {X K j K' : ℕ} {h S B : ℝ} (hX : ScaleAtLeast65536 X) (a : h ≤ slotDegree K (slotDegree j X) * S) (b : S ≤ slotDegree 3 X * B) (hBaseBoundNonneg : 0 ≤ B)
    (l : K + j + 4 ≤ K') : h ≤ slotDegree K' X * B := by
  have : slotDegree K (slotDegree j X) * slotDegree 3 X ≤ slotDegree K' X := ((Le.mul (j := K + j + 3) (fun _ => (GrowthBounds.tower_comp _ _ _).trans_le
    (GrowthBounds.tower_mono_height (by omega) X)) fun _ => GrowthBounds.tower_mono_height (by omega) X) hX).trans (GrowthBounds.tower_mono_height l X)
  refine (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) hBaseBoundNonneg

theorem eq_zero_of_vanishing_base_coords {g r M n : ℕ} {k : ComplexSubfield} {X α : Type} [Fintype X] {D : KernelTestBounds g r M k X α} {W : Submodule k (D.tailIndices → k)}
    {d : Fin n → D.tailIndices → k} (hn : n = Module.finrank k W) (hd : ∀ i, d i ∈ W) (b : D.HasIdentityMinor d) {u} (hu : u ∈ W)
    (h0 : ∀ p, u (D.c₀, .inl p) = 0) : u = 0 := by
  obtain ⟨I, hI⟩ := b
  let f : W →ₗ[k] Fin n → k := ⟨⟨fun v j => D.SampleDomain v (I j), fun _ _ => funext fun j => by
    simp [KernelTestBounds.SampleDomain, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun j => by
      simp [KernelTestBounds.SampleDomain, Finset.mul_sum, mul_left_comm]⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by rw [← hn, Module.finrank_fin_fun])).2
    fun w => ⟨∑ i, w i • ⟨d i, hd i⟩, funext fun j => by
      have : ∀ i, f ⟨d i, hd i⟩ j = (1 : Matrix _ _ k) j i := congrFun (congrFun hI j)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, this]
      simp [Matrix.one_apply]⟩
  exact congrArg Subtype.val ((injective_iff_map_eq_zero f).1 this ⟨u, hu⟩ (funext fun j => by simp [f, KernelTestBounds.SampleDomain, h0]))

attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree in
theorem height_bound_of_laurent_poly_and_tangent_inputs (extendModuli : H.LinearFormsHeightBound (slotDegree 20)) (t0 : torus_fixed_point_tangent_eigenvalues) (hZeros3 : derivationLiftStatement) (t2 : periodSymmetricDescent) (en : LieEnvelopeDimensionCondition) (hZetaCase : ZetaTheory) (hRealization4 : BoundedProjectorRealization) : uniformLevelBound := by
  intro g r M k _ X α _ _ _ _ D N _ ok _ t hW
  obtain ⟨p1, p2, -⟩ := valuation_bound_nonneg_and_finrank_pos k hW
  have hFinrankPos : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hN := ok.hundred_le_lam
  have c0 := ok.card
  have c1 : Fintype.card D.Φ ≤ Fintype.card D.tailIndices :=
    Fintype.card_le_of_injective (Prod.map id .inr) (Function.injective_id.prodMap Sum.inr_injective)
  have c2 : Fintype.card (PreservesUpper g r M) + Fintype.card X ≤ Fintype.card D.tailIndices :=
    Fintype.card_sum.ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective D.c₀))
  have hCardLe : Fintype.card (α ⊕ Option (Fin 4 × LayeredIndex g M)) ≤ Fintype.card (α ⊕ FlowVariable g r M X) := Fintype.card_le_of_injective
    (Sum.map id fun j => .inl (none, true, j)) (Function.injective_id.sumMap fun _ _ e => by simpa using e)
  obtain ⟨n, hn⟩ : ∃ n, n = slotDegree 9 N := ⟨_, rfl⟩
  have hNLe : N ≤ n := hn ▸ GrowthBounds.exponent_le_slotDegree 9 N
  have hStepBound : ∀ {X : ℕ} {a b B : ℝ}, n ≤ X → a + (logRootDiscriminant2 k + t + Module.finrank ℚ k) ≤ B → 0 ≤ B → b ≤ slotDegree 9 N * B →
      a + b + (logRootDiscriminant2 k + t + Module.finrank ℚ k) ≤ slotDegree 3 X * B := fun {X a b B} l h1 h2 h3 => by
    have : ((1 + n : ℕ) : ℝ) ≤ slotDegree 3 X := Nat.cast_le.2 ((show Le 3 X (1 + n) by with_reducible_and_instances repeat' first | exact .pairSub le_rfl | exact .pairSub ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .of_nat2 (by omega)) ((hN.mono hNLe).mono l))
    rw [← hn] at h3
    push_cast at this
    nlinarith
  have key : ∀ ρ (γ : Type) [Fintype γ] (κ : γ → k) P, Set.range D.extendedParameters2 ⊆ Set.range κ → Fintype.card γ + ρ * (2 * N) ≤ n →
      n ≤ P → Module.finrank k (relativeTangent P κ D.x) < ρ →
      ht D.x ≤ slotDegree (slotDegree (99 * ρ) n) P * (ht κ + (logRootDiscriminant2 k + t + Module.finrank ℚ k)) := by
    intro ρ
    induction ρ with
    | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ ρ ih =>
    intro γ _ κ P hκ hSize hGoodPrimes rk
    rw [Nat.succ_mul] at hSize
    have hExpLe := GrowthBounds.exponent_le_slotDegree (99 * ρ) n
    rw [mul_add 99, mul_one, add_comm _ 99, ← GrowthBounds.tower_comp]
    generalize slotDegree (99 * ρ) n = a at ih hExpLe ⊢
    generalize ρ * (2 * N) = m at ih hSize
    have fin : ∀ (γ : Type) [Fintype γ] (κ : γ → k) P (W : Submodule k _) δ Δ φ₀, Set.range D.extendedParameters2 ⊆ Set.range κ →
        Set.range (D.SampleDomain δ) ∪ Set.range (D.correctedLogDerivative δ φ₀ D.c₀) ⊆ Set.range κ → Fintype.card γ + m + N ≤ n → n ≤ P →
        Module.finrank k W < ρ + 1 → relativeTangent P κ D.x ≤ W → δ ∈ W → δ ≠ 0 → D.IsCompatibleTangentLift δ Δ →
        (∀ φ, Sum.elim δ φ ∈ relativeTangent P κ (Sum.elim D.x (D.logarithmicCoordinate δ)) → φ = φ₀) →
        ht D.x ≤ slotDegree (a + 4 + 44 * 2 ^ n) P * (ht κ + (logRootDiscriminant2 k + t + Module.finrank ℚ k)) := by
      intro γ _ κ P W δ Δ φ₀ h1 h2 h3 h4 h5 hDepthLower h7 hAuxBound hGrowth un
      have cc : Fintype.card (γ ⊕ D.tailIndices ⊕ D.Φ) ≤ n := by rw [Fintype.card_sum, Fintype.card_sum]; omega
      obtain ⟨X, x1, hXBound2, s⟩ := intStep (Sum.elim κ (Sum.elim D.x (D.logarithmicCoordinate δ))) 0 ((hN.mono hNLe).mono h4) (cc.trans h4)
      have l := x1.trans (GrowthBounds.exponent_le_slotDegree 4 X)
      rcases ((relTangent_antitone l subset_rfl).trans hDepthLower).eq_or_lt with e | e
      · obtain ⟨φ, b⟩ := s.exists_extension_mem_relTangent (e.ge h7)
        obtain rfl := un φ (relTangent_antitone l subset_rfl b)
        exact absurd (en _ _ _ k _ _ _ D N κ ok h1 X _ δ Δ φ (hn ▸ h4.trans x1) s hGrowth h2 b) hAuxBound
      · have := Submodule.finrank_lt_finrank_of_lt e
        refine (ih γ κ _ h1 (by omega) (h4.trans l) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
          (by linarith [hPos12 κ]))
        rw [GrowthBounds.tower_comp, ← GrowthBounds.tower_comp (a + 4)]
        exact GrowthBounds.tower_mono_base _ (hXBound2.trans (GrowthBounds.tower_mono_height (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos cc)) P))
    obtain ⟨b, hb⟩ : ∃ b, b = (a + 4 + 44 * 2 ^ n + 8 + 99) * (2 ^ n + 1) := ⟨_, rfl⟩
    have hSumLeB : a + 4 + 44 * 2 ^ n + 8 + 99 ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hCardLeN : Fintype.card (γ ⊕ D.tailIndices) ≤ n := by rw [Fintype.card_sum]; omega
    refine (height_comp_le_of_tangent_injective extendModuli hW (κ := κ) (x := D.x) id (K := b + 17) ((hN.mono hNLe).mono hGoodPrimes) hCardLeN hGoodPrimes
      (fun v _ e => by simpa using e) fun X Y B x1 s fr hB => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (GrowthBounds.tower_mono_height ((show Le 99 a _ by rw [hb]; with_reducible_and_instances repeat' first | exact .pairSub le_rfl | exact .pairSub ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .of_nat2 (by omega)) ((hN.mono hNLe).mono hExpLe)) P)) (by linarith [hPos12 κ]))
    have hCountLe := hGoodPrimes.trans x1
    have l := GrowthBounds.exponent_le_slotDegree 4 X
    have hHtLeB : ht κ + 1 ≤ B := by linarith
    have hBaseBoundNonneg : 0 ≤ B := by linarith [hPos12 κ]
    replace rk := (Submodule.finrank_mono (relTangent_antitone (x := D.x) (x1.trans l) (subset_refl (Set.range κ)))).trans_lt rk
    have hStepRes := t0 _ _ _ k _ _ _ D N κ ok hκ X Y (hNLe.trans hCountLe) s
    by_cases z : relativeTangent (slotDegree 4 X) κ D.x = ⊥
    · refine ((ht_comp_injective_le (Sum.elim κ D.x) Sum.inr_injective).trans (s.ht .inl fun v hWitness e => ?_)).trans (mul_le_mul
        (Nat.cast_le.2 (GrowthBounds.tower_mono_height (by omega) X)) hHtLeB (by linarith [hPos12 (Sum.elim κ D.x ∘ .inl)]) (Nat.cast_nonneg _))
      have e' : v = Sum.elim (0 : γ → k) (v ∘ .inr) := funext (Sum.rec (congrFun e) fun _ => rfl)
      rw [e', show v ∘ .inr = 0 from z.le (mem_relative_tangent_iff.2 (by rw [← e']; exact tangent_space_antitone s.le hWitness))]
      exact Sum.elim_zero_zero
    rcases hZetaCase _ _ _ k _ _ _ D N κ ok hκ _ B z hStepRes fr hHtLeB with ⟨δ, d1, d2, d3, hWidth, hTail⟩ | ⟨q, d, d1, d2, d3, hWidth⟩
    · obtain ⟨Δ, hΔ⟩ := hStepRes δ d1
      have z0 : (0 : k) ∈ Set.range (Sum.elim κ (D.logarithmicCoordinate δ)) := range_subset_range_sum_elim_left _ _ (hκ ⟨.inr (some (2, D.c₀.1 none)), rfl⟩)
      refine le_tower_mul_of_nested_bound s.hundred_le_lam (fin _ (Sum.elim κ (D.logarithmicCoordinate δ)) _ _ δ Δ 0 (hκ.trans (range_subset_range_sum_elim_left _ _)) (by
        rw [d3, hWidth]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact z0) (by rw [Fintype.card_sum]; omega) (hCountLe.trans l) rk
        (relTangent_antitone le_rfl (range_subset_range_sum_elim_left _ _)) d1 d2 hΔ fun φ h => funext fun j => ?_) (by rw [ht_sum_elim]; exact hStepBound hCountLe hB hBaseBoundNonneg hTail) hBaseBoundNonneg (by omega)
      have := h _ ((bounded_X_sub_X2 (.inr (.inr j)) (.inl (.inr j))).mono (le_trans (by norm_num) (s.hundred_le_lam.slotDegree 4))) (by simp)
      rw [directional_deriv_sub3, coeff_deriv_X, coeff_deriv_X] at this
      exact (sub_zero _).symm.trans this
    choose Δ hΔ using fun i => hStepRes _ (d2 i)
    have hKappaLe := hκ.trans (range_subset_range_sum_elim_left κ (D.SampleDomain (d 0)))
    have inj : ∀ φ, Sum.elim (0 : D.tailIndices → k) φ ∈ relativeTangent (slotDegree 9 (slotDegree 4 X)) (Sum.elim κ (D.SampleDomain (d 0))) (Sum.elim D.x (D.logarithmicCoordinate (d 0))) →
        φ = 0 := fun φ h => funext fun j => (mul_eq_zero.1 (congrFun (eq_zero_of_vanishing_base_coords d1 d2 d3 (hZeros3 _ _ _ k _ _ _ D N κ ok hκ _ _ _ _ _ φ
          ((hNLe.trans hCountLe).trans l) (by omega) (d2 0) (hΔ 0) (Set.union_subset (range_subset_range_sum_elim_left _ _) (taggedConsistencyRows _ _)) h) fun _ => rfl)
          (j.1, .inr j.2))).resolve_left fun e => Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (j.1.2 o))
            ((ok.x j.1 (.inr j.2)).symm.trans (congrArg Subtype.val e))
    rw [GrowthBounds.tower_comp] at inj
    have hXLe := hCountLe.trans (GrowthBounds.exponent_le_slotDegree (9 + 4) X)
    have cc : Fintype.card ((γ ⊕ PreservesUpper g r M) ⊕ D.tailIndices ⊕ D.Φ) ≤ n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
    refine le_tower_mul_of_nested_bound s.hundred_le_lam (height_comp_le_of_tangent_injective extendModuli hW (κ := Sum.elim κ (D.SampleDomain (d 0))) (x := Sum.elim D.x (D.logarithmicCoordinate (d 0))) .inl
      (K := a + 4 + 44 * 2 ^ n + 8) (s.hundred_le_lam.slotDegree (9 + 4)) cc hXLe
      (fun v hWitness e => ?_) fun X' Y' B' hXY s' fr' hB' => ?_)
      (by rw [ht_sum_elim]; exact hStepBound hCountLe hB hBaseBoundNonneg hWidth) hBaseBoundNonneg (by omega)
    · have e' : v = Sum.elim (0 : γ ⊕ PreservesUpper g r M → k) (Sum.elim (0 : D.tailIndices → k) (v ∘ .inr ∘ .inr)) :=
        funext (Sum.rec (fun i => congrFun e (.inl i)) (Sum.rec (fun i => congrFun e (.inr i)) fun _ => rfl))
      rw [e', inj (v ∘ .inr ∘ .inr) (mem_relative_tangent_iff.2 (by rw [← e']; exact hWitness)), Sum.elim_zero_zero, Sum.elim_zero_zero]
    have hXSlotLe := hXY.trans (GrowthBounds.exponent_le_slotDegree 4 X')
    have le := relTangent_antitone (x := D.x) ((GrowthBounds.tower_mono_height (by norm_num : 4 ≤ 9 + 4) X).trans hXSlotLe) (range_subset_range_sum_elim_left κ (D.SampleDomain (d 0)))
    have hBNonneg : 0 ≤ B' := by linarith [hPos12 (Sum.elim κ (D.SampleDomain (d 0)))]
    rcases le.eq_or_lt with e | e
    · choose φ hφ using fun i => s'.exists_extension_mem_relTangent (e.ge (d2 i))
      replace hφ := fun i => relTangent_antitone s'.le subset_rfl (hφ i)
      obtain ⟨S, -, hS⟩ := t2 _ _ _ k _ _ _ D N _ ok hKappaLe _ _ _ (hΔ 0) (taggedConsistencyRows _ _) (relTangent_antitone (hn ▸ hXLe.trans hXSlotLe) subset_rfl (hφ 0))
      have hγ := hRealization4 _ _ _ k _ _ _ D N _ ok hKappaLe _ B' q d φ (by
        rw [finrank_relTangent_eq_of_injective s' fun φ h => inj φ (relTangent_antitone hXSlotLe subset_rfl h), e, d1]) (fun i => ⟨hφ i, _, hΔ i⟩) d3 (taggedConsistencyRows _ _)
        (fun c => funext fun χ => Subtype.ext ((hS c χ).trans (hS _ χ).symm)) fr' (by linarith)
      refine le_tower_mul_of_nested_bound s'.hundred_le_lam (fin _ (Sum.elim (Sum.elim κ (D.SampleDomain (d 0))) (D.correctedLogDerivative (d 0) (φ 0) D.c₀)) _ _ _ _ (φ 0)
        (hKappaLe.trans (range_subset_range_sum_elim_left _ _)) (Set.union_subset ((taggedConsistencyRows _ _).trans (range_subset_range_sum_elim_left _ _)) (taggedConsistencyRows _ _))
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (hXLe.trans hXSlotLe) rk ((relTangent_antitone le_rfl (range_subset_range_sum_elim_left _ _)).trans le) (d2 0)
        (fun e => by obtain ⟨I, hI⟩ := d3; simpa [e, KernelTestBounds.SampleDomain] using congrFun (congrFun hI 0) 0) (hΔ 0)
        fun ψ h => sub_eq_zero.1 (inj _ ?_)) (by rw [ht_sum_elim]; exact hStepBound (hXLe.trans hXY) hB' hBNonneg hγ) hBNonneg le_rfl
      convert relTangent_antitone hXSlotLe subset_rfl (sub_mem (relTangent_antitone le_rfl (range_subset_range_sum_elim_left _ _) h) (hφ 0)) using 1
      exact funext (Sum.rec (fun _ => (sub_self _).symm) fun _ => rfl)
    · have := Submodule.finrank_lt_finrank_of_lt e
      exact le_tower_mul_of_nested_bound s'.hundred_le_lam (ih _ _ _ hKappaLe (by rw [Fintype.card_sum]; omega) (hXLe.trans hXSlotLe) (by omega))
        (hB'.trans (le_mul_of_one_le_left hBNonneg (Nat.one_le_cast.2 (le_trans (by norm_num) (s'.hundred_le_lam.slotDegree 3))))) hBNonneg (by omega)
  have b : 65536 ≤ N := hN
  have hCardLeBig : Fintype.card (α ⊕ Option (Fin 4 × LayeredIndex g M)) ≤ N := by omega
  have hTailCardLe : Fintype.card D.tailIndices + 1 ≤ N := by omega
  have hSlotLe : slotDegree (99 * (Fintype.card D.tailIndices + 1)) n ≤ E 2 N := by
    rw [hn, GrowthBounds.tower_comp]
    exact (GrowthBounds.tower_mono_height (by omega) N).trans (GrowthBounds.ultrafilterProd hN (show Fintype.card D.tailIndices + 2 ≤ N by omega))
  refine (key (Fintype.card D.tailIndices + 1) _ D.extendedParameters2 n subset_rfl (((show Le 9 N _ from .add (.pairSub hCardLeBig) (.mul (.pairSub hTailCardLe)
    (.mul .discriminant_estimates_le_bound (.pairSub le_rfl)))) hN).trans hn.ge) le_rfl (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq
    (Module.finrank_fintype_fun_eq_card k)))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith [hPos12 D.extendedParameters2]))
  exact ((GrowthBounds.tower_mono_height hSlotLe n).trans (GrowthBounds.tower_mono_base _ ((GrowthBounds.exponent_le_slotDegree _ n).trans hSlotLe))).trans_eq (GrowthBounds.E_succ 2 N).symm

end ZilberPink3.matrixTracedHeight
