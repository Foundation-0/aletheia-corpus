/- Reading edition
Transfers polynomial dependence across coordinate reindexings, constructs bounded
coordinate data and counts bounded integer polynomials to derive a conditional partition
result.
-/

import P.MixedShimura.O.OptimalCountingInputStatements
import P.SpecialSubvarieties.O.OptimalCountingByCoordinateSlicing
import P.SpecialSubvarieties.P.ProjectiveTransferTowerBounds
import P.AdditionalResults.S.SiegelActionSpecialSetCounting

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 MvPolynomial Finset ZilberPink3 GrowthBounds GrowthBounds.U.IterationCountBound

theorem readIdx {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : BoundedIndex θ w ω W) : CoordinateRelationDegreeBound θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, k1_2, k2⟩, hStep16⟩, transpose_mul_killingForm_comm⟩ := h c; ⟨P, p2, ⟨⟨k, k1_2.trans (Nat.cast_le.1 p1), k2⟩, hStep16⟩, transpose_mul_killingForm_comm⟩

theorem top (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (l : auxiliaryForms) (g r M : ℕ) (lm : RationalPeriodMap g M) : IsIrreducibleClosed M (siegelBlockMatrices g r) := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  obtain ⟨𝔭, -, h⟩ := (l.hMatrixInput g r).2.1
  obtain ⟨a, b, -⟩ := h _ ((l.hSymmetricInput g r).2.1 τ hτ 0 0 Matrix.isSymm_zero).1
  have s := (lm.auxInput4 r 𝔭 _ a).1
  rw [b] at s
  obtain ⟨T, -, e⟩ := s.1
  exact (Set.Subset.antisymm (fun _ m => (e.le m).1) fun p m => ⟨1, one_mem _, p, m, (Polynomial5.arithmetic_action_one3 routing_lower_bound p).symm⟩ :
    orbitSet (degree_closure_realization g r M) (siegelBlockMatrices g r) = siegelBlockMatrices g r) ▸ s

theorem derive_level_vanishing_bound (fx : IsTrivialOn) (l1 : coefficientNorm2) (l : auxiliaryForms) (hFinMod : MixedShimura2.DefiningMatrixHeightBound) : IterationCountBound := by
  rintro g r M b f lv hb hn hd f1 hFSpec hFAux δ V ⟨𝒢, g1, hV⟩
  obtain ⟨⟨𝒯, hM⟩, -⟩ := hFinMod g r M _ _ lv.good
  have hE := A.effective_bound_of_degree fx hM (top l1 fx.hLTwo l g r M lv) (Nat.add_le_add_right hn 2) (A.CoordinateRelationDegreeBound.mono hd (Nat.le_add_right b 2))
  have hPowLeE : (b + 2) ^ A.levelStepCount (Fintype.card (PreservesUpper g r M)) + 1 ≤ E 1 b := le_E_one_of_Le hb (Le.add (Le.pow (Le.add (.pairSub le_rfl) .discriminant_estimates_le_bound)
    (Le.mul (Le.pow .discriminant_estimates_le_bound (Le.mul (Le.add (.pairSub hn) .discriminant_estimates_le_bound) (Le.add (.pairSub hn) .discriminant_estimates_le_bound))) (Le.pow (Le.add (.pairSub hn) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound))) .discriminant_estimates_le_bound)
  generalize (b + 2) ^ A.levelStepCount (Fintype.card (PreservesUpper g r M)) = b₀ at hE hPowLeE
  have e := Fintype.equivFin (PreservesUpper g r M)
  generalize Fintype.card (PreservesUpper g r M) = n at e hn
  have hCompMonotone : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (E_mono 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (le_E 1 x).trans (hFSpec _)
  have hBLeE := le_E 1 b
  have u := discriminant_estimates_le_bound hb hn hCompMonotone f2 (hBLeE.trans (Nat.le_add_left _ δ))
  have hBLarge : 65536 ≤ b := hb
  have sY : ∀ W, OptimalWithin2 M V W → W ⊆ siegelBlockMatrices g r := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q cartanForm_map_one complement_mul_add theta_structure_properties using fun W (h : OptimalWithin2 M V W) => cone2 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, OptimalWithin2 M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, EffectiveModularRelations.On2 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | OptimalWithin2 M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 hMulLeftLe =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, hMulLeftLe W h l⟩⟩
  obtain ⟨t1, t2, hIterationSpec⟩ := EffectiveModularRelations.primeFamilyBound_of_decomposition (EffectiveModularRelations.boundedPrimeDecomposition_of_lifts EffectiveModularRelations.kernel_generators EffectiveModularRelations.effective_relation_via_algebraic_closure) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | OptimalWithin2 M V W}) (by omega) (by omega) hCompMonotone f2 (Set.forall_mem_image.2 cartanForm_map_one) fun d p hd hp hR => by
      by_cases ex : ∃ W, OptimalWithin2 M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, hWProperty, hWBound⟩ := ex
      obtain ⟨τ, hτ⟩ := hWProperty.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := branchSpace fx hM hE (hPowLeE.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ hWProperty hτ) hWBound.le
        (theta_structure_properties _ hWProperty)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (complement_mul_add W h) (theta_structure_properties W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1_2, k2⟩, -⟩, ⟨σ, s1, s2⟩, mulVec_eq_zero_of_det_ne_zero⟩ := hFAux _ V' v1 (A.CoordinateRelationDegreeBound.mono (readIdx v3) (le_E 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2.totalDegree_le.trans k1_2)) (by omega) fun W h l => (theta_structure_properties W h Θ k k2).2 ?_
        have c1 : W ⊆ V' := subset_of_ideal_le v1.1 h.1.1 fun Q k a b => (theta_structure_properties W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine mulVec_eq_zero_of_det_ne_zero W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (le_of_bounds (complement_mul_add W h) (theta_structure_properties W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2⟩, -⟩ := g1 P a
        exact (v2 P k k2).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1_2, k2⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (theta_structure_properties W h P k k2).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, IsIrreducibleClosed M W → IsIrreducibleClosed M W' → Has2 (co M) e r W → Has2 (co M) e r W' → W = W' := fun a b c d =>
    (subset_of_ideal_le b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (subset_of_ideal_le a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | OptimalWithin2 M V W} := fun W h W' h' z => eq h.1 h'.1 (theta_structure_properties W h) (z ▸ theta_structure_properties W' h')
  have hLeIterate : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (le_E 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u hLeIterate ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := branchSpace fx hM hE (hPowLeE.trans ((Nat.le_add_left _ _).trans hLeIterate)) e (cartanForm_map_one W h) (EffectiveModularRelations.R.hasBoundedThetaRelations_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (hIterationSpec _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (theta_structure_properties W h)
  · exact absurd (a3 _ W (sY W h) (complement_mul_add W h) (theta_structure_properties W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (theta_structure_properties W h) v2
    exact readIdx v3

theorem homogeneous_forms_eq_of_reindex {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) (K : Set ℂ) :
    F.formsOver θ' K = F.formsOver θ K := by
  have k : ∀ {κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ), (∀ p i, θ' p i = θ p (e i)) →
      F.formsOver θ' K ⊆ F.formsOver θ K := by
    rintro κ κ' θ θ' e h _ ⟨k, P, a, b, rfl⟩
    refine ⟨k, rename e P, a.rename_isHomogeneous, fun m => ?_, _root_.funext fun p => by
      rw [eval_rename]; exact congrArg (eval · P) (_root_.funext (h p))⟩
    obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective e.surjective m
    rw [coeff_rename_mapDomain _ e.injective]; exact b m
  exact (k e h).antisymm (k e.symm fun p i => by rw [h, e.apply_symm_apply])
theorem coordinate_dependence_of_reindex {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) {w ω : ℕ}
    {W : Set A} (d : CoordinateRelationDegreeBound θ' w ω W) : CoordinateRelationDegreeBound θ w ω W := fun c =>
  let ⟨P, a, b, z⟩ := d (e.symm ∘ c)
  ⟨P, a, b, fun p m => (congrArg (eval · P) (_root_.funext fun i => by simp [h])).trans (z p m)⟩
theorem exists_bounded_reindexed_data (l : auxiliaryForms) (b : factorization3) {g r M R : ℕ} (lm : RationalPeriodMap g M) (hContainsSL4 : ScaleAtLeast65536 R) (hParams19 : layeredSizeAtMost g r M R) :
    ∃ (D : AsympMonotone g r M ⊥) (e : Fin D.n ≃ PreservesUpper g r M), HasBoundedPresentation D (E 1 R) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  obtain ⟨⟨𝒯, hM⟩, -⟩ := b.hDefMatrix g r M _ _ lm.good
  obtain ⟨D, e, d1, d2⟩ := ZilberPink3.ProjectiveTransfer.exists_linear_coordinate_family l.hMatrixInput (b.hMLeB2 g r M _ _ lm.good) hM
  refine ⟨D, e, ⟨⟨hParams19.1.trans (le_E 1 R), hParams19.2.trans (le_E 1 R)⟩, (ZilberPink3.ProjectiveTransfer.card_bounds_le_tower (δ := 0) hContainsSL4 (Nat.le_of_add_right_le hParams19.2)
    (Nat.le_of_add_left_le hParams19.2) ((le_E 95 M).trans hParams19.1) (Nat.zero_le _) ?_).1,
    fun i => (d1 i).trans_le (le_trans (by norm_num) (hContainsSL4.E 1)), bot_le⟩, d2⟩
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).trans_le (ZilberPink3.ProjectiveTransfer.card_coords_le g r M)

theorem box (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 1 + 2 ^ Z) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, BoundedWittIndex Z f → f ∈ s := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (Z + 1)) → ℤ := fun f m => f.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have inj : Set.InjOn φ {f | BoundedWittIndex Z f} := fun f hf f' hf' h => MvPolynomial.ext _ _ fun m => by
    by_cases z : ∀ i, m i < Z + 1
    · simpa [φ] using congrFun h fun i => ⟨m i, z i⟩
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have : ∀ f : MvPolynomial σ ℤ, BoundedWittIndex Z f → f.coeff m = 0 := fun f h => by_contra fun n => hi (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree f i).trans h.1)))
      rw [this f hf, this f' hf']
  have mp : ∀ f ∈ {f | BoundedWittIndex Z f}, φ f ∈ ((Fintype.piFinset fun _ => Icc (-2 ^ Z : ℤ) (2 ^ Z) :
      Finset ((σ → Fin (Z + 1)) → ℤ)) : Set ((σ → Fin (Z + 1)) → ℤ)) :=
    fun f h => mem_coe.2 <| Fintype.mem_piFinset.2 fun m => mem_Icc.2 (abs_le.1 (h.2 _))
  have fin := Set.Finite.of_injOn mp inj (finite_toSet _)
  refine ⟨fin.toFinset, ?_, fun f h => fin.mem_toFinset.2 h⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  refine (Set.ncard_le_ncard_of_injOn φ mp inj (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (Int.toNat_le.2 (by push_cast; omega)) _

theorem polynomial_box_cost_le {R w : ℕ} (hContainsSL4 : ScaleAtLeast65536 R) (hw : w ≤ R) :
    (R + R * (w + 2)) * (2 ^ R + 1 + 2 ^ R) ^ (R + 1) ^ (w + 2) ≤ E 1 R := by
  have a : ∀ i, Le i R R := fun _ => Le.pairSub le_rfl
  have c : ∀ i, Le (i + 1) R (w + 2) := fun _ => Le.add (.pairSub hw) .discriminant_estimates_le_bound
  have d : ∀ i, Le (i + 2) R (2 ^ R) := fun i => Le.pow .discriminant_estimates_le_bound (a i)
  have h : Le 7 R _ := ((a 5).add ((a 4).mul (c 3))).mul
    ((((d 0).add (Le.discriminant_estimates_le_bound (a := 1))).add (d 1)).pow (((a 1).add (Le.discriminant_estimates_le_bound (a := 1))).pow (c 1)))
  exact le_E_one_of_Le hContainsSL4 h.mono

theorem hFixedPair (l : auxiliaryForms) (b : factorization3) (p2 : FrobeniusProjectiveFiltration.BinaryPolynomial2) : partitionValue := by
  intro z g M lv lm r w R hParams19 hw
  classical
  have hContainsSL4 : ScaleAtLeast65536 R := (lv.large_level.E 95).mono hParams19.1
  obtain ⟨D, e, hDSpec, d2⟩ := exists_bounded_reindexed_data l b lm hContainsSL4 hParams19
  obtain ⟨s₀, s1, s2⟩ := box (Fin (w + 2)) R
  obtain ⟨s, mulVec_eq_zero_of_det_ne_zero, hsProp⟩ : ∃ s : Finset (MvPolynomial (Fin (w + 2)) ℤ), s.card ≤ s₀.card ∧
      ∀ f, f ∈ s ↔ f ≠ 0 ∧ BoundedWittIndex R f ∧ ∃ k, f.IsHomogeneous k :=
    ⟨s₀.filter _, card_filter_le _ _, fun f => mem_filter.trans (and_iff_right_of_imp fun h => s2 f h.2.1)⟩
  choose! k hk using fun f (h : f ∈ s) => ((hsProp f).1 h).2.2
  let 𝒢 := Set.range fun c : Fin (w + 2) → PreservesUpper g r M =>
    (rename (Sum.inr ∘ e.symm ∘ c) (∏ f ∈ s, f) : MvPolynomial (Fin 0 ⊕ Fin D.n) ℤ)
  have pr : RankPresentation (E 1 R) 𝒢 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨permutation_expansion_mono (b := (R + R * (w + 2)) * s.card) (fun t ρ r1 r2 => ?_) ((Nat.mul_le_mul_left _ (mulVec_eq_zero_of_det_ne_zero.trans s1)).trans ?_),
      ∑ f ∈ s, k f, fun m' hm => ?_⟩
    · rw [aeval_rename, map_prod, norm_prod, pow_mul, pow_mul, ← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun f hf => (p2 _ f R (2 ^ R) ((hsProp f).1 hf).2.1.1
        (fun m => by exact_mod_cast ((hsProp f).1 hf).2.1.2 m) _ ρ r1 fun i => r2 _).trans ?_
      have : (R : ℝ) + 1 ≤ 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
      rw [Fintype.card_fin, pow_add (2 : ℝ), pow_mul, mul_comm ((2 : ℝ) ^ R)]
      have p : (0 : ℝ) ≤ 2 ^ R := pow_nonneg zero_le_two R
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg R) zero_le_one) this _) p)
        (pow_le_pow_right₀ r1 (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans r1) R) (mul_nonneg (pow_nonneg p _) p)
    · rw [Fintype.card_fin]
      exact polynomial_box_cost_le hContainsSL4 hw
    · obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      rw [← IsHomogeneous.prod s (fun f => f) k hk h₀, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
      rfl
  have eZ : ∀ a, StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a = blockTest g r M w R := fun a => Set.ext fun T => and_congr_right fun _ => by
    refine Set.forall_mem_range.trans (forall_congr' fun c => ?_)
    rw [aeval_rename, map_prod, prod_eq_zero_iff, show Sum.elim a (D.θ T) ∘ Sum.inr ∘ e.symm ∘ c = co M T ∘ c from
      _root_.funext fun i => by simp [d2]]
    simp only [hsProp, and_assoc]
  refine ⟨homogeneous_forms_eq_of_reindex e d2 _ ▸ eZ _ ▸ (A.degree_bound_of_rank_presentation pr F.AlgNumbers Fin.elim0).closure_subset2 subset_rfl, ?_⟩
  obtain ⟨ω, a1, a2, a3, hMulLeftLe⟩ := z g M lv r ⊥ D _ hDSpec 0 (Nat.zero_le _) 𝒢 pr Fin.elim0 1 0
    ⟨⊥, {}, Fin.elim0, IntermediateField.finrank_bot.le, fun i => i.elim0, by simp [Special2.ht]⟩
  rw [eZ, show F.coordForm D.θ = F.coordForm (co M) from homogeneous_forms_eq_of_reindex e d2 _] at a2 a3 hMulLeftLe
  rw [E_comp] at a1
  have h : ω ≤ E (700 * ((g + r) ^ 2 + 3)) R := by
    refine le_trans ?_ ((le_E_succ_of_Le hContainsSL4 (Le.pow (Le.discriminant_estimates_le_bound (a := 3)) (Le.pairSub (le_refl (E (600 * ((g + r) ^ 2 + 3) + 1) R))))).trans
      (E_mono_index (by omega) R))
    generalize E (600 * ((g + r) ^ 2 + 3) + 1) R = c at a1
    norm_num at a1
    exact_mod_cast a1
  exact ⟨a2, a3.trans h, fun W m => A.CoordinateRelationDegreeBound.mono (coordinate_dependence_of_reindex e d2 (hMulLeftLe W m).1) h⟩

end MixedShimura2.periodMatrix3
