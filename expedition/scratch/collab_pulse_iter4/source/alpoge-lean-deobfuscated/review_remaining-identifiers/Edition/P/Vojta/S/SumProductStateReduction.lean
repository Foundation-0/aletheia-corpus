/- Reading edition
Shows that a sum product state can be replaced by a smaller one of controlled size
whenever its coordinates satisfy a bounded or small height polynomial relation, yielding a
cut step.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.P.PolynomialDerivativesAndRegularSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta
open StatementData MvPolynomial PolynomialDifferentiation2
private theorem three_mul_pow_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem card_support_le_of_totalDegree_le2 {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((exponent_le_sum_exponents2 m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem C_mul_aeval_monomial_eq_rename {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem reduce_state_of_exceptional {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : SumProductState σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.Size2 g) (hHeightBound57 : S.FieldInequalityAt c t) (hE : Exceptional2 g (S.restrictedCoordinates c t)) :
    ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 b ∧ S'.FieldInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, hHNeZero11, hHProp, hHSpec20⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with hKEq
  have hK : Bounded2 g K := (bounded_rename_iff_of_injective hinj).2 hHProp
  have hK0 : K ≠ 0 := fun h => hHNeZero11 (rename_injective _ hinj (h.trans (map_zero _).symm))
  have hKVanish : aeval (Sum.elim c t) K = 0 := by
    rw [hKEq, aeval_rename, Sum.elim_comp_map]
    exact hHSpec20
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => pderiv_rename_eq_zero_of_not_mem_range7
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have hPderivZero : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => pderiv_rename_eq_zero_of_not_mem_range7
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have hDerivBound : ∀ ℓ : List (S.γ ⊕ σ), iteratedPderiv3 ℓ K ≠ 0 → Bounded2 (g + g * g) (iteratedPderiv3 ℓ K) :=
    fun ℓ h => bounded_mono109 (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((length_le_degree_of_derivative_ne_zero h).trans hK.1)) _) (bounded_directional_derivative hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, hDerivNe, hDerivSpec⟩ := exists_maximal_right_derivative hK0
    have hVarsInl : ((iteratedPderiv3 (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) hWitness
      · exact ⟨u, rfl⟩
      · exact absurd (hDerivSpec s) (pderiv_ne_zero_of_mem_vars (Finset.mem_coe.1 hWitness))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective hVarsInl
    have hqb : Bounded2 (g + g * g) q :=
      (bounded_rename_iff_of_injective Sum.inl_injective).1 (hq ▸ hDerivBound _ hDerivNe)
    have hqDeg : q.totalDegree ≤ g := by
      rw [← total_degree_rename_of_injective Sum.inl_injective, hq]
      exact (directional_derivative_degree_le _ _).trans hK.1
    have hQNeZero : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact hDerivNe hq.symm
    have hqPderivZero : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, pderiv_directional_derivative, hKU u hu, directional_derivative_zero,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (iteratedPderiv3 (ℓ.map Sum.inr) K) = 0 := by
        rw [← aeval_aeval_sum_elim_c_x2, aeval_right_directional_derivative, hμ, directional_derivative_zero, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨hQAux22, a, ha, hQBound23⟩ := exists_nonzero_constant_derivative hQNeZero
    obtain ⟨pointPairs, u, hu, hU', h0, h1⟩ := exists_glb_finite_approx hqPderivZero hqz (ℓ := hQAux22) (by
      rw [hQBound23, aeval_C]
      simpa using ha)
    have hDirDerivNe : iteratedPderiv3 pointPairs q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : Bounded2 b (iteratedPderiv3 pointPairs q) := bounded_mono109 (by
      have := Nat.mul_le_mul_left g ((length_le_degree_of_derivative_ne_zero hDirDerivNe).trans hqDeg)
      omega) (bounded_directional_derivative hqb hqDeg pointPairs)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (iteratedPderiv3 pointPairs q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => bounded_mono109 (by omega) (hS.2.2 i)⟩,
      ⟨regular_system_erase_of_pderiv_ne_zero hHeightBound57.1 hu hU' h0 h1, hHeightBound57.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using bounded_mono109 (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := exists_nonzero_constant_derivative hμ
    have hAction9 : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← aeval_pderiv_inr2, hPderivZero l hl, map_zero]
    have hEvalZero72 : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [aeval_aeval_sum_elim_c_x2, hKVanish]
    have hValEq14 : aeval t (iteratedPderiv3 ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨pointPairs, j, hj, hT', h0, h1⟩ := exists_glb_finite_approx hAction9 hEvalZero72 hValEq14
    rw [← aeval_right_directional_derivative] at hT' h0 h1
    have hSizePos2 : iteratedPderiv3 (pointPairs.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (iteratedPderiv3 (pointPairs.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => bounded_mono109 (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨hHeightBound57.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using bounded_mono109 (by omega) (hDerivBound _ hSizePos2)
      · simpa [Function.update_of_ne hi] using bounded_mono109 (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (iteratedPderiv3 (pointPairs.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (iteratedPderiv3 (pointPairs.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change IsRegularSystemAt (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (iteratedPderiv3 (pointPairs.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact regular_system_erase_of_pderiv_ne_zero hHeightBound57.2 hj hT' h0 h1

private theorem reduce_state_of_small_relation {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : SumProductState σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.Size2 g) (hHeightBound57 : S.FieldInequalityAt c t) {r : ℝ} (hr : HasBoundedRelation g r fun i : S.T => t i) :
    ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 b ∧ S'.FieldInequalityAt c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, hHNeZero11, hHDeg, hHVars, hHSpec20⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (card_support_le_of_totalDegree_le2 hHDeg).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hHDeg
  have hPb : Bounded2 ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (coeff_norm_sum_le _ _).trans ?_⟩
    have h1 : ∀ m : H.support, coeffNorm (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, coeff_norm_monomial_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← C_mul_aeval_monomial_eq_rename]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    hHNeZero11 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have hEvalZero72 : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact hHSpec20
  have hAction9 : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    pderiv_rename_eq_zero_of_not_mem_range7 (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := exists_nonzero_constant_derivative hμ0
  have hValEq14 : aeval t (iteratedPderiv3 ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨pointPairs, j, hj, hT', h0, h1⟩ := exists_glb_finite_approx hAction9 hEvalZero72 hValEq14
  rw [← hPc, ← aeval_right_directional_derivative] at hT' h0 h1
  have hSizePos2 : iteratedPderiv3 (pointPairs.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : Bounded2 b (iteratedPderiv3 (pointPairs.map Sum.inr) P) := bounded_mono109 (by
    have := Nat.mul_le_mul_left (g + 1) ((length_le_degree_of_derivative_ne_zero hSizePos2).trans hPdeg)
    omega) (bounded_directional_derivative hPb hPdeg _)
  have hMapInj : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (iteratedPderiv3 (pointPairs.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨regular_system_extend_free_variables hHeightBound57.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (bounded_rename_iff_of_injective Sum.inl_injective).2 (bounded_mono109 (by omega) (hS.2.1 k))
    · exact bounded_zero b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (bounded_rename_iff_of_injective hMapInj).2 (bounded_mono109 (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (iteratedPderiv3 (pointPairs.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (iteratedPderiv3 (pointPairs.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change IsRegularSystemAt (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (iteratedPderiv3 (pointPairs.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact regular_system_erase_of_pderiv_ne_zero hHeightBound57.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (hHVars m)

theorem state_reduction_of_lift : StateReductionOfLift := by
  intro G G' hG g σ F _ _ _ S c t hσ hS hHeightBound57
  have hb := three_mul_pow_le_lift hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => reduce_state_of_exceptional S c t (by nlinarith) hS hHeightBound57 hE,
    fun r hr => reduce_state_of_small_relation S c t (by nlinarith) hσ hS hHeightBound57 hr⟩

end ArithmeticCore.V.Vojta
