import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

namespace RungLaws

variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem topLevel_le_pow_add_one {l : ι} (hτ : τ l ≤ 1) : rr K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem topLevel_bounds {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ rr K τ l ∧ rr K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rr K τ l ∧
      rr K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, topLevel_le_pow_add_one hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem exists_topLevel_eq_succ (l : ι) : ∃ c, rr K τ l = c + 1 := ⟨_, rfl⟩

theorem effectiveChainVariable_add_one (β : Blk dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    rung K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem eq_of_effectiveChainVariable_eq {β β' : Blk dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    rung K dep β i = rung K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [rung, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [rung] at h
  | _ + 1, 0, _, _, h => by simp [rung] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [effectiveChainVariable_add_one β (Nat.le_of_succ_le_succ hi), effectiveChainVariable_add_one β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem effectiveChainVariable_ne_inr (β β' : Blk dep) : ∀ i, rung K dep β i ≠ .inr (β', true)
  | 0 => by simp [rung]
  | _ + 1 => by simp [rung]

theorem size_rung_eq (β : Blk dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → sz K dep (rung K dep β i) = K.zW + i * K.L
  | 0, _ => by simp [rung, sz]
  | i + 1, hi => by
    rw [effectiveChainVariable_add_one β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem profile_rung_eq (hτ : ∀ l, τ l ≤ 1) (β : Blk dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ rr K τ (G.Blk.l β) → aP K dep τ (rung K dep β i, j) = wtN (G.Blk.j β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [effectiveChainVariable_add_one β (Nat.le_of_succ_le_succ (hi.trans (topLevel_le_pow_add_one (hτ _))))]
    exact if_pos hi

theorem a0_base (hτ : ∀ l, τ l ≤ 1) (β : Blk dep) (j : Fin n) :
    a0 K dep τ (base K dep τ (β, false), j) = wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j := by
  obtain ⟨c, hc⟩ := exists_topLevel_eq_succ (K := K) (τ := τ) (G.Blk.l β)
  have hcQ : c ≤ K.Q ^ 13 := by
    have := topLevel_le_pow_add_one (K := K) (hτ (G.Blk.l β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show a0 K dep τ (rung K dep β (rr K τ (G.Blk.l β)), j) = _
  rw [hc, effectiveChainVariable_add_one β hcQ]
  exact if_pos hc.ge

theorem wtN_eq_wtO {o : ℕ} (ho : o < n) (i : ℕ) : (wtN (n := n) o i : Fin n → ℝ≥0) = orderClassWeight ⟨o, ho⟩ i := by
  funext j
  unfold wtN orderClassWeight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem interlace_wtN (hS : Shape K dep τ) (β : Blk dep) (i : ℕ) :
    Interlace (wtN (n := n) (G.Blk.j β) (i + 1)) (wtN (G.Blk.j β) i) := by
  have ho : G.Blk.j β < n := lt_of_lt_of_le β.2 (hS.depth_pos_and_le (G.Blk.l β)).2
  rw [wtN_eq_wtO ho, wtN_eq_wtO ho]
  exact interlace_orderClassWeight _ i

theorem base_injective (hτ : ∀ l, τ l ≤ 1) : Function.Injective (base K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change rung K dep β (rr K τ (G.Blk.l β)) = rung K dep β' (rr K τ (G.Blk.l β')) at h
    rw [(eq_of_effectiveChainVariable_eq (topLevel_le_pow_add_one (hτ _)) (topLevel_le_pow_add_one (hτ _)) h).1]
  · exact absurd h (effectiveChainVariable_ne_inr (K := K) β β' (rr K τ (G.Blk.l β)))
  · exact absurd h.symm (effectiveChainVariable_ne_inr (K := K) β' β (rr K τ (G.Blk.l β')))
  · change (Sum.inr (β, true) : EffectiveVariableIndex K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem thI_base_eq (ω : ι → ℝ≥0) :
    (∀ α j, thI K dep τ ω (base K dep τ α, j) = th K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (base K dep τ) → thI K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := exists_topLevel_eq_succ (K := K) (τ := τ) (G.Blk.l β)
      show thI K dep τ ω (rung K dep β (rr K τ (G.Blk.l β)), j) = th K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := base K dep τ) (β, true))).elim

theorem card_le_two_mul (hN : K.Nums) (hS : Shape K dep τ) :
    Fintype.card (EffectiveVariableIndex K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (EffectiveUpperChainIndex K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (BlockVariableName dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.nat_mul_pow_le (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (Blk dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (Blk dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (Blk dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (Blk dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (Blk dep) * 2 ≤ Fintype.card (Blk dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (Blk dep) * (K.Q ^ 13 + 1) + Fintype.card (Blk dep) * 2 =
      Fintype.card (Blk dep) * (K.Q ^ 13 + 3) := by ring
  simp only [EffectiveVariableIndex, EffectiveUpperChainIndex, BlockVariableName, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem wtN_le_ite (o i : ℕ) (j : Fin n) : (wtN o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold wtN
  split_ifs <;> simp

theorem sum_wtN_le_index_add (o i : ℕ) : ∑ j : Fin n, (wtN o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (wtN o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => wtN_le_ite o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem sum_wtN_le_pow (hN : K.Nums) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (wtN o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_wtN_le_index_add (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.n_le'
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.pow_le_pow (i := 1) (j := 13) (by norm_num)
  have h5 := hN.one_le_pow 13
  linarith

theorem sum_le_card_mul {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_upperRungWeights_le (hN : K.Nums) (y : EffectiveUpperChainIndex K dep) : ∑ j, (aY K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l y.1)
  · simp only [aY, if_pos hc]
    exact sum_wtN_le_pow hN (Nat.succ_le_of_lt y.2.2)
  · simp only [aY, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_aP_le (hN : K.Nums) : ∀ x : EffectiveVariableIndex K dep, ∑ j, (aP K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_upperRungWeights_le hN y
  | .inr (β, false) => sum_wtN_le_pow hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_th_le (hN : K.Nums) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : BlockVariableName dep, ∑ j, (th K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.Blk.l β) = τ (G.Blk.l β)
    · simp only [th, if_pos hc]
      exact sum_wtN_le_pow hN (topLevel_le_pow_add_one (hτ _))
    · simp only [th, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem card_mul_le (hN : K.Nums) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.Q_ge']) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem of_shape (hN : K.Nums) (hS : Shape K dep τ) : RungLaws K dep τ where
  effectiveRungBounds _ := topLevel_bounds (hS.tau _)
  rung_injective _ _ _ _ hi hi' h := eq_of_effectiveChainVariable_eq hi hi' h
  chainVariable_ne β β' i := effectiveChainVariable_ne_inr β β' i
  chainVariable_succ x := effectiveChainVariable_add_one x.1 (Nat.le_of_lt_succ x.2.2)
  size_rung β i hi := size_rung_eq β i hi
  profile_rung β i j hi := profile_rung_eq hS.tau β i j hi
  a0_top β j := a0_base hS.tau β j
  interlace β i := interlace_wtN hS β i
  base_inj := base_injective hS.tau
  thI_base ω := thI_base_eq ω
  card := by
    obtain ⟨h1, h2, h3⟩ := card_le_two_mul hN hS
    have h15 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.Q_ge])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans h15, h2.trans h15, h3.trans h15⟩
  size x := by
    have hzs := hN.zs
    have hJ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.J_pos.le (hN.pow_pos' 12).le
    have hW : K.zX ≤ K.zW := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨hN.sizes.2 _ hy, ?_⟩
      show K.zX ≤ K.zW + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.L_pos.le
      linarith
    | .inr (_, false) =>
      exact ⟨(by simpa using hN.sizes.2 0 (Nat.zero_le _) : K.zW ∈ K.S.sizes), hW⟩
    | .inr (_, true) => exact ⟨hN.sizes.1, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hNm⟩ := card_le_two_mul hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sum_le_card_mul _ _ (sum_upperRungWeights_le hN)).trans (card_mul_le hN hY)
    · exact (sum_le_card_mul _ _ (sum_aP_le hN)).trans (card_mul_le hN hI)
    · exact (sum_le_card_mul _ _ (sum_th_le hN hS.tau ω)).trans (card_mul_le hN hNm)

end RungLaws

theorem rungFactsOf : RungCombinatoricsOf := by
  intro _ _ _ _ _ _ _ _ _ _ hN hS
  exact RungLaws.of_shape hN hS

end AbcNumberFields.E.Scale
