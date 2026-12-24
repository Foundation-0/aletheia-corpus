/- Reading edition
Classifies vertices by the smallest dyadic level bounding their active ports, places them
by rank into dyadic slots, proves unique placement under counting hypotheses, and bounds
the graph size of the resulting table.
-/

module

public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelectionPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ShiftedNames
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.empty2

variable {R X PortIndex V : Type} [Fintype X] [Fintype PortIndex] [Fintype V] {J γ : ℕ}

lemma mem_iff_exists_select_by_rank {S : PortIndex → Prop} {n : ℕ} (h : predCount S ≤ n) (j : PortIndex) :
    S j ↔ ∃ s : Fin n, selectByRank S s = some j := by
  exact ⟨fun hj => ⟨⟨_, (rank_lt_card hj).trans_le h⟩, select_by_rank_eq_some_iff.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ => (select_by_rank_eq_some_iff.1 e).1⟩

lemma select_by_rank_unique_index {S : PortIndex → Prop} {i i' : ℕ} {j : PortIndex} (h : selectByRank S i = some j)
    (h' : selectByRank S i' = some j) : i = i' := by
  exact (select_by_rank_eq_some_iff.1 h).2.symm.trans (select_by_rank_eq_some_iff.1 h').2

def SizeParams (γ : ℕ) (ac : Bool → PortIndex → Prop) (j : ℕ) : Prop := ∀ b, predCount (ac b) ≤ 2 ^ j * cond b 1 γ
def IsFirstAdmissibleIndex (γ : ℕ) (ac : X → Bool → PortIndex → Prop) (j : ℕ) (v : X) : Prop :=
  SizeParams γ (ac v) j ∧ (j = 0 ∨ ¬ SizeParams γ (ac v) (j - 1))
def vertexAtPlace (γ : ℕ) (ac : X → Bool → PortIndex → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := selectByRank (IsFirstAdmissibleIndex γ ac p.1) (Fintype.equivFin _ p.2)

lemma SizeParams.mono {ac : Bool → PortIndex → Prop} {i j : ℕ} (H : SizeParams γ ac i) (h : i ≤ j) : SizeParams γ ac j := by
  exact fun b => (H b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h))

variable {ac : X → Bool → PortIndex → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma IsFirstAdmissibleIndex.unique2 {i j : ℕ} {v : X} (hi : IsFirstAdmissibleIndex γ ac i v) (hj : IsFirstAdmissibleIndex γ ac j v) : i = j := by
  by_contra hNonzero
  rcases Nat.lt_or_gt_of_ne hNonzero with l | l
  · exact hj.2.resolve_left (by omega) (hi.1.mono (by omega))
  · exact hi.2.resolve_left (by omega) (hj.1.mono (by omega))

lemma exists_scheme_class (hγ : 1 ≤ γ) (h1 : card PortIndex ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), IsFirstAdmissibleIndex γ ac j v := by
  have hIndexJ : SizeParams γ (ac v) J := fun b =>
    (card_le_univ _).trans (h1.trans (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  refine ⟨⟨Nat.find ⟨J, hIndexJ⟩, Nat.lt_succ_of_le (Nat.find_min' _ hIndexJ)⟩, Nat.find_spec ⟨J, hIndexJ⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ⟨J, hIndexJ⟩) with h | h
  exacts [.inl h, .inr (Nat.find_min _ (Nat.sub_lt h one_pos))]

lemma IsFirstAdmissibleIndex.width_params_exist {j : ℕ} {v : X} (h : IsFirstAdmissibleIndex γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + predCount (ac v true)) + predCount (ac v false)) := by
  obtain ⟨h1, h | h⟩ := h
  · subst h; simp; nlinarith
  cases j with
  | zero => exact absurd h1 h
  | succ k =>
    simp only [SizeParams, not_forall, not_le, Nat.add_sub_cancel] at h
    obtain ⟨_ | _, h⟩ := h <;> simp [pow_succ] at h ⊢ <;> nlinarith

lemma scheme_class_card_mul_le (j : ℕ) :
    predCount (IsFirstAdmissibleIndex γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + predCount (ac v true)) + predCount (ac v false)) := by
  unfold predCount
  rw [card_eq_sum_ones, sum_mul, mul_sum]
  simp only [one_mul]
  exact (sum_le_sum fun v hWitness => IsFirstAdmissibleIndex.width_params_exist (by simpa using hWitness)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma active_count_le_of_vertex_at_place {p : Σ j, Pl j} {v : X} (h : vertexAtPlace γ ac Pl p = some v) (b : Bool) :
    predCount (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := by
  exact (select_by_rank_eq_some_iff.1 h).1.1 b

lemma exists_unique_vertex_place (hγ : 1 ≤ γ) (h1 : card PortIndex ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + predCount (ac v true)) + predCount (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ))
    (v : X) :
    ∃! p, vertexAtPlace γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_scheme_class (ac := ac) hγ h1 v
  have hc := Nat.le_of_mul_le_mul_right ((scheme_class_card_mul_le j).trans (h3 j))
    (Nat.mul_pos (Nat.two_pow_pos _) hγ)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (rank_lt_card hj).trans_le hc⟩⟩, select_by_rank_eq_some_iff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨j', x⟩ h
  obtain rfl := Fin.ext (IsFirstAdmissibleIndex.unique2 (select_by_rank_eq_some_iff.1 h).1 hj)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact (Fintype.equivFin _).injective (Fin.ext (by simpa using (select_by_rank_eq_some_iff.1 h).2.symm))

set_option maxHeartbeats 2000000 in
lemma graph_size_routed_port_data {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → PortIndex → Prop)
    (valueMap3 : (R → F) → X → PortIndex → V → F)
    (ha : ∀ v b j, hasGraphSizeBound q fun κ (_ : Unit) => indicator2 (ac κ v b j))
    (hWitness : ∀ v j k, hasGraphSizeBound q fun κ (_ : Unit) => valueMap3 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card PortIndex ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (h6 : card V ≤ q) (h7 : σ ≤ q) (hLabelCardLeEightSq : 10 ^ 5 ≤ q)
    (hTwoMulNLePow : 2 * N ≤ 2 ^ σ) (hDoubleSizeLePow : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    hasGraphSizeBound (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (vertexAtPlace γ (ac κ) Pl y.1).elim 0 fun v =>
        (selectByRank (ac κ v y.2.1) y.2.2.1).elim 0 (valueMap3 κ v) y.2.2.2 := by
  have hQLower : 100000 ≤ q := by simpa using hLabelCardLeEightSq
  have hn : 2 ^ J ≤ 2 ^ J * γ := Nat.le_mul_of_pos_right _ hγ
  have hIndexJ : J < 2 ^ J := Nat.lt_two_pow_self
  have hFinOfNatVal : ∀ m, m ≤ J → ∀ b,
      (Fin.ofNat (2 ^ J * γ + 1) (2 ^ m * cond b 1 γ) : ℕ) = 2 ^ m * cond b 1 γ := fun m h b =>
    Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul (two_pow_mono h) (show cond b 1 γ ≤ γ by cases b <;> simp [hγ]); omega)
  have hKappaBitIndices := hasGraphSizeBound.assembleBits (s := q) (g := fun κ (t : X × PortIndex × (Bool ⊕ Option V)) =>
      t.2.2.elim (fun b => indicator2 (ac κ t.1 b t.2.1)) fun (o : Option V) =>
        o.elim 1 (valueMap3 κ t.1 t.2.1)) fun
    | (v, j, .inl b) => ha v b j
    | (_, _, .inr none) => (hasGraphSizeBound.graph_size_of_finite_lookup (ι := R) (κ := Empty) nofun fun _ => 1).le (by simp; omega)
        fun _ => rfl
    | (v, j, .inr (some k)) => hWitness v j k
  have hSumBitIndices := hasGraphSizeBound.assembleBits fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V =>
    hasGraphSizeBound.graph_size_of_finite_lookup (t.elim (fun vj e => ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ => p)
      (t.elim (fun vj y => indicator2 ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y => y (true, true))
  have hSigmaBitIndices := hasGraphSizeBound.assembleBits fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V =>
    hasGraphSizeBound.graph_size_of_finite_lookup (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun z => z ()
  refine ((((hKappaBitIndices.comp (hasGraphSizeBound.pi_family fun vb : X × Bool => hasGraphSizeBound.valueAtRank (V := Option V) (σ := σ)
    (n := 2 ^ J * γ + 1) (by omega) (fun j => (vb.1, j, .inl vb.2)) fun j o =>
    (vb.1, j, .inr o))).comp
    hSumBitIndices).comp (hasGraphSizeBound.pi_family fun j : Fin (J + 1) => hasGraphSizeBound.valueAtRank (V := Bool × Fin (2 ^ J * γ + 1) × V) (σ := σ)
    (n := N) (by omega) (fun v => .inl (v, j)) fun v t => .inr ((v, t.1), t.2.1, some t.2.2))).comp
    hSigmaBitIndices).le ?_ ?_
  · have hJSuccLeQ : J + 1 ≤ q := by omega
    have hs : ∑ j, card (Pl j) ≤ N * q ^ 1 :=
      (sum_le_sum fun j _ => h2 j).trans (by simp; nlinarith)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sigma, Fintype.card_unit, Nat.reducePow, Nat.reduceMul] at hs ⊢
    generalize ∑ j, card (Pl j) = P at hs ⊢
    have hCardLeQ : card PortIndex ≤ q := by omega
    generalize 2 ^ J * γ = g at h5 ⊢
    have one : 1 ≤ q ^ 1 := le_pow_one_of_le (by omega)
    have hTwoLeQPow : 2 ≤ q ^ 1 := le_pow_one_of_le (by omega)
    have hGSuccLeQPow : g + 1 ≤ q ^ 1 := le_pow_one_of_le h5
    have hJSuccLeQPow : J + 1 ≤ q ^ 1 := le_pow_one_of_le hJSuccLeQ
    have hQPowLower : 100000 ≤ q ^ 1 := le_pow_one_of_le hQLower
    have hDepthBound2 := add_le_pow_add_succ (le_pow_one_of_le h6) one
    have hDepthBound := add_le_pow_add_succ (le_pow_one_of_le h7) one
    have hInvKProductBound := mul_le_pow_add hTwoLeQPow (mul_le_pow_add hGSuccLeQPow (le_pow_one_of_le h6))
    have hDepthProductBound := mul_le_pow_add (le_pow_one_of_le hCardLeQ) (add_le_pow_add_succ hTwoLeQPow hDepthBound2)
    have nN : N ≤ N * q ^ 0 := le_mul_pow_zero_of_le le_rfl
    have hCardXLeScaled : card X ≤ N * q ^ 0 := le_mul_pow_zero_of_le h4
    have hScaledInvKBound := mul_le_scaled_pow_add hCardXLeScaled hTwoLeQPow
    have hCardXMulJSuccBound := mul_le_scaled_pow_add hCardXLeScaled hJSuccLeQPow
    have hScaledProductBound := mul_le_scaled_pow_add hScaledInvKBound (mul_le_pow_add hGSuccLeQPow hDepthBound2)
    exact scaled_pow_bound_mono (add_le_scaled_pow_add_succ (mul_le_scaled_pow_add_comm (mul_le_scaled_pow_add nN hInvKProductBound) hJSuccLeQPow) (add_le_scaled_pow_add_succ (add_le_scaled_pow_add_succ (add_le_scaled_pow_add_succ hCardXMulJSuccBound hScaledProductBound) (add_le_scaled_pow_add_succ (add_le_scaled_pow_add_succ hScaledProductBound (add_le_scaled_pow_add_succ (add_le_scaled_pow_add_succ (mul_le_scaled_pow_add hCardXLeScaled hDepthProductBound)
      (add_le_scaled_pow_add_succ (mul_le_scaled_pow_add (mul_le_scaled_pow_add hCardXLeScaled hDepthProductBound) (le_pow_one_of_le le_rfl)) (mul_le_scaled_pow_add hScaledInvKBound (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add hQPowLower (add_le_pow_add_succ (le_pow_one_of_le hCardLeQ) hGSuccLeQPow))
      (add_le_pow_add_succ (add_le_pow_add_succ hDepthBound2 (le_pow_one_of_le h7)) one)) (pow_le_pow_mul_of_le_pow 2 hDepthBound))))) (mul_le_scaled_pow_add (add_le_scaled_pow_add_succ hCardXMulJSuccBound hScaledProductBound) (le_pow_one_of_le (by omega)))))
      (mul_le_scaled_pow_add_comm (mul_le_scaled_pow_add (mul_le_scaled_pow_add (mul_le_scaled_pow_add_comm (add_le_scaled_pow_add_succ hCardXLeScaled nN) hQPowLower) (add_le_pow_add_succ (add_le_pow_add_succ hInvKProductBound (le_pow_one_of_le h7)) one)) (pow_le_pow_mul_of_le_pow 2 hDepthBound)) hJSuccLeQPow)))
      (mul_le_scaled_pow_add (mul_le_scaled_pow_add hs hInvKProductBound) (le_pow_one_of_le (by omega))))) (by omega)
  intro κ; funext y; obtain ⟨⟨j, x⟩, b, i, k⟩ := y
  have e1 : ∀ {α β : Type} (o : Option α) (f : α → β → F) (w : β),
      (o.elim 0 f) w = o.elim 0 (f · w) := fun o _ _ => by cases o <;> rfl
  have e2 : ∀ {α : Type} (o : Option α), (o.elim 0 fun _ => (1 : F)) = 0 ↔ o = none := fun o => by
    cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [vertexAtPlace, selected_value_eq_option_elim, indicator_eq_one_eq_prop, Sum.elim_inl, Sum.elim_inr, Fin.coe_castLE, e1,
    Option.elim_none, Option.elim_some, e2, select_by_rank_eq_none_iff, hFinOfNatVal _ hj.1, hFinOfNatVal _ hj.2,
    cond_true, cond_false]
  rfl
end
end AuxiliaryTheory.SignedSumProduct.ShiftedNames
