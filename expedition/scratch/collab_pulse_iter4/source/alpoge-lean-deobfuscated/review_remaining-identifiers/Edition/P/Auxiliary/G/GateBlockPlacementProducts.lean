/- Reading edition
Places vertices into dyadic blocks per gate index, defines block outputs and initial
labels, proves unique placement from weight counts, and shows the product over gates
equals the product of saturated vertex sums.
-/

module

public import P.Auxiliary.D.DyadicPortOperatorEncoding
public import P.Auxiliary.D.DyadicSchemeClassPlacement

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ShiftedNames
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a codeLength : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1))
  (cd : 𝓜.squareCoords → Fin codeLength → F)
variable {X Λ C T GateIndex : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype GateIndex] {J M : ℕ}
  (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → LatticeExpression l) → LaurentPoly)

abbrev RulePiece (GateIndex : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := GateIndex × Fin (2 ^ (M - j))
def activePort (v : X) : Bool → C ⊕ Λ → Prop := act2 (st v) (op v)
def blockVertex (j : GateIndex) (p : DyadicBlock J M) : Option X := vertexAtPlace γ (activePort st op) (RulePiece GateIndex J M) ⟨p.1, j, p.2⟩
def blockOutput (j : GateIndex) (s : DyadicOutputIndex J M) : Option T :=
  (blockVertex γ st op j s.1).bind fun v => (selectByRank (activePort st op v true) s.2).bind (portOutput (st v))
def initialLabelBit (cl : Option Λ ↪ (Fin J → F)) (j : GateIndex) (y : TaggedExpansionIndex J M γ codeLength l (a + 1)) : F :=
  (blockVertex γ st op j y.1).elim 0 fun v =>
    (selectByRank (activePort st op v y.2.1) y.2.2.1).elim 0 (portEncoding e cd (st v) (op v) cl) y.2.2.2
def UniqueBlockPlacement (GateIndex : Type) [Fintype GateIndex] (J M : ℕ) : Prop :=
  ∀ v, ∃! p : GateIndex × DyadicBlock J M, blockVertex γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_level_place_mul_pow (h : J ≤ M) (j : Fin (J + 1)) :
    card (RulePiece GateIndex J M j) * 2 ^ j.1 = card GateIndex * 2 ^ M := by
  simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((Nat.le_of_lt_succ j.2).trans h)]

lemma unique_block_placement_of_capacity (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + predCount (activePort st op v true)) + predCount (activePort st op v false)) ≤
      card GateIndex * (2 ^ M * γ)) :
    UniqueBlockPlacement γ st op GateIndex J M := by
  intro v
  obtain ⟨⟨j, w, q⟩, hTripleWitness, hu⟩ := exists_unique_vertex_place (ac := activePort st op) (Pl := RulePiece GateIndex J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_level_place_mul_pow hM, mul_assoc]) v
  exact ⟨⟨w, j, q⟩, hTripleWitness, fun ⟨w', j', q'⟩ h' => by cases hu ⟨j', w', q'⟩ h'; rfl⟩

lemma active_count_le_of_block_vertex {j : GateIndex} {p : DyadicBlock J M} {v : X} (h : blockVertex γ st op j p = some v) (b : Bool) :
    predCount (activePort st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ :=
  active_count_le_of_vertex_at_place h b

lemma block_output_eq_some_iff {j : GateIndex} {s : DyadicOutputIndex J M} {t : T} :
    blockOutput γ st op j s = some t ↔ ∃ v i, blockVertex γ st op j s.1 = some v ∧
      selectByRank (activePort st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [blockOutput, Option.bind_eq_some_iff, Sum.exists, portOutput, Option.join_eq_some_iff]

lemma output_slot_unique_of_vertex_port (h : UniqueBlockPlacement γ st op GateIndex J M) {s s' : GateIndex × DyadicOutputIndex J M} {v : X} {i : C ⊕ Λ}
    (c : blockVertex γ st op s.1 s.2.1 = some v) (d : selectByRank (activePort st op v true) s.2.2 = some i)
    (c' : blockVertex γ st op s'.1 s'.2.1 = some v) (d' : selectByRank (activePort st op v true) s'.2.2 = some i) :
    s = s' := by
  obtain ⟨j, p, k⟩ := s
  obtain ⟨j', p', k'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  cases Fin.ext (select_by_rank_unique_index d d')
  rfl

lemma exists_block_output_iff (h : UniqueBlockPlacement γ st op GateIndex J M) (t : T) :
    (∃ (j : GateIndex) (s : DyadicOutputIndex J M), blockOutput γ st op j s = some t) ↔
      ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨_, _, hs⟩ => (block_output_eq_some_iff.1 hs).imp fun _ ⟨i, _, _, hi⟩ => ⟨i, hi⟩,
    fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨k, hk⟩ := (mem_iff_exists_select_by_rank (active_count_le_of_block_vertex hp true) (.inr i)).1 (by simp [activePort, act2, portOutput, hi])
  exact ⟨j, ⟨p, k⟩, block_output_eq_some_iff.2 ⟨v, i, hp, hk, hi⟩⟩

lemma no_block_output_iff (h : UniqueBlockPlacement γ st op GateIndex J M) (t : T) :
    (∀ (j : GateIndex) (s : DyadicOutputIndex J M), blockOutput γ st op j s ≠ some t) ↔
      ∀ v i, st v i ≠ some (some t) := by
  simpa only [not_exists] using (exists_block_output_iff h t).not

lemma unique_block_output_of_unique_state (h : UniqueBlockPlacement γ st op GateIndex J M) {t : T}
    (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : GateIndex × DyadicOutputIndex J M, blockOutput γ st op s.1 s.2 = some t := by
  obtain ⟨⟨v, i⟩, hPairWitness, hu⟩ := ht
  refine existsUnique_of_exists_of_unique (by simpa using (exists_block_output_iff h t).2 ⟨v, i, hPairWitness⟩)
    fun s s' hs hs' => ?_
  obtain ⟨v₁, i₁, c, d, e₁⟩ := block_output_eq_some_iff.1 hs
  obtain ⟨v₂, i₂, c', d', e₂⟩ := block_output_eq_some_iff.1 hs'
  cases hu (v₁, i₁) e₁; cases hu (v₂, i₂) e₂
  exact output_slot_unique_of_vertex_port h c d c' d'

lemma card_block_outputs_le_state_count (h : UniqueBlockPlacement γ st op GateIndex J M) {A : Type} (S : A → T) :
    #{s : GateIndex × DyadicOutputIndex J M | ∃ t, blockOutput γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton (r := fun s p => blockVertex γ st op s.1 s.2.1 = some p.1 ∧
    selectByRank (activePort st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_)
    fun p _ s₁ h₁ s₂ h₂ => output_slot_unique_of_vertex_port h h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
  obtain ⟨v, i, c, d, hst⟩ := block_output_eq_some_iff.1 (mem_filter.1 hs).2.choose_spec
  exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, _, hst⟩, c, d⟩

lemma val_of_nat_active_rank (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt]
  have := Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 j.2)
  have := s.2
  cases b <;> simp only [cond_true, cond_false, mul_one] at this <;> nlinarith

def vertexSaturatedSum (st : X → Λ → Option (Option T)) (op : X → C → (Λ → LatticeExpression l) → LaurentPoly) (x : T → LatticeExpression l)
    (v : X) : LaurentPoly :=
  ∑ w : Λ → LatticeExpression l, indicator2 (∀ i, IsSaturated2 x (st v i) (w i)) * ∏ c, op v c w

lemma dyadic_product_eq_block_vertex_prod {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (hab2 : ∀ v c, op v c = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c))
    (x : T → LatticeExpression l) (j : GateIndex) :
    dyadicBlockProduct e cd J M γ
        (Sum.elim (initialLabelBit e cd γ st op cl j) fun p => (blockOutput γ st op j p.1).elim 0 x p.2) =
      ∏ p : DyadicBlock J M, (blockVertex γ st op j p).elim 1 (vertexSaturatedSum st op x) := by
  refine prod_congr rfl fun p _ => ?_
  have hOfNatValEq : ∀ s : Fin (2 ^ p.1.1 * γ), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    val_of_nat_active_rank hγ p.1 false
  have on_transport_along_over : ∀ s : Fin (2 ^ p.1.1 * 1), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    val_of_nat_active_rank hγ p.1 true
  simp only [Sum.elim_inl, Sum.elim_inr, initialLabelBit, blockOutput, hOfNatValEq, on_transport_along_over]
  rcases hp : blockVertex γ st op j p with _ | v
  · refine (consistent_block_sum_eq_saturated_sum e cd (fun _ => none) (fun _ : C => 1) (fun _ => none) (fun _ => none) hl hc h0
      (by simp) (by simp [act2, Sum.forall]) (by simp [act2, portOutput, Sum.forall]) (by simp) x).trans
      ((sum_congr rfl fun w _ => ?_).trans (sum_indicator_eq_mul_right 0 fun _ => 1))
    simp [IsSaturated2, funext_iff]
  · simp only [Option.elim_some, Option.bind_some, vertexSaturatedSum]
    exact consistent_block_sum_eq_saturated_sum e cd _ _ _ _ hl hc h0 (hab2 v) (mem_iff_exists_select_by_rank (active_count_le_of_block_vertex hp false))
      (mem_iff_exists_select_by_rank (active_count_le_of_block_vertex hp true)) (fun _ _ _ a b => Fin.ext (select_by_rank_unique_index a b)) x

lemma prod_dyadic_eq_prod_vertex_sums (h : UniqueBlockPlacement γ st op GateIndex J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (hab2 : ∀ v c, op v c = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c)) (x : T → LatticeExpression l) :
    ∏ j : GateIndex, dyadicBlockProduct e cd J M γ
        (Sum.elim (initialLabelBit e cd γ st op cl j) fun p => (blockOutput γ st op j p.1).elim 0 x p.2) =
      ∏ v, vertexSaturatedSum st op x v := by
  simp only [dyadic_product_eq_block_vertex_prod e cd hl hc h0 hγ hab2 x]
  rw [← Fintype.prod_prod_type']
  exact prod_option_elim_of_unique_fibers _ _ fun v _ => h v

lemma sum_active_input_count : ∑ v, predCount (activePort st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [predCount, card_filter, Fintype.sum_sum_type, sum_add_distrib, Fintype.sum_prod_type]
  rw [add_comm]
  congr! 4 <;> rfl

lemma sum_active_output_count :
    ∑ v, predCount (activePort st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [predCount, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_zero fun c _ => if_neg (by simp [activePort, act2, portOutput]), zero_add]
  congr! with i
  simp [activePort, act2, portOutput, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma output_count_le_of_unique_left {ExtraInput ExtraIndex : Type} [Fintype ExtraInput] {st : X → Λ → Option (Option (ExtraInput ⊕ ExtraIndex))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card ExtraInput + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine (card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_image_le (f := fun o => (h o).exists.choose)).trans_eq card_univ) _))
  obtain ⟨t | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, (h t).unique (h t).exists.choose_spec ht⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma total_weighted_port_count_le {Z : ℕ} (hγ : 1 ≤ γ) (hDataZ : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + predCount (activePort st op v true)) + predCount (activePort st op v false)) ≤
      card X * (5 * Z * γ) := by
  refine (sum_le_card_nsmul _ _ (5 * Z * γ) fun v _ => ?_).trans (by simp)
  have c (b) : predCount (activePort st op v b) ≤ 2 * Z := (card_filter_le _ _).trans (card_univ.trans_le h)
  nlinarith [c true, c false]

end
end AuxiliaryTheory.SignedSumProduct.ShiftedNames
