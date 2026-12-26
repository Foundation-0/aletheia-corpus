/- Reading edition
Defines the dependency bound for matching snapshots and bounds the circuit size of
computing selection data, routed values, unmatched rank bits and the summed family
substituted into another formula.
-/

module

public import P.Auxiliary.S.SelectionRoundsAndOppositeKeyRouting

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J CodeBit L : Type} [Fintype J] [Fintype CodeBit] [Fintype L] {t n : ℕ}
  (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : CodeBit ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def matchingDependencyBound (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev MatchingSnapshot (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma snapshot_check_size_bound {κ : Type} (ρ : J × (Bool ⊕ CodeBit) → κ) (o : κ) (y : J) {v : (κ → F) → J → F}
    {u : (κ → F) → F} (hWitness : ∀ j, DependsOnOneCoord (v · j)) (hu : DependsOnOneCoord u) (ψ : MatchingSnapshot D → F) :
    hasSizeBound (8 * 2 ^ matchingDependencyBound D) fun z => indicator2 (z o = ψ ((selectedAt g (hasActiveRole fun p => z (ρ p)) D y,
      fun s => v z ((permutationWithLastIdentity g D s)⁻¹ y)), hasActiveRole (fun p => z (ρ p)) y, v z y, u z)) := by
  have lit : ∀ f : (κ → F) → F, DependsOnOneCoord f → DependsOnAtMost 1 f := by
    rintro f ⟨i, φ, h⟩
    rw [funext h]
    exact DependsOnAtMost.one2 i φ
  have hComponentDegree (j : J) : DependsOnAtMost 2 fun z : κ → F => hasActiveRole (fun p => z (ρ p)) j :=
    (DependsOnAtMost.coord3 (ρ (j, .inl true))).eq_zero_of_zsmul_eq_zero (DependsOnAtMost.coord3 (ρ (j, .inl false)))
      fun a b c => a = 1 ∧ (b = 1 ↔ c = true)
  have hfr (r : Fin (D + 1)) (j : J) := (role_survival_dependency_bound g hComponentDegree r j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) r.is_le))
  have hCombinedFamily := dependency_bound_family fun r => (hfr r ((permutationWithLastIdentity g D r)⁻¹ y)).eq_zero_of_zsmul_eq_zero (hfr r y)
    fun a b => a.1 false ∧ a.2 ∧ b.2 ∧ (r.1 ≠ D → b.1 true)
  have hvs := dependency_bound_family fun s : Fin (D + 1) => lit _ (hWitness ((permutationWithLastIdentity g D s)⁻¹ y))
  refine circuit_of_bounded_formula (((DependsOnAtMost.coord3 o).eq_zero_of_zsmul_eq_zero ((hCombinedFamily.eq_zero_of_zsmul_eq_zero hvs Prod.mk).eq_zero_of_zsmul_eq_zero ((hComponentDegree y).eq_zero_of_zsmul_eq_zero
    ((lit _ (hWitness y)).eq_zero_of_zsmul_eq_zero (lit _ hu) Prod.mk) Prod.mk) Prod.mk) fun a w => indicator2 (a = ψ w)).mono ?_)
  exact le_of_eq (by simp [matchingDependencyBound]; ring)

def MatchingSnapshot.toFinsupp2 {D : ℕ} (b : Bool) (p : MatchingSnapshot D) : Prop :=
  cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def MatchingSnapshot.routedValue {D : ℕ} (b : Bool) (p : MatchingSnapshot D) : F :=
  cond b (indicator2 (p.2.1 true) * p.2.2.1) (selectionMatrix p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ CodeBit) → ι) (ρ' : J × L → ι)

lemma unmatched_graph_size_bound : hasGraphSizeBound (card (Bool × J) * (8 * 2 ^ matchingDependencyBound D))
    fun (z : ι → F) (p : Bool × J) => indicator2 (toFinsupp2 g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.empty2
  exact congr_fun2 (indicator_forall fun p : Bool × J => snapshot_check_size_bound g D (fun q => .inl (ρ q)) (.inr p) p.2
    (fun _ => .const 0) (.const 0) fun w => indicator2 (MatchingSnapshot.toFinsupp2 p.1 w))
    fun x => bool_indicator_congr funext_iff

lemma prefix_count_bits_graph_size_bound (hk : card J < 2 ^ n) (r : Bool × J → ι) :
    hasGraphSizeBound (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) =>
      binaryDecode n (prefixCount (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.empty2
  refine congr_fun2 (indicator_forall fun b => prefix_count_circuit (act := fun x j => x (.inl (r (b, j))))
    (r := fun x t k => x (.inr (b, t, k))) (fun _ => DependsOnOneCoord.coord3 _) fun _ _ => DependsOnOneCoord.coord3 _)
    fun x => bool_indicator_congr ?_
  simp only [funext_iff, Prod.forall]
  exact ⟨fun h b t => (congrArg binaryEncode (funext (h b t))).trans
      (binaryEncode_binaryDecode ((card_le_univ _).trans_lt hk)),
    fun h b t k => congrFun (eq_binaryDecode_of_encode_eq (h b t)) k⟩

def routedBoxInput (c : J × (Bool ⊕ CodeBit) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) :
    BoxInputIndex (t + 1) L → F :=
  Sum.elim (permutationTags g D e₄ e₅ c ν j) fun p => routedValue g D c (fun y => z (y, p.2)) p.1 j

lemma routed_inputs_graph_size_bound (r : Bool → J → Fin n → ι) : hasGraphSizeBound (card (J × BoxInputIndex (t + 1) L) * (8 * 2 ^ matchingDependencyBound D))
    fun (z : ι → F) (p : J × BoxInputIndex (t + 1) L) =>
      routedBoxInput g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.empty2
  refine congr_fun2 (indicator_forall fun p => ?_) fun x => bool_indicator_congr funext_iff
  have hInlReindex := snapshot_check_size_bound g D (κ := ι ⊕ J × BoxInputIndex (t + 1) L) fun q => .inl (ρ q)
  obtain ⟨j, (_ | ⟨b, i⟩) | ⟨b, l⟩⟩ := p
  · exact hInlReindex _ j (fun _ => .const 0) (.const 0)
      fun w => indicator2 (w.2.1 true ∨ MatchingSnapshot.toFinsupp2 true w)
  · cases i using Fin.cases with
    | zero =>
      exact hInlReindex _ j (fun _ => .const 0) (.const 0)
        fun w => indicator2 (MatchingSnapshot.toFinsupp2 b w)
    | succ i =>
      exact hInlReindex _ j (fun y => dependsOnOneCoord_extend e₄ (fun k => .inl (ρ (y, .inr k))) i)
        (dependsOnOneCoord_extend e₅ (fun k => .inl (r b j k)) i)
        fun w => if MatchingSnapshot.toFinsupp2 b w then w.2.2.2 else MatchingSnapshot.routedValue b w
  · exact hInlReindex _ j (fun y => DependsOnOneCoord.coord3 (.inl (ρ' (y, l)))) (DependsOnOneCoord.coord3 (.inr (j, .inr (b, l))))
      (MatchingSnapshot.routedValue b)

lemma size_bound_subst_routed_box_input [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × BoxInputIndex (t + 1) L → F) → LaurentPoly}
    (h : hasSizeBound s Φ) : hasSizeBound (card J * (50 * 2 ^ matchingDependencyBound D * (n + card (BoxInputIndex (t + 1) L) + 1)) + s)
      fun z : ι → F => Φ (Sum.elim z fun p => routedBoxInput g D e₄ e₅ (fun p => z (ρ p))
        (unmatchedRankBits g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  refine ((unmatched_graph_size_bound g D ρ).use <| (prefix_count_bits_graph_size_bound hk fun q => .inr q).use <|
    (routed_inputs_graph_size_bound g D e₄ e₅ (fun q => .inl (.inl (ρ q))) (fun q => .inl (.inl (ρ' q)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use <|
    reindex_vars h (Sum.elim (fun i => .inl (.inl (.inl i))) .inr)).mono ?_
    fun z => congrArg Φ <| funext fun i => by
      cases i <;> simp [unmatchedRankBits, prefixCount, growthRate, indicator_eq_one_iff]
      congr 1
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := J))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := matchingDependencyBound D))
    rw [hc, hm]
    ring_nf
    omega

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
