/- Reading edition
Counts node and row spaces, shows coordinate projections depend on single inputs, and
assuming a bucket coloring claim builds valid two-layer routing with a bounded-size
realization of output consistency.
-/

module
public import P.Auxiliary.T.TwoLayerPairingNetworkGeometry
public import P.Auxiliary.P.PairConsistencyAlongEmbeddings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MainStep2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {T η : ℕ} {ι CodeBit Kv : Type}

lemma card_node_space : card (NodeSpace T η) = 2 ^ T * 2 ^ η := by
  simp
lemma card_labeled_node : card (PureShimura2 T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma depends_on_one_coord_inl2 {ι B : Type} {f : (ι → F) → F} (h : DependsOnOneCoord f) : DependsOnOneCoord fun y : ι ⊕ B → F => f fun i => y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y => e _⟩
private lemma dependsOnOneCoord_inr {ι B : Type} (b : B) : DependsOnOneCoord fun y : ι ⊕ B → F => y (.inr b) := ⟨.inr b, id, fun _ => rfl⟩
private lemma depends_on_one_coord_const2 {ι : Type} [Nonempty ι] (a : F) : DependsOnOneCoord fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

namespace GeometricPoint2
variable (G : GeometricPoint2 T η) {m : (ι → F) → NodeSpace T η → BinaryVector η}
lemma shifted_name_one_coord (hm : ∀ i t, DependsOnOneCoord (m · i t)) (s i t) : DependsOnOneCoord fun x => G.shiftedName s (m x) i t :=
  (hm i t).map (· + G.extractSide s i.1 t)
lemma mid_one_coord [Nonempty ι] (hm : ∀ i t, DependsOnOneCoord (m · i t)) (i t) : DependsOnOneCoord fun x => G.mid (m x) i t := by
  simp only [mid_apply]
  exact DependsOnOneCoord.dite2 (fun _ => hm i (G.φ t)) fun _ => ⟨Classical.arbitrary ι, fun _ => i.1 t, fun _ => rfl⟩

def twoLayerNames (col : (NodeSpace T η → BinaryVector T) → NodeSpace T η → BinaryVector η) (s : Bool) : NodeSpace T η → BinaryVector η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma exists_two_layer_names (hc : BucketColoringClaim) (CodeBit : Type) [Fintype CodeBit] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (NodeSpace T η → Bool ⊕ CodeBit → F) → Bool → NodeSpace T η → BinaryVector η, (∀ c, hasOppositePairs c → G.withinBounds c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → NodeSpace T η → Bool ⊕ CodeBit → F) (o : (ι → F) → Bool → PureShimura2 T η → Option (Bool × Fin η) → F),
      (∀ j t, DependsOnOneCoord (c · j t)) → (∀ s p t, DependsOnOneCoord (o · s p t)) →
      hasSizeBound (10 ^ 16 * (2 ^ T * 2 ^ η) * (card CodeBit + T) ^ 5) fun x => indicator2 (o x = G.boxRowCode2 (c x) (m (c x)) ∧ hasOppositePairs (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := exists_coloring_of_claim hc (NodeSpace T η) CodeBit (Fin T) (σ := 2 * T) (η := η)
    (by rw [card_node_space, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have hColorSpec : ∀ c, hasOppositePairs c → G.withinBounds c (G.twoLayerNames (col c)) := by
    intro c hWitness
    have h0 : EncodesPermutation c Prod.fst (col c Prod.fst) :=
      (hcol c _ hWitness).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
    refine ⟨fun s i a => ?_, fun s => ?_⟩ <;> cases s
    · exact (hcol c _ hWitness).1 i a
    · exact (hcol c _ hWitness).1 i a
    · exact h0
    · exact (hcol c _ hWitness).2 _ (G.mid_names_distinct h0)
  refine ⟨fun c => G.twoLayerNames (col c), hColorSpec, ?_⟩
  intro ι c o hExistsIndex hIndexCondition
  have : Nonempty ι := let ⟨i, _⟩ := hExistsIndex 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × NodeSpace T η × Fin η → F := fun x b =>
    b.1.elim (lead (c x) (G.shiftedName true (G.twoLayerNames (col (c x)) true)) b.2.1 b.2.2) fun s => G.twoLayerNames (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, DependsOnOneCoord fun y : ι ⊕ (Option Bool × NodeSpace T η × Fin η) → F => c (fun i => y (.inl i)) j t :=
    fun j t => depends_on_one_coord_inl2 (hExistsIndex j t)
  have hm : ∀ s i t, DependsOnOneCoord fun y : ι ⊕ (Option Bool × NodeSpace T η × Fin η) → F => y (.inr (some s, i, t)) :=
    fun s i t => dependsOnOneCoord_inr _
  have hsrc : ∀ s j t, DependsOnOneCoord fun y : ι ⊕ (Option Bool × NodeSpace T η × Fin η) → F =>
      G.stagePosition (fun s i t => y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact depends_on_one_coord_const2 _
    · exact G.mid_one_coord (m := fun (y : ι ⊕ (Option Bool × NodeSpace T η × Fin η) → F) i t => y (.inr (some false, i, t))) (hm false) j t
  have hDependsOneCoord : ∀ s i t, DependsOnOneCoord fun y : ι ⊕ (Option Bool × NodeSpace T η × Fin η) → F =>
      G.shiftedName s (fun i t => y (.inr (some s, i, t))) i t :=
    fun s => G.shifted_name_one_coord (m := fun (y : ι ⊕ (Option Bool × NodeSpace T η × Fin η) → F) i t => y (.inr (some s, i, t))) (hm s) s
  have H1 := indicator_forall (ι := (ι ⊕ (Option Bool × NodeSpace T η × Fin η))) (J := Bool) fun s => hpc (ι ⊕ (Option Bool × NodeSpace T η × Fin η)) (fun y => c fun i => y (.inl i))
    (fun y => G.stagePosition (fun s i t => y (.inr (some s, i, t))) s) (fun y i t => y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := auxSpace_isLeadOutput_bound (ι := (ι ⊕ (Option Bool × NodeSpace T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card CodeBit + T))
    (c := fun y => c fun i => y (.inl i)) (component2 := fun y => G.shiftedName true fun i t => y (.inr (some true, i, t)))
    (w := fun y i t => y (.inr (none, i, t))) hc' (hDependsOneCoord true) (fun i t => dependsOnOneCoord_inr _)
    (by rw [card_node_space]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have hSumIndexEstimate := indicator_forall (ι := (ι ⊕ (Option Bool × NodeSpace T η × Fin η))) (J := Bool) fun s => auxSpace_isScatteredOutput_bound (ι := (ι ⊕ (Option Bool × NodeSpace T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card CodeBit + T)) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y => G.boxCoord (c fun i => y (.inl i)) (fun s i t => y (.inr (some s, i, t))) s)
    (val := fun y i => selectVectorBit (cond s (G.shiftedName false (fun i t => y (.inr (some false, i, t))) i) i.2)
      fun t => y (.inr (none, i, t)))
    packNameTriple (out := fun y => o (fun i => y (.inl i)) s) (fun i => hc' i _)
    (fun i => dependsOnOneCoord_packNameTriple (hsrc s i) (hc' i _) (hDependsOneCoord s i))
    (fun i r => dependsOnOneCoord_selectName (fun t => by cases s; exacts [depends_on_one_coord_const2 _, hDependsOneCoord false i t]) (fun t => dependsOnOneCoord_inr _) r)
    (fun p t => depends_on_one_coord_inl2 (hIndexCondition s p t)) (le_of_eq (by rw [card_node_space, card_labeled_node]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := elim_unique_witness (q := fun x => o x = G.boxRowCode2 (c x) (G.twoLayerNames (col (c x))) ∧ hasOppositePairs (c x)) (H1.conj2 (H2.conj2 hSumIndexEstimate)) f ?_
  · refine H.mono ?_ fun _ => rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card CodeBit + T + 2 * T + 1 ≤ 4 * (card CodeBit + T) := by omega
    have h5 : (card CodeBit + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card CodeBit + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card CodeBit + T) ^ 3 ≤ (card CodeBit + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card CodeBit + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card CodeBit + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have hScaledFiveBound := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at hScaledFiveBound a3 a1 ⊢
    generalize (card CodeBit + T + 2 * T + 1) ^ 5 = Z at hScaledFiveBound ⊢
    generalize (card CodeBit + T) ^ 5 = X at hScaledFiveBound a3 a1 ⊢
    generalize (card CodeBit + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, hLogD, hRemainingCondition⟩
    obtain ⟨hw, hWitness⟩ := isLeadOutput_iff.1 hLogD
    have e0 : (fun i t => b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t => b (some true, i, t)) = col (c x) (G.mid fun i t => b (some false, i, t)) := hcs true
    have ht : (fun i t => b (some true, i, t)) = G.twoLayerNames (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.twoLayerNames (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t => b (none, i, t)) = lead (c x) (G.shiftedName true (G.twoLayerNames (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.shiftedName true (G.twoLayerNames (col (c x)) true)) i t :=
      fun i t => congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ => ?_, funext fun s => ?_, hWitness⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := hRemainingCondition s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (isScatteredOutput_iff packNameTriple_injective fun i j a a' e => (hColorSpec _ hWitness).eq_of_active_box_coord_eq2 s i j a a' e).1 hs
  · rintro ⟨rfl, ho, hWitness⟩
    refine ⟨fun s => by cases s <;> rfl, isLeadOutput_iff.2 ⟨rfl, hWitness⟩, fun s => ?_⟩
    refine (isScatteredOutput_iff packNameTriple_injective fun i j a a' e => (hColorSpec _ hWitness).eq_of_active_box_coord_eq2 s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
