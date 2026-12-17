/- Reading edition
Defines bounded graph representations on restricted inputs and derives size bounds for
composition, projection, keyed lookup, masking, and weight tests.
-/

module
public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelectionPart2
public import P.Auxiliary.G.GradedFamiliesAndLocalProductExpansions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.empty2

def HasGraphOn {ι κ : Type} (TaggedIndex : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → LaurentPoly, hasPlainSizeBound s Φ ∧ ∀ x, TaggedIndex x → ∀ b, Φ (Sum.elim x b) = indicator2 (b = g x)

variable {ι κ μ : Type} {TaggedIndex : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma hasGraphSizeBound.on (h : hasGraphSizeBound s a) : HasGraphOn TaggedIndex s a := by
  exact ⟨_, h, fun _ _ _ => rfl⟩

lemma HasGraphOn.le {a' : (ι → F) → κ → F} (h : HasGraphOn TaggedIndex s a) (hs : s ≤ s') (e : ∀ x, TaggedIndex x → a' x = a x) :
    HasGraphOn TaggedIndex s' a' := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨Φ, of_size_le hΦ hs, fun x hx b => by rw [he x hx, e x hx]⟩

lemma HasGraphOn.ext (h : HasGraphOn TaggedIndex s a) {Ψ : (κ ⊕ μ → F) → LaurentPoly} (h' : hasPlainSizeBound s' Ψ)
    (e : ∀ x, TaggedIndex x → ∀ b, Ψ (Sum.elim (a x) b) = indicator2 (b = g x)) :
    HasGraphOn TaggedIndex (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun y => Φ (fun i => y (Sum.map id Sum.inl i)) * Ψ (fun j => y (.inr j)),
    hasSizeBound.mul (reindex_vars hΦ _) (reindex_vars h' _), fun x hx c => ?_⟩
  have h1 : (fun i => Sum.elim x c (Sum.map id Sum.inl i)) = Sum.elim x fun k => c (.inl k) := by
    funext i; cases i <;> rfl
  have hc : c = Sum.elim (fun k => c (.inl k)) fun m => c (.inr m) := (Sum.elim_comp_inl_inr c).symm
  simp only [h1, he x hx]
  by_cases h2 : (fun k => c (.inl k)) = a x
  · rw [bool_indicator_of_true h2, one_mul]
    conv_lhs => rw [show (fun j => Sum.elim x c (Sum.inr j)) = c from rfl, hc, h2, e x hx]
    conv_rhs => rw [hc, h2]
    exact bool_indicator_congr ⟨fun h => by rw [h], fun h => funext fun m => congrFun h (.inr m)⟩
  · rw [bool_indicator_of_false h2, zero_mul, bool_indicator_of_false]
    rintro rfl; exact h2 rfl

lemma HasGraphOn.extend_by_composition (h : HasGraphOn TaggedIndex s a) {f : (κ → F) → μ → F} (h' : hasGraphSizeBound s' f) (e : ∀ x, TaggedIndex x → g x = f (a x)) :
    HasGraphOn TaggedIndex (s + s') fun x => Sum.elim (a x) (g x) := by
  exact h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma HasGraphOn.proj [Fintype κ] [Fintype μ] (h : HasGraphOn TaggedIndex s a) (r : μ → κ) :
    HasGraphOn TaggedIndex (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := sum_aux_vars (B := κ) (hasSizeBound.mul (reindex_vars hΦ (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
    (circuit_indicator_eq (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun z k => z (.inr (r k)))
      (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _)))
  refine ⟨_, H, fun x hx c => ?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (sum_indicator_eq_mul_right (a x) fun b => (indicator2 (c = fun k => b (r k)) : LaurentPoly))
  have h1 : (fun i => Sum.elim (Sum.elim x c) b (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
      Sum.elim x b := by funext i; cases i <;> rfl
  simp only [h1, he x hx b]; rfl

lemma HasGraphOn.extend_by_keyed_lookup {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : HasGraphOn TaggedIndex s a)
    (queryKeys : (κ → F) → Q → K → F) (dataKeys : (κ → F) → D → K → F) (dataVals : (κ → F) → D → V → F)
    (lq : ∀ j k, DependsOnOneCoord (queryKeys · j k)) (ld : ∀ j k, DependsOnOneCoord (dataKeys · j k)) (lv : ∀ j k, DependsOnOneCoord (dataVals · j k))
    {key : Z → K → F} (hKeyInj : key.Injective) (val : (ι → F) → Z → V → F) (queryKey : (ι → F) → Q → Z)
    (dataKey2 : (ι → F) → D → Z) (e1 : ∀ x, TaggedIndex x → ∀ j, queryKeys (a x) j = key (queryKey x j))
    (e2 : ∀ x, TaggedIndex x → ∀ j, dataKeys (a x) j = key (dataKey2 x j) ∧ dataVals (a x) j = val x (dataKey2 x j))
    (hExpEqPow2 : ∀ x, TaggedIndex x → ∀ j, ∃ d, dataKey2 x d = queryKey x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (queryKey x p.1) p.2 := by
  classical
  refine h.ext (Ψ := fun y => indicator2 (∀ j j' : Q ⊕ D,
      Sum.elim (queryKeys fun i => y (.inl i)) (dataKeys fun i => y (.inl i)) j =
        Sum.elim (queryKeys fun i => y (.inl i)) (dataKeys fun i => y (.inl i)) j' →
      Sum.elim (fun (query : Q) v => y (.inr (query, v))) (dataVals fun i => y (.inl i)) j =
        Sum.elim (fun (query : Q) v => y (.inr (query, v))) (dataVals fun i => y (.inl i)) j')) ?_ ?_
  · refine of_size_le (consistency_rule _ (Q ⊕ D) K V σ _ _ (by rw [Fintype.card_sum]; omega) ?_ ?_) ?_
    · rintro (j | j) k
      · exact (lq j k).reindex2 _
      · exact (ld j k).reindex2 _
    · rintro (j | j) k
      · exact DependsOnOneCoord.coord3 _
      · exact (lv j k).reindex2 _
    · rw [Fintype.card_sum]
      calc 1000 * (card Q + card D) * (card K + card V + 1) * (σ + 1) ^ 2
          ≤ q * N * q * q ^ 2 := by gcongr
        _ = N * q ^ 4 := by ring
  · intro x hx b
    have hz : ∀ j : Q ⊕ D, Sum.elim (queryKeys (a x)) (dataKeys (a x)) j = key (Sum.elim (queryKey x) (dataKey2 x) j) := by
      rintro (j | j)
      · exact e1 x hx j
      · exact (e2 x hx j).1
    apply bool_indicator_congr
    simp only [Sum.elim_inl, Sum.elim_inr, hz, hKeyInj.eq_iff]
    constructor
    · intro H
      funext ⟨j, v⟩
      obtain ⟨d, hd⟩ := hExpEqPow2 x hx j
      have := congrFun (H (.inl j) (.inr d) (by simp [hd])) v
      simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx d).2] at this
      rw [this, hd]
    · rintro rfl (j | j) (j' | j') hEq29 <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx _).2] at hEq29 ⊢ <;> rw [hEq29]

lemma HasGraphOn.binomialRowFactor [Fintype μ] (h : HasGraphOn TaggedIndex s g) (hG : hasGraphSizeBound s' fun x (_ : Unit) => indicator2 (TaggedIndex x)) :
    hasGraphSizeBound (1 + (s' + (10 * s + 10 * card μ))) fun x k => indicator2 (TaggedIndex x) * g x k := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := hasGraphSizeBound.use (hG.reindex2 (Sum.inl : ι → ι ⊕ μ))
    (circuit_ite (b := fun z : (ι ⊕ μ) ⊕ Unit → F => z (.inr ())) (DependsOnOneCoord.coord3 _) (reindex_vars hΦ Sum.inl)
      (circuit_indicator_eq (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun _ _ => 0) (fun _ => DependsOnOneCoord.coord3 _)
        (fun _ => DependsOnOneCoord.const _)))
  refine congr_fun2 (of_size_le H (by simp)) fun y => ?_
  have hy : y = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := (Sum.elim_comp_inl_inr y).symm
  by_cases hg : TaggedIndex fun i => y (.inl i)
  · simp only [Sum.elim_inr, Sum.elim_inl, bool_indicator_of_true hg, ↓reduceIte, one_mul]
    conv_rhs => rw [hy]
    rw [he _ hg]
  · simp only [Sum.elim_inr, Sum.elim_inl, bool_indicator_of_false hg, zero_mul]
    rfl

lemma hasGraphSizeBound.weight_le_indicator {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (act · j))
    (hIndexJ : card J < 2 ^ w) : hasGraphSizeBound (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => indicator2 (wt (act x) ≤ n) := by
  have hct : ∀ x t, prefixCount (act x · = 1) t < 2 ^ w := fun x t =>
    (Finset.card_le_univ _).trans_lt (by simpa using hIndexJ)
  have hwt : ∀ x, wt (act x) ≤ card J := fun x => (Finset.card_le_univ _).trans (by simp)
  have H := elim_unique_witness (B := Fin (card J + 1) × Fin w)
    (p := fun z : (ι ⊕ Unit) ⊕ (Fin (card J + 1) × Fin w) → F => (∀ t, binaryEncode (fun i => z (.inr (t, i))) = prefixCount (act (fun i => z (.inl (.inl i))) · = 1) t) ∧
      (z (.inl (.inr ())) = 1 ↔ binaryEncode (fun i => z (.inr (Fin.last _, i))) < binaryEncode (binaryDecode w (min n (card J))) ∨
        binaryEncode (fun i => z (.inr (Fin.last _, i))) = binaryEncode (binaryDecode w (min n (card J))) ∧ (1 : F) = 1))
    (indicator_and (prefix_count_circuit (fun j => (ha j).reindex2 _) fun _ _ => DependsOnOneCoord.coord3 _)
      (Carry2.binary_lt_with_carry w (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.const _) (DependsOnOneCoord.const _) (DependsOnOneCoord.coord3 _)))
    (fun (y : ι ⊕ Unit → F) pairArg => binaryDecode w (prefixCount (act (fun i => y (.inl i)) · = 1) pairArg.1) pairArg.2)
    (q := fun y : ι ⊕ Unit → F => (fun k => y (.inr k)) = fun _ => indicator2 (wt (act fun i => y (.inl i)) ≤ n)) ?_
  · refine of_size_le H ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro y b
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hb : (∀ t, binaryEncode (fun i => b (t, i)) = prefixCount (act (fun i => y (.inl i)) · = 1) t) ↔
        b = fun pairArg => binaryDecode w (prefixCount (act (fun i => y (.inl i)) · = 1) pairArg.1) pairArg.2 := by
      constructor
      · intro H; funext ⟨t, i⟩; rw [← eq_binaryDecode_of_encode_eq (H t)]
      · rintro rfl t; exact binaryEncode_binaryDecode (hct (fun i => y (.inl i)) t)
    rw [← hb]
    refine and_congr_right fun H => ?_
    have hl : binaryEncode (fun i => b (Fin.last _, i)) = wt (act fun i => y (.inl i)) := by
      rw [H, Fin.val_last, prefixCount_card]; unfold wt; convert rfl
    have key : wt (act fun i => y (.inl i)) < min n (card J) ∨ wt (act fun i => y (.inl i)) = min n (card J) ↔
        wt (act fun i => y (.inl i)) ≤ n := by have := hwt (fun i => y (.inl i)); omega
    simp only [hl, binaryEncode_binaryDecode ((min_le_right _ _).trans_lt hIndexJ), and_true, key]
    constructor
    · intro h2; funext u; cases u
      by_cases hp : wt (act fun i => y (.inl i)) ≤ n
      · rw [bool_indicator_of_true hp]; exact h2.mpr hp
      · rw [bool_indicator_of_false hp]
        rcases zmod2_eq_zero_or_one (y (.inr ())) with h0 | h0
        · exact h0
        · exact absurd (h2.mp h0) hp
    · intro h2
      rw [show y (.inr ()) = _ from congrFun h2 (), indicator_eq_one_iff]

lemma hasGraphSizeBound.curve_point_gives_solution [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {component2 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    hasGraphSizeBound (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      indicator2 ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ DecodeBudget.Good σ component2 fun r => x (e r)) := by
  classical
  let stepFibre : Fin k × Bool → Type := fun indexEmbed => {r : R // component2 r = some (i₀ + indexEmbed.1, indexEmbed.2)}
  have hR : ∑ indexEmbed, card (stepFibre indexEmbed) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, hr⟩ ⟨⟨j', b'⟩, r', hr'⟩ (h : r = r')
    subst h
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at hr'
    obtain ⟨h1, rfl⟩ := hr'
    obtain rfl : j = j' := Fin.ext h1
    rfl
  have hCardRLe : card R ≤ card ι := Fintype.card_le_of_embedding e
  have h1 : hasGraphSizeBound (∑ indexEmbed, 20 * (card (stepFibre indexEmbed) + 1) * (w + 1))
      fun x (indexEmbed : Fin k × Bool) => indicator2 (wt (fun r : stepFibre indexEmbed => x (e r.1)) ≤ σ) := by
    refine congr_fun2 (hasSizeBound.prod_sum_size fun indexEmbed => reindex_vars (hasGraphSizeBound.weight_le_indicator (J := stepFibre indexEmbed) σ (act := fun x r => x (e r.1))
      (fun _ => DependsOnOneCoord.coord3 _) ((Fintype.card_subtype_le _).trans_lt (by omega)))
        (Sum.elim Sum.inl fun _ => Sum.inr indexEmbed)) fun y => ?_
    rw [prod_boolIndicator]
    exact bool_indicator_congr ⟨fun h indexEmbed => funext fun _ => congrFun h indexEmbed, fun h => funext fun indexEmbed => congrFun (h indexEmbed) ()⟩
  let act' : (ι ⊕ (Fin k × Bool) → F) → ι ⊕ (Fin k × Bool) → F := fun z =>
    Sum.elim (fun p => if ∃ r, e r = p then 0 else z (.inl p)) fun indexEmbed => 1 + z (.inr indexEmbed)
  have h2 := hasGraphSizeBound.weight_le_indicator 0 (act := act') (w := w) (by
      rintro (p | indexEmbed)
      · exact (DependsOnOneCoord.coord3 (Sum.inl p)).map fun v => if ∃ r, e r = p then 0 else v
      · exact (DependsOnOneCoord.coord3 (Sum.inr indexEmbed)).map (1 + ·))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  have H := hasGraphSizeBound.use (h1.reindex2 (Sum.inl : ι → ι ⊕ Unit)) (reindex_vars h2
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) fun _ => Sum.inl (Sum.inr ())))
  have hWeightEqFibreWeight : ∀ (κ : R → F) (indexEmbed : Fin k × Bool),
      left_independent_input_proof component2 κ (i₀ + indexEmbed.1, indexEmbed.2) = wt (fun r : stepFibre indexEmbed => κ r.1) := by
    intro κ indexEmbed
    unfold left_independent_input_proof wt
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have hWeightNonposIff : ∀ {J : Type} [Fintype J] (a : J → F), wt a ≤ 0 ↔ ∀ j, a j ≠ 1 := by
    intro J _ a; unfold wt; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hOneAddNeOneIff : ∀ P : Prop, ¬ (1 + (indicator2 P : F) = 1) ↔ P := by
    intro P; by_cases hP : P
    · rw [bool_indicator_of_true hP]; simp only [hP, iff_true]; decide
    · rw [bool_indicator_of_false hP]; simp only [hP, iff_false, not_not]; decide
  have key : ∀ x : ι → F, wt (act' (Sum.elim x fun indexEmbed => indicator2 (wt (fun r : stepFibre indexEmbed => x (e r.1)) ≤ σ))) ≤ 0 ↔
      ((∀ p, (¬∃ r, e r = p) → x p = 0) ∧ DecodeBudget.Good σ component2 fun r => x (e r)) := by
    intro x
    rw [hWeightNonposIff, Sum.forall]
    simp only [act', Sum.elim_inl, Sum.elim_inr, hOneAddNeOneIff]
    refine and_congr (forall_congr' fun p => ?_) ?_
    · by_cases hp : ∃ r, e r = p
      · simp [hp]
      · rcases zmod2_eq_zero_or_one (x p) with h | h <;> simp [hp, h]
    · unfold DecodeBudget.Good
      constructor
      · rintro H ⟨m, b⟩
        by_cases hm : i₀ ≤ m ∧ m < i₀ + k
        · obtain ⟨j, rfl⟩ : ∃ j, m = i₀ + j := ⟨m - i₀, by omega⟩
          exact (hWeightEqFibreWeight (fun r => x (e r)) (⟨j, by omega⟩, b)).trans_le (H _)
        · refine le_of_eq_of_le ?_ (Nat.zero_le σ)
          unfold left_independent_input_proof; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨hr, -⟩; exact hm (hl r _ hr)
      · intro H indexEmbed; exact (hWeightEqFibreWeight (fun r => x (e r)) indexEmbed).symm.trans_le (H _)
  refine congr_fun2 (of_size_le H ?_) fun y => ?_
  · have hs : ∑ indexEmbed, 20 * (card (stepFibre indexEmbed) + 1) * (w + 1) = 20 * (∑ indexEmbed, card (stepFibre indexEmbed) + 2 * k) * (w + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
    nlinarith [Nat.mul_le_mul_right (w + 1) (hR.trans hCardRLe), Nat.le_mul_of_pos_right k (Nat.succ_pos w)]
  · apply bool_indicator_congr
    simp only [funext_iff, forall_const, Sum.elim_inr, Sum.elim_inl]
    have hz : (fun i => Sum.elim y (fun indexEmbed => indicator2 ((wt fun r : stepFibre indexEmbed => y (Sum.inl (e r.1))) ≤ σ))
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
        Sum.elim (fun i => y (.inl i)) fun indexEmbed => indicator2 ((wt fun r : stepFibre indexEmbed => y (Sum.inl (e r.1))) ≤ σ) := by
      funext i; cases i <;> rfl
    rw [hz, bool_indicator_congr (key _)]
    exact ⟨fun h => h (), fun h _ => h⟩

end
end AuxiliaryTheory.SignedSumProduct
