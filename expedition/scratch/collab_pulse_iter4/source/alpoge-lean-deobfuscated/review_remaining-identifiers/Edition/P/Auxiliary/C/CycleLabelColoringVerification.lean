/- Reading edition
Defines cycle labels for a permutation through a chosen solution of a labeling step
relation, derives a two-coloring flipped by two fixed-point-free involutions, and bounds
the size of verifying that coloring.
-/

module
public import P.Auxiliary.C.ConditionalSizeAndFlagPairings
public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LocalFactors
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {ι X CodeBit AuxIndex5 : Type} [Fintype X]

def finiteIndex (z : X) : ℕ := Fintype.equivFin X z
lemma finiteIndex_injective : (finiteIndex : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma finiteIndex_lt_card (z : X) : finiteIndex z < card X :=
  (Fintype.equivFin X z).isLt

def cycleLabels (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, CycleLabelStep (finiteIndex y) (a (ρ y)) (a y)

lemma cycleLabels_spec (ρ : Equiv.Perm X) : (∀ y i, cycleLabels ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, CycleLabelStep (finiteIndex y) (b (ρ y)) (b y)) ↔ b = cycleLabels ρ) ∧
    ∀ y z, cycleLabels ρ y 0 = cycleLabels ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := exists_cycle_labels_and_involutions ρ⁻¹ finiteIndex finiteIndex_injective finiteIndex_lt_card
  have key : ∀ b : X → Fin 3 → ℕ, (∀ y, CycleLabelStep (finiteIndex y) (b (ρ y)) (b y)) ↔ b = a := by
    intro b
    rw [← hiff b]
    constructor
    · intro h y; simpa using h (ρ⁻¹ y)
    · intro h y; simpa using h (ρ y)
  have hl : cycleLabels ρ = a := (key _).1 (Classical.epsilon_spec (p := fun a => ∀ y, CycleLabelStep (finiteIndex y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)
  subst hl
  have hL := (key (cycleLabels ρ)).2 rfl
  have stepwise_shift_realizable : ∀ n y, cycleLabels ρ y 1 = n → ∃ s, ρ.SameCycle y s ∧ cycleLabels ρ s 1 = 0 ∧ cycleLabels ρ s 0 = cycleLabels ρ y 0 := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := hL y
      by_cases e : cycleLabels ρ y 0 = finiteIndex y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := stepwise_shift_realizable _ y rfl
  obtain ⟨t, ht, hTAtOne, hTAtZero⟩ := stepwise_shift_realizable _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, hTAtZero, h]) (by rw [hs1, hTAtOne])
  exact hs.trans ht.symm

omit [Fintype X] in
lemma iterate_comp_ne_first_involution {μ σ : X → X} (hμ : μ.Involutive) (hMuNoFixed : ∀ z, μ z ≠ z) (hSigmaNoFixed : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => hMuNoFixed z h.symm
  | one => exact fun z h => hSigmaNoFixed z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    simp only [Function.comp_apply] at h
    have h' := congrArg σ (hμ.injective h)
    rw [hσ] at h'
    exact ih (μ (σ z)) (by rw [h', hμ])

def cycleColor (μ σ : X → X) (z : X) : F := indicator2 (cycleLabels (μ ∘ σ) z 0 < cycleLabels (μ ∘ σ) (μ z) 0)

lemma color_flips_under_both_involutions {μ σ : X → X} (hμ : μ.Involutive) (hMuNoFixed : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (hSigmaNoFixed : ∀ z, σ z ≠ z)
    (z : X) : cycleColor μ σ (μ z) = cycleColor μ σ z + 1 ∧ cycleColor μ σ (σ z) = cycleColor μ σ z + 1 := by
  let ρ : Equiv.Perm X := (hσ.toPerm σ).trans (hμ.toPerm μ)
  obtain ⟨-, hiff, hCycleSpec⟩ := cycleLabels_spec ρ
  have hL := (hiff (cycleLabels ρ)).2 rfl
  change (∀ y, CycleLabelStep (finiteIndex y) (cycleLabels (μ ∘ σ) (μ (σ y))) (cycleLabels (μ ∘ σ) y)) at hL
  have inv : ∀ y, cycleLabels (μ ∘ σ) (μ (σ y)) 0 = cycleLabels (μ ∘ σ) y 0 := fun y => (hL y).1.symm
  have hCycleLabelsNe : cycleLabels (μ ∘ σ) z 0 ≠ cycleLabels (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨k, -, hk⟩ := (hCycleSpec z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact iterate_comp_ne_first_involution hμ hMuNoFixed hSigmaNoFixed hσ k z hk
  have e1 : cycleLabels (μ ∘ σ) (σ z) 0 = cycleLabels (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hσ]
  have e2 := inv z
  simp only [cycleColor, hμ z, e1, e2]
  rcases lt_or_gt_of_ne hCycleLabelsNe with h | h
  · rw [bool_indicator_of_true h, bool_indicator_of_false (lt_asymm h)]; exact ⟨by decide, by decide⟩
  · rw [bool_indicator_of_false (lt_asymm h), bool_indicator_of_true h]; exact ⟨by decide, by decide⟩

private lemma label_step_with_flag_size_bound {κ : Type} [Nonempty κ] {w e : ℕ} (he : e < 2 ^ w) {a b : (κ → F) → Fin 3 → Fin w → F}
    {c : (κ → F) → F} (ha : ∀ j t, DependsOnOneCoord (a · j t)) (hb : ∀ j t, DependsOnOneCoord (b · j t)) (hc : DependsOnOneCoord c) :
    hasPlainSizeBound (311 * w + 52) fun y => indicator2 ((c y = 1 ↔ binaryEncode (a y 0) < e) ∧ binaryEncode (a y 0) = binaryEncode (b y 0) ∧
      ((c y = 1 → binaryEncode (a y 1) = binaryEncode (b y 1) + 1 ∧ binaryEncode (b y 2) = binaryEncode (a y 2) + 1) ∧
        (¬ c y = 1 → binaryEncode (a y 0) = e ∧ binaryEncode (a y 1) = 0 ∧ binaryEncode (b y 2) = 0))) := by
  have lc : ∀ r : F, DependsOnOneCoord fun _ : κ → F => r := fun r => ⟨Classical.arbitrary κ, fun _ => r, fun _ => rfl⟩
  have hEncodeDecodeZero : binaryEncode (binaryDecode w 0) = 0 := binaryEncode_binaryDecode (by positivity)
  have hZeroVal : (0 : F).val = 0 := rfl
  have hv1 : (1 : F).val = 1 := rfl
  have hNonzero : ¬ (0 : F) = 1 := by decide
  have add : ∀ (p q : (κ → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, DependsOnOneCoord (p · t)) → (∀ t, DependsOnOneCoord (q · t)) →
      hasPlainSizeBound (6 * w + 1) fun y => indicator2 (binaryEncode (p y) = binaryEncode (q y) + k + r.val) := fun p q k r hk hp hq =>
    congr_fun2 (binary_add_circuit w (a := q) (b := fun _ => binaryDecode w k) (c := p) (ci := fun _ => r) hq (fun t => lc _) hp (lc r))
      fun y => by rw [binaryEncode_binaryDecode hk]
  have cmp := Carry2.binary_lt_with_carry w (a := (a · 0)) (b := fun _ => binaryDecode w e) (ci := fun _ => 0) (co := c) (ha 0)
    (fun t => lc _) (lc 0) hc
  have z := fun t => lc (binaryDecode w 0 t)
  have h3 := indicator_and (add (a · 1) (b · 1) 0 1 (by positivity) (ha 1) (hb 1))
    (add (b · 2) (a · 2) 0 1 (by positivity) (hb 2) (ha 2))
  have h4 := indicator_and (add (a · 0) (fun _ => binaryDecode w 0) e 0 he (ha 0) z)
    (indicator_and (add (a · 1) (fun _ => binaryDecode w 0) 0 0 (by positivity) (ha 1) z)
      (add (b · 2) (fun _ => binaryDecode w 0) 0 0 (by positivity) (hb 2) z))
  have hif := circuit_ite hc h3 h4
  simp only [ite_indicator_eq] at hif
  have h0 := add (a · 0) (b · 0) 0 0 (by positivity) (ha 0) (hb 0)
  refine of_size_le (congr_fun2 (indicator_and cmp (indicator_and h0 hif)) fun y => bool_indicator_congr ?_) (by omega)
  simp only [binaryEncode_binaryDecode he, hEncodeDecodeZero, hZeroVal, hv1, hNonzero, and_false, or_false, Nat.add_zero, Nat.zero_add]

lemma label_step_plain_size_bound [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (hb : ∀ i, DependsOnOneCoord (b · i)) : hasPlainSizeBound (400 * (w + 1)) fun x =>
      indicator2 (CycleLabelStep e (fun i => binaryEncode fun t => b x (i, t)) fun i => binaryEncode fun t => a x (i, t)) := by
  have lit : ∀ {g : (ι → F) → F}, DependsOnOneCoord g → DependsOnOneCoord fun y : ι ⊕ Unit → F => g fun i => y (.inl i) := fun {g} hg => by
    obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have hc : DependsOnOneCoord fun y : ι ⊕ Unit → F => y (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  refine of_size_le (elim_unique_witness (label_step_with_flag_size_bound he (a := fun y j t => a (fun i => y (.inl i)) (j, t))
    (b := fun y j t => b (fun i => y (.inl i)) (j, t)) (fun j t => lit (ha (j, t))) (fun j t => lit (hb (j, t))) hc)
    (fun x _ => indicator2 (binaryEncode (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp only [Fintype.card_unit]; omega)
  have hu : ∀ v : F, u = (fun _ => v) ↔ u () = v := fun v => ⟨fun h => h ▸ rfl, fun h => funext fun _ => h⟩
  simp only [Sum.elim_inl, Sum.elim_inr, CycleLabelStep, hu]
  generalize binaryEncode (fun t => a x (0, t)) = explicitTotalBound
  generalize binaryEncode (fun t => a x (1, t)) = A1
  generalize binaryEncode (fun t => a x (2, t)) = A2
  generalize binaryEncode (fun t => b x (0, t)) = importedConstantZero
  generalize binaryEncode (fun t => b x (1, t)) = hBOne
  generalize binaryEncode (fun t => b x (2, t)) = hMonoParams
  rcases zmod2_eq_zero_or_one (u ()) with h | h <;> by_cases hlt : explicitTotalBound < e <;> simp [h, hlt, indicator2] <;> omega

private lemma witness_constraints_iff_cycle_coloring {w : ℕ} (hX : card X < 2 ^ w) {μ σ : X → X} (hμ : μ.Involutive) (hσ : σ.Involutive)
    (o : X → F) (b : Fin 3 × X × Fin 3 × Fin w → F) :
    (((∀ z, (fun q : Fin 3 × Fin w => b (1, z, q.1, q.2)) = fun q => b (0, μ z, q.1, q.2)) ∧
        ∀ z, (fun q : Fin 3 × Fin w => b (2, z, q.1, q.2)) = fun q => b (1, σ z, q.1, q.2)) ∧
      ∀ j, CycleLabelStep (finiteIndex j) (fun i => binaryEncode fun t => b (2, j, i, t)) (fun i => binaryEncode fun t => b (0, j, i, t)) ∧
        (o j = 1 ↔ (binaryEncode fun t => b (0, j, 0, t)) < (binaryEncode fun t => b (1, j, 0, t)) ∨
          (binaryEncode fun t => b (0, j, 0, t)) = (binaryEncode fun t => b (1, j, 0, t)) ∧ (0 : F) = 1)) ↔
      (b = fun q => binaryDecode w (cycleLabels (μ ∘ σ) (![q.2.1, μ q.2.1, μ (σ q.2.1)] q.1) q.2.2.1) q.2.2.2) ∧
        ∀ z, o z = cycleColor μ σ z := by
  obtain ⟨hlt, hiff, -⟩ := cycleLabels_spec ((hσ.toPerm σ).trans (hμ.toPerm μ))
  change ∀ y i, cycleLabels (μ ∘ σ) y i < card X at hlt
  change ∀ c : X → Fin 3 → ℕ, (∀ y, CycleLabelStep (finiteIndex y) (c (μ (σ y))) (c y)) ↔ c = cycleLabels (μ ∘ σ) at hiff
  have hNonzero : ¬ (0 : F) = 1 := by decide
  have hne' : ¬ (1 : F) = 0 := by decide
  have hEncodeDecodeLabel : ∀ y i, (binaryEncode fun t => binaryDecode w (cycleLabels (μ ∘ σ) y i) t) = cycleLabels (μ ∘ σ) y i :=
    fun y i => binaryEncode_binaryDecode ((hlt y i).trans hX)
  have ho : ∀ z, (o z = 1 ↔ cycleLabels (μ ∘ σ) z 0 < cycleLabels (μ ∘ σ) (μ z) 0) ↔ o z = cycleColor μ σ z := by
    intro z
    unfold cycleColor
    rcases zmod2_eq_zero_or_one (o z) with h | h <;> by_cases c : cycleLabels (μ ∘ σ) z 0 < cycleLabels (μ ∘ σ) (μ z) 0 <;> simp [h, c, indicator2, hNonzero, hne']
  constructor
  · rintro ⟨⟨f1, f2⟩, main_statement_of_inputs3⟩
    have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t => congrFun (f1 z) (i, t)
    have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
      fun z i t => (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
    have hN : (fun z i => binaryEncode fun t => b (0, z, i, t)) = cycleLabels (μ ∘ σ) :=
      (hiff _).1 fun y => by simpa only [e2] using (main_statement_of_inputs3 y).1
    have h0 : ∀ z i, (fun t => b (0, z, i, t)) = binaryDecode w (cycleLabels (μ ∘ σ) z i) :=
      fun z i => eq_binaryDecode_of_encode_eq (congrFun (congrFun hN z) i)
    refine ⟨funext fun ⟨k, z, i, t⟩ => ?_, fun z => (ho z).1 ?_⟩
    · fin_cases k
      · exact congrFun (h0 z i) t
      · exact (e1 z i t).trans (congrFun (h0 _ i) t)
      · exact (e2 z i t).trans (congrFun (h0 _ i) t)
    · have := (main_statement_of_inputs3 z).2
      simp only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, hNonzero, and_false, or_false] at this
      exact this
  · rintro ⟨rfl, ho'⟩
    refine ⟨⟨fun z => rfl, fun z => rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · show CycleLabelStep (finiteIndex j) (fun i => binaryEncode fun t => binaryDecode w (cycleLabels (μ ∘ σ) (μ (σ j)) i) t)
        (fun i => binaryEncode fun t => binaryDecode w (cycleLabels (μ ∘ σ) j i) t)
      simp only [hEncodeDecodeLabel]
      exact (hiff _).2 rfl j
    · show o j = 1 ↔ (binaryEncode fun t => binaryDecode w (cycleLabels (μ ∘ σ) j 0) t) < (binaryEncode fun t => binaryDecode w (cycleLabels (μ ∘ σ) (μ j) 0) t) ∨
        (binaryEncode fun t => binaryDecode w (cycleLabels (μ ∘ σ) j 0) t) = (binaryEncode fun t => binaryDecode w (cycleLabels (μ ∘ σ) (μ j) 0) t) ∧ (0 : F) = 1
      simp only [hEncodeDecodeLabel, hNonzero, and_false, or_false]
      exact (ho j).2 (ho' j)

lemma color_verification_size_bound [Fintype CodeBit] [Fintype AuxIndex5] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → CodeBit → F}
    {S : (ι → F) → X → AuxIndex5 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, DependsOnOneCoord (T · z k)) (hS : ∀ z k, DependsOnOneCoord (S · z k))
    (hr : ∀ z, DependsOnOneCoord (r · z)) (hr' : ∀ z, DependsOnOneCoord (r' · z)) (ho : ∀ z, DependsOnOneCoord (o · z)) (μ σ : (ι → F) → X → X) :
    SubmoduleModel (fun x => SquareMatrix (T x) (r x) (μ x) ∧ SquareMatrix (S x) (r' x) (σ x))
      (20000 * card X * (card CodeBit + card AuxIndex5 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = cycleColor (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with hXe | hXBound2
  · exact SubmoduleModel.mono (SubmoduleModel.of_dist_le2 (indicator_forall (s := 0) (p := fun z x => o x z = cycleColor (μ x) (σ x) z) fun z => isEmptyElim z)
      fun _ _ => Iff.rfl) (by simp) (fun _ _ => trivial) fun _ _ => Iff.rfl
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := Fintype.card_pos (α := X); rw [pow_zero] at hX; omega
    · exact h
  have hB : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, hw⟩)⟩
  have lit : ∀ {g : (ι → F) → F}, DependsOnOneCoord g → DependsOnOneCoord fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => g fun i => y (.inl i) :=
    fun {g} hg => by obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have lb : ∀ q, DependsOnOneCoord fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => y (.inr q) := fun q => ⟨.inr q, id, fun _ => rfl⟩
  have lc : ∀ c : F, DependsOnOneCoord fun _ : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => c :=
    fun c => ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩
  have H1 := paired_values_conditional_size hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => T fun i => y (.inl i)) (r := fun y => r fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (0, z, q.1, q.2))) (o := fun y z q => y (.inr (1, z, q.1, q.2)))
    (fun z k => lit (hT z k)) (fun z => lit (hr z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => μ fun i => y (.inl i)
  have H2 := paired_values_conditional_size hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => S fun i => y (.inl i)) (r := fun y => r' fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (1, z, q.1, q.2))) (o := fun y z q => y (.inr (2, z, q.1, q.2)))
    (fun z k => lit (hS z k)) (fun z => lit (hr' z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => σ fun i => y (.inl i)
  have hCoordFamily := indicator_forall fun z => indicator_and (label_step_plain_size_bound ((finiteIndex_lt_card z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q => y (.inr (0, z, q.1, q.2)))
    (b := fun y q => y (.inr (2, z, q.1, q.2))) (fun _ => lb _) (fun _ => lb _))
    (Carry2.binary_lt_with_carry w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t => y (.inr (0, z, 0, t))) (b := fun y t => y (.inr (1, z, 0, t)))
      (ci := fun _ => 0) (co := fun y => o (fun i => y (.inl i)) z) (fun _ => lb _) (fun _ => lb _) (lc 0) (lit (ho z)))
  have H := SubmoduleModel.conj2 (P := fun y => SquareMatrix (T fun i => y (.inl i)) (r fun i => y (.inl i)) (μ fun i => y (.inl i)) ∧
      SquareMatrix (S fun i => y (.inl i)) (r' fun i => y (.inl i)) (σ fun i => y (.inl i)))
    (SubmoduleModel.conj2 (SubmoduleModel.mono H1 le_rfl (fun _ h => h.1) fun _ _ => Iff.rfl) (SubmoduleModel.mono H2 le_rfl (fun _ h => h.1.2) fun _ _ => Iff.rfl))
    (SubmoduleModel.of_dist_le2 hCoordFamily fun _ _ => Iff.rfl)
  refine SubmoduleModel.mono (SubmoduleModel.elim H (fun x q => binaryDecode w (cycleLabels (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_) ?_ (fun _ h => h) fun _ _ => Iff.rfl
  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact witness_constraints_iff_cycle_coloring hX (fun z => hP.1.pairing_involutive z) (fun z => hP.2.pairing_involutive z) (o x) b
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have key : card X * (414 * w + 401) ≤ card X * (w + 2) ^ 2 * (8000 * w + 12000) := by
      calc card X * (414 * w + 401) ≤ card X * 1 * (8000 * w + 12000) := by rw [mul_one]; gcongr <;> omega
        _ ≤ _ := by gcongr
    nlinarith [key, Nat.zero_le (card X * (w + 2) ^ 2 * card CodeBit), Nat.zero_le (card X * (w + 2) ^ 2 * card AuxIndex5)]

end
end AuxiliaryTheory.SignedSumProduct.LocalFactors
