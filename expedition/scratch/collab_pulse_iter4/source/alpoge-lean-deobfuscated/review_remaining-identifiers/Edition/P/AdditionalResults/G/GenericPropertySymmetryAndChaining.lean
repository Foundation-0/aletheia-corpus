/- Reading edition
Shows generic properties of point pairs are symmetric and combine conjunctively, builds a
four-copy variety whose generic points are independent, and chains relations to bound
heights along iterates.
-/

import P.AdditionalResults.A.ApproximateOrbitTranscendenceDegreeDescent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D BoundContext.exists_common_evaluation_bases Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra Qbar Ω] {ξ η : Fin N → Ω} {P P' : PairRel N} {k k' : ℕ} {S : Set (BinaryPolynomial2 N)}
def GenericallyHolds (ξ η : Fin N → Ω) (k : ℕ) (P : PairRel N) : Prop := ∃ q : BinaryPolynomial2 N, q.totalDegree ≤ k ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧
  ∀ a b, defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → P a b
theorem GenericallyHolds.mono (h : GenericallyHolds ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k ≤ k') : GenericallyHolds ξ η k' P' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1, fun a b i n => m a b (h.2.2 a b i n)⟩
theorem GenericallyHolds.conj_add5 (h : GenericallyHolds ξ η k P) (h' : GenericallyHolds ξ η k' P') : GenericallyHolds ξ η (k + k') fun a b => P a b ∧ P' a b := by
  obtain ⟨q, a, b, c⟩ := h
  obtain ⟨q', a', b', c'⟩ := h'
  refine ⟨q * q', (totalDegree_mul _ _).trans (add_le_add a a'), (map_mul _ _ _).trans_ne (mul_ne_zero b b'),
    fun x y i n => ?_⟩
  rw [map_mul] at n
  exact ⟨c x y i (left_ne_zero_of_mul n), c' x y i (right_ne_zero_of_mul n)⟩
theorem aeval_rename_swap2 (x y : Fin N → Ω) (q : BinaryPolynomial2 N) : aeval (Sum.elim x y) (rename Sum.swap q) = aeval (Sum.elim y x) q := by
  rw [aeval_rename, Sum.elim_swap]
theorem ideal_le_swap {Ω' : Type} [Field Ω'] [Algebra Qbar Ω'] {a b : Fin N → Ω'}
    (h : defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b)) : defectIdeal Qbar (Sum.elim η ξ) ≤ defectIdeal Qbar (Sum.elim b a) :=
  fun q hq => (aeval_rename_swap2 a b q).symm.trans (h ((aeval_rename_swap2 ξ η q).trans hq))
theorem GenericallyHolds.swap (h : GenericallyHolds ξ η k P) : GenericallyHolds η ξ k fun a b => P b a :=
  let ⟨q, a, b, c⟩ := h
  ⟨rename Sum.swap q, (totalDegree_rename_le _ _).trans a, (aeval_rename_swap2 _ _ q).trans_ne b,
    fun x y i n => c y x (ideal_le_swap i) ((aeval_rename_swap2 x y q).symm.trans_ne n)⟩
theorem denseSpecializations.swap (h : denseSpecializations ξ η k P) : denseSpecializations η ξ k fun a b => P b a := fun q d n =>
  let ⟨a, b, p, i, r⟩ := h (rename Sum.swap q) ((totalDegree_rename_le _ _).trans d) ((aeval_rename_swap2 _ _ q).trans_ne n)
  ⟨b, a, p, ideal_le_swap i, (aeval_rename_swap2 a b q).symm.trans_ne r⟩
theorem generic_of_nonvanishing_poly {B : hMulBound6 N} (h : aeval η B ≠ 0) (d : B.totalDegree ≤ k) : GenericallyHolds ξ η k fun _ b => eval b B ≠ 0 :=
  ⟨rename Sum.inr B, (totalDegree_rename_le _ _).trans d, (aeval_rename _ _ _).trans_ne h,
    fun a b _ n => (eval_rename Sum.inr (Sum.elim a b) B).symm.trans_ne n⟩
theorem Top.swap (t : Top S (Sum.elim ξ η)) : Top (rename Sum.swap '' S) (Sum.elim η ξ) :=
  ⟨by rintro _ ⟨q, hq, rfl⟩; exact (aeval_rename_swap2 _ _ q).trans (t.1 q hq), fun Ω' _ _ _ z o l => by
    have := t.2 Ω' (z ∘ Sum.swap) (fun q hq => (aeval_rename _ _ _).symm.trans (o _ ⟨q, hq, rfl⟩))
      (Sum.elim_swap (f := η) (g := ξ) ▸ defectIdeal_comp_le l Sum.swap)
    rwa [growthRate, Sum.swap_rightInverse.surjective.range_comp z, growthRate, Sum.elim_range, union_comm, ← Sum.elim_range] at this⟩
theorem range_subset_range_sumElim_left (x y : Fin N → Ω) : range x ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inl (Sum.elim x y)
theorem range_subset_range_sumElim_right (x y : Fin N → Ω) : range y ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inr (Sum.elim x y)
theorem TranscendenceDegreeBound.top2 (h : TranscendenceDegreeBound S N) (i : AlgIndependent ξ) (o : On2 S (Sum.elim ξ η)) : Top S (Sum.elim ξ η) :=
  h.top i o ((algIndep_iff_card_le_rank.1 i).trans (rank_le_of_range_subset_closure ((range_subset_range_sumElim_left ξ η).trans (subset_closure2 _))))
theorem TranscendenceDegreeBound.eq [IsAlgClosed Ω] (h : TranscendenceDegreeBound S N) (i : AlgIndependent ξ) (j : AlgIndependent η) (o : On2 S (Sum.elim ξ η)) :
    valClosure (range η) = valClosure (range ξ) :=
  (closure_subset_closure_of_subset ((range_subset_range_sumElim_right ξ η).trans (range_subset_closure_of_rank_le i (range_subset_range_sumElim_left ξ η) (h Ω ξ η i o)))).antisymm
    (closure_subset_closure_of_subset ((range_subset_range_sumElim_left ξ η).trans (range_subset_closure_of_rank_le j (range_subset_range_sumElim_right ξ η) (h Ω ξ η i o))))
def prob (i j : Fin 4) : Fin N ⊕ Fin N → Fin 4 × Fin N := Sum.elim (Prod.mk i) (Prod.mk j)
theorem aeval_rename_pairMap (z : Fin 4 × Fin N → Ω) (i j) (q : BinaryPolynomial2 N) :
    aeval z (rename (prob i j) q) = aeval (Sum.elim (z ∘ Prod.mk i) (z ∘ Prod.mk j)) q := by
  rw [aeval_rename, prob, Sum.comp_elim]
def fourFoldSystem (S : Set (BinaryPolynomial2 N)) : Set (MvPolynomial (Fin 4 × Fin N) Qbar) :=
  rename (prob 0 1) '' S ∪ (rename (prob 2 1) '' S ∪ rename (prob 2 3) '' S)
theorem on_fourfold_iff {z : Fin 4 × Fin N → Ω} : On2 (fourFoldSystem S) z ↔ On2 S (Sum.elim (z ∘ Prod.mk 0) (z ∘ Prod.mk 1)) ∧
    On2 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 1)) ∧ On2 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 3)) := by
  simp only [On2, fourFoldSystem, mem_union, or_imp, forall_and, forall_mem_image, aeval_rename_pairMap]
theorem fourfold_degree_bound {T : ℕ} (d : filtrationScore S T) : filtrationScore (fourFoldSystem S) T := by
  rintro _ (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩) <;> exact (totalDegree_rename_le _ _).trans (d q h)
theorem range_subset_closure [IsAlgClosed Ω] (h : TranscendenceDegreeBound S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, AlgIndependent (z ∘ Prod.mk s)) (o : On2 (fourFoldSystem S) z) (t : Fin 4) :
    range z ⊆ valClosure (range (z ∘ Prod.mk t)) := by
  obtain ⟨a, b, c⟩ := on_fourfold_iff.1 o
  have a := h.eq (i 0) (i 1) a
  have b := h.eq (i 2) (i 1) b
  have c := h.eq (i 2) (i 3) c
  have e : ∀ s, valClosure (range (z ∘ Prod.mk s)) = valClosure (range (z ∘ Prod.mk 1)) := fun s => by
    fin_cases s
    exacts [a.symm, rfl, b.symm, c.trans b.symm]
  rintro _ ⟨⟨s, l⟩, rfl⟩
  rw [e t, ← e s]
  exact subset_closure2 _ ⟨l, rfl⟩
theorem top_fourfold (h : TranscendenceDegreeBound S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, AlgIndependent (z ∘ Prod.mk s)) (o : On2 (fourFoldSystem S) z) : Top (fourFoldSystem S) z :=
  ⟨o, fun _ _ _ _ z' o' l => (rank_le_of_range_subset_closure (range_subset_closure h (fun s => algIndep_of_ideal_le l _ (i s)) o' 0)).trans ((rank_le_card2 _).trans
    ((by simpa using algIndep_iff_card_le_rank.1 (i 0) : _ ≤ growthRate Qbar (z ∘ Prod.mk 0)).trans
      (rank_le_of_range_subset_closure ((range_comp_subset_range _ _).trans (subset_closure2 _)))))⟩
def quadrupleCoords (x y x' y' : Fin N → Ω) (p : Fin 4 × Fin N) : Ω := ![x, y, x', y'] p.1 p.2
theorem algIndep_fourfold_slice {x y x' y' : Fin N → Ω} (a : AlgIndependent x) (b : AlgIndependent y) (c : AlgIndependent x') (d : AlgIndependent y') (s) : AlgIndependent (quadrupleCoords x y x' y' ∘ Prod.mk s) := by
  fin_cases s
  exacts [a, b, c, d]
theorem ideal_le_of_algIndep {ι : Type} {z : ι → Ω} (h : AlgIndependent z) (a : ι → Qbar) : defectIdeal Qbar z ≤ defectIdeal Qbar a := fun q hq => by
  rw [algebraicIndependent_iff.1 h q hq]; exact zero_mem _
theorem ne_zero_of_aeval_ne_zero {ι : Type} {z : ι → Ω} {q : MvPolynomial ι Qbar} (h : aeval z q ≠ 0) : q ≠ 0 := fun e => h (by simp [e])
theorem denseSpecializations_compose (int : GenericIntegralityTransfer) (N : ℕ) : ∃ c : ℕ, ∀ (T K k : ℕ) (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω]
    (x y x' y' : Fin N → Ω) (A : (Fin N → Qbar) → Prop) (P₁ P₂ P₃ : PairRel N), 2 ≤ T → filtrationScore S T → K + K + K + k ≤ T → TranscendenceDegreeBound S N →
    AlgIndependent x → AlgIndependent y → AlgIndependent x' → AlgIndependent y' → On2 S (Sum.elim x y) → On2 S (Sum.elim x' y) → On2 S (Sum.elim x' y') → GenericallyHolds x y K P₁ →
    GenericallyHolds x' y K P₂ → GenericallyHolds x' y' K P₃ → (∀ ρ : hMulBound6 N, ρ ≠ 0 → ρ.totalDegree ≤ T ^ c → ∃ a, A a ∧ eval a ρ ≠ 0) →
      denseSpecializations x y' k fun a b' => A a ∧ ∃ b a', P₁ a b ∧ P₂ a' b ∧ P₃ a' b' := (int (Fin 4 × Fin N) (Fin N)).imp
  fun c int T K k S Ω _ _ _ x y x' y' A P₁ P₂ P₃ h d l hv hOneLeITwo hAlphaAddThreeLe hOneLeSecond hScaledSecondLe hOneLeIOne hThreeLeTwoPow hOneLeCo ⟨q₁, a1, hScaledLe, c1⟩ ⟨q₂, a2, hTagCapacity, c2⟩
      ⟨q₃, a3, first_index_card_le_two_pow_T, finiteness_branch_of_auxiliary_results⟩ gen q hMulLeftLe first_construction_cost_le_size => by
  have o : On2 (fourFoldSystem S) (quadrupleCoords x y x' y') := on_fourfold_iff.2 ⟨hOneLeIOne, hThreeLeTwoPow, hOneLeCo⟩
  have i := algIndep_fourfold_slice hOneLeITwo hAlphaAddThreeLe hOneLeSecond hScaledSecondLe
  have hDegRename := fun s t (q : BinaryPolynomial2 N) => totalDegree_rename_le (prob s t) q
  obtain ⟨ρ, r1, r2, hRho⟩ := int T _ Ω _ (Prod.mk 0)
    (rename (prob 0 1) q₁ * rename (prob 2 1) q₂ * rename (prob 2 3) q₃ * rename (prob 0 3) q) h (fourfold_degree_bound d) (top_fourfold hv i o) (range_subset_closure hv i o 0)
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((hDegRename _ _ _).trans a1) ((hDegRename _ _ _).trans a2))) ((hDegRename _ _ _).trans a3))) ((hDegRename _ _ _).trans hMulLeftLe))).trans l)
    (by simp only [map_mul, aeval_rename_pairMap]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hScaledLe hTagCapacity) first_index_card_le_two_pow_T) first_construction_cost_le_size)
  obtain ⟨a, ha, n⟩ := gen ρ (ne_zero_of_aeval_ne_zero r2) r1
  obtain ⟨O, r, P, m, rfl⟩ := exists_valuation_specialization3 (ideal_le_of_algIndep hOneLeITwo a)
  obtain ⟨hMem, hEvalNe⟩ := hRho O r P m n
  change aeval _ _ ≠ 0 at hEvalNe
  simp only [map_mul, aeval_rename_pairMap, mul_ne_zero_iff] at hEvalNe
  have j := fun s t => P.ideal_le_reduction_pair (ξ := quadrupleCoords x y x' y' ∘ Prod.mk s) (η := quadrupleCoords x y x' y' ∘ Prod.mk t) (fun _ => hMem _) fun _ => hMem _
  exact ⟨_, r ∘ y', ⟨ha, r ∘ y, r ∘ x', c1 _ _ (j 0 1) hEvalNe.1.1.1, c2 _ _ (j 2 1) hEvalNe.1.1.2, finiteness_branch_of_auxiliary_results _ _ (j 2 3) hEvalNe.1.2⟩, j 0 3, hEvalNe.2⟩
theorem iterate_height_bound_of_cover (hDoubleCover : HeightTransfer5) (N : ℕ) : ∃ c : ℕ, ∀ (S : Set (BinaryPolynomial2 N)) (f f' : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N) (L W i ρ : ℕ) (U h₀ : ℝ) (Ω : Type)
    [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω), HeightGrowthHyp f L W U → HeightGrowthHyp f' L W U → (iterComp f' 0 i).d = (iterComp f 0 i).d → i ≤ L → 1 ≤ ρ →
    ρ * c ≤ i → 0 ≤ h₀ → filtrationScore S (W ^ ρ) → Top S (Sum.elim ξ η) → AlgIndependent ξ → range η ⊆ valClosure (range ξ) →
    denseSpecializations ξ η (W ^ (2 * i * c)) (fun a b => withinBounds f 0 i a ∧ withinBounds f' 0 i b ∧ projLogHeight (shiftedOrbit f 0 a i) ≤ U ∧ ∀ l, logHeightOne (shiftedOrbit f' 0 b i l) ≤ h₀) →
      GenericallyHolds ξ η (W ^ (2 * i * c + 3 * i + 2)) fun a b => withinBounds f 0 i a ∧ withinBounds f' 0 i b ∧
        ∀ l, logHeightOne (shiftedOrbit f' 0 b i l) ≤ (1 + 1 / (W ^ ρ : ℕ)) * h₀ + W ^ (ρ * c) * (U + projLogHeight (shiftedOrbit f 0 a i)) :=
  (hDoubleCover N).imp fun c hDoubleCover S f f' L W i ρ U h₀ Ω _ _ ξ η s s' e l r1 r2 h0 d t i' al g => by
  have h := s.two
  have l' : 0 + i ≤ L := by omega
  have d' := pow_le_pow_of_mul_le2 h (s.composite_degree_bounds l').2 (b := c) le_rfl
  obtain ⟨o, o'⟩ := g.withinBounds_of_dense fun _ _ p => ⟨p.1, p.2.1⟩
  refine (((generic_of_nonvanishing_poly (defined_iff_chainDen_ne_zero.1 o) (s.chainDen_totalDegree_le l')).swap.conj_add5 (generic_of_nonvanishing_poly (defined_iff_chainDen_ne_zero.1 o') (s'.chainDen_totalDegree_le l'))).conj_add5
    (hDoubleCover S _ _ Ω ξ η (W ^ ρ) U h₀ (two_le_pow_of_one_le h r1) ((pow_le_pow_of_mul_le2 h le_rfl r2).trans (s.composite_degree_bounds l').1) e s.one h0 d t i'
      (fun l => mem_closure_iff_is_algebraic_adjoin.1 (al ⟨l, rfl⟩)) (g.mono (fun a b p => ⟨s.admissibleSubspaceSequence_of_withinBounds l' p.1, s'.admissibleSubspaceSequence_of_withinBounds l' p.2.1, by
        rw [p.1.iterComp.2, p.2.1.iterComp.2]; exact p.2.2⟩) d'))).mono (fun a b ⟨⟨p, p'⟩, q⟩ => ?_)
    (add_le_pow_of_lt h (add_le_pow_of_lt h le_rfl le_rfl (c := 3 * i + 1) (by omega)) d' (by omega))
  have p := defined_iff_chainDen_ne_zero.2 p
  have p' := defined_iff_chainDen_ne_zero.2 p'
  have := q (s.admissibleSubspaceSequence_of_withinBounds l' p) (s'.admissibleSubspaceSequence_of_withinBounds l' p')
  rw [p.iterComp.2, p'.iterComp.2, ← Nat.cast_pow, ← pow_mul, Nat.cast_pow W (ρ * c)] at this
  exact ⟨p, p', this⟩
section
variable {α : Type} (T : α → α → Prop)
def reachWithin (n : ℕ) : α → α → Prop := Nat.rec Eq (fun _ R a c => a = c ∨ ∃ b, T a b ∧ R b c) n
variable {T}
theorem reachWithin.up {n : ℕ} : ∀ {a b}, reachWithin T n a b → reachWithin T (n + 1) a b ∧ ∀ c, T b c → reachWithin T (n + 1) a c := by
  induction n with
  | zero => rintro a _ rfl; exact ⟨.inl rfl, fun c h => .inr ⟨c, h, rfl⟩⟩
  | succ n ih =>
    rintro a b (rfl | ⟨d, h, k⟩)
    · exact ⟨.inl rfl, fun c h => .inr ⟨c, h, .inl rfl⟩⟩
    · exact ⟨.inr ⟨d, h, (ih k).1⟩, fun c l => .inr ⟨d, h, (ih k).2 c l⟩⟩
theorem exists_stepRel_stabilize {a : α} {n : ℕ} (h : {c | reachWithin T n a c}.encard ≤ n) : ∃ m < n, ∀ c, Relation.ReflTransGen T a c → reachWithin T m a c := by
  by_contra! H
  have : ∀ m ≤ n, ((m + 1 : ℕ) : ℕ∞) ≤ {c | reachWithin T m a c}.encard := fun m => by
    induction m with
    | zero => exact fun _ => one_le_encard_iff_nonempty.2 ⟨a, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, p, q⟩ : ∃ c, reachWithin T (m + 1) a c ∧ ¬ reachWithin T m a c := by
        by_contra! K
        obtain ⟨c, p, q⟩ := H m hm
        refine q ?_
        clear q
        induction p with
        | refl => exact K a (.inl rfl)
        | tail _ t i => exact K _ (i.up.2 _ t)
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans ((encard_insert_of_notMem q).ge.trans
        (encard_le_encard (insert_subset p fun _ k => (reachWithin.up k).1)))
  have := (this n le_rfl).trans h
  norm_cast at this; omega
end

end SupplementaryConditions.K
