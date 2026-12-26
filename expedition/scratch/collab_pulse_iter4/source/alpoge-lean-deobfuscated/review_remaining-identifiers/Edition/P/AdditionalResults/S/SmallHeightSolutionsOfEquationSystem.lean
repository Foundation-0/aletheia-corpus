/- Reading edition
Shows definable conditions with bounded complexity admit solutions of controlled height
over the algebraic numbers, and applies this to find small-height solutions of the
endomorphism equation system.
-/

import P.AdditionalResults.D.DegreeFormsAndEndomorphismEquationSystem
import P.AdditionalResults.A.AlgebraicHeightsOfDefinableSolutions
import P.AdditionalResults.C.ClosureOfBoundedDefinablePredicates
import P.AdditionalResults.A.AffineWeightedSystemHeightBounds
import P.AdditionalResults.A.AffineHeightArithmeticClosure
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ValuationHeights3.EndomorphismEquations
open MvPolynomial Sum SupplementaryConsequences SupplementaryConsequences.C SupplementaryConsequences.C.Construction16 ArithmeticCore.V.Vojta ArithmeticCore.HeightGrowth
open ArithmeticBackground (Qbar)
open BoundContext (algebraicTupleLogHeight affineHeight_smul3 affineHeight_pow affineHeight_const normalized_log_height_nonneg3)
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree
noncomputable section
variable {γ ι α β σ : Type} [Fintype γ] [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] {g d δ t n : ℕ} {H : ℝ}
theorem one2 {P : FieldPredicate2 (Option γ)} {c : γ → Qbar} (l : card γ ≤ g) (hIsType2 : Definable3 g P) (H1 : 1 ≤ H) (hc : ∀ j, algebraicTupleLogHeight ![1, c j] ≤ H) {a : Qbar}
    (h : P Qbar fun o => o.elim a c) : ∃ b, algebraicTupleLogHeight ![1, b] ≤ (T 6 g : ℕ) * H ∧ P Qbar fun o => o.elim b c := by
  by_cases al : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra Qbar Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap Qbar Ω (c j)) → IsAlgebraic Qbar a
  · obtain ⟨S, -, s1, s2⟩ := first_joint_of_inputs γ g P c H l hIsType2 H1 hc al
    exact ⟨a, s1 _ (s2 _ h), h⟩
  simp only [not_forall] at al
  obtain ⟨Ω, _, _, _, b, p, tr⟩ := al
  obtain ⟨μ, m1, hRhoInv, hMuSpec⟩ := gen hIsType2 c tr
  obtain ⟨m, hmMul⟩ := firstRadius.exists_small_nat_nonroot2 (L := Qbar) hRhoInv (firstRadius.natDegree_linearCombo_le.trans m1.1)
  have u : certificateBound g g + 1 ≤ T 6 g := boostedConfig 5 0 ((le_certificateBound_step (Le.pairSub (j := 0) ((Nat.add_le_add_left (by omega) g).trans
    (exponent_le_slotDegree 0 _)))).add Le.discriminant_estimates_le_bound)
  exact ⟨_, (height_natCast_le m).trans (le_trans (by exact_mod_cast (Nat.succ_le_of_lt m.2).trans u)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) H1)), (hMuSpec Qbar _ hmMul).2 p⟩
theorem exists_bounded_solution_tuple {P : FieldPredicate2 (γ ⊕ ι)} {c : γ → Qbar} (l : card γ + card ι ≤ g) (hIsType2 : Definable3 g P) (H1 : 1 ≤ H) (hc : ∀ j, algebraicTupleLogHeight ![1, c j] ≤ H)
    {x : ι → Qbar} (projectiveNumerator : P Qbar (Sum.elim c x)) : ∃ y, P Qbar (Sum.elim c y) ∧ ∀ i, algebraicTupleLogHeight ![1, y i] ≤ (T 10 g : ℕ) * H := by
  classical
  have H0 := zero_le_one.trans H1
  have b : T 6 (g + g) ^ g ≤ T 10 g := boostedConfig 10 0 ((((Le.pairSub (j := 0) (self_le_T 0 g)).add (.pairSub (self_le_T 0 g))).T 6).pow (.pairSub (self_le_T 0 g)))
  have b1 : 1 ≤ T 6 (g + g) := le_trans (by norm_num) (large_T 6 _)
  generalize hB : T 6 (g + g) = B at b b1
  have hBOne : (1 : ℝ) ≤ B := Nat.one_le_cast.2 b1
  have k : ∀ J : Finset ι, ∃ v u : ι → Qbar, (∀ j, algebraicTupleLogHeight ![1, v j] ≤ B ^ J.card * H) ∧
      P Qbar (Sum.elim c fun j => if j ∈ J then v j else u j) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => (0 : ℕ), x, fun _ => (height_natCast_le 0).trans (by simpa using H1), by simpa using projectiveNumerator⟩
    | insert i J n ih =>
      obtain ⟨v, u, h, s⟩ := ih
      rw [Finset.card_insert_of_notMem n, pow_succ', mul_assoc]
      have t1 : H ≤ B ^ J.card * H := le_mul_of_one_le_left H0 (one_le_pow₀ hBOne)
      generalize (B : ℝ) ^ J.card * H = H' at h t1 ⊢
      obtain ⟨a, a1, w, a2⟩ := one2 (g := g + g) (c := Sum.elim c v) (a := u i) (P := fun Ω _ p => ∃ w : ι → Ω, P Ω (Sum.elim
          (fun j => p (some (inl j))) fun j => if j = i then p none else if j ∈ J then p (some (inr j)) else w j))
        (by rw [Fintype.card_sum]; omega) (coefficientDescent_holds.mono (show g + card ι ≤ g + g by omega) (coefficientDescent_holds.iff (fun Ω _ p => exists_congr fun u =>
          (congrArg (P Ω) (_root_.funext fun j => by
            rcases j with j | j
            · rfl
            · simp only [Function.comp_apply, elim_inr]; split_ifs <;> rfl)).to_iff)
          (coefficientDescent_holds.ex (coefficientDescent_holds.reindex2 (γ' := Option (γ ⊕ ι) ⊕ ι) (Sum.elim (fun j => inl (some (inl j)))
            fun j => if j = i then inl none else if j ∈ J then inl (some (inr j)) else inr j) hIsType2)))) (H1.trans t1)
        (by rintro (j | j); exacts [(hc j).trans t1, h j])
        ⟨u, (congrArg (fun z => P Qbar (Sum.elim c z)) (_root_.funext fun j => by by_cases z : j = i <;> simp [z, n])).mp s⟩
      refine ⟨fun j => if j = i then a else v j, w, fun j => ?_, (congrArg (fun z => P Qbar (Sum.elim c z)) (_root_.funext fun j => ?_)).mp a2⟩
      · beta_reduce
        split_ifs
        exacts [hB ▸ a1, (h j).trans (le_mul_of_one_le_left (H0.trans t1) hBOne)]
      by_cases z : j = i <;> simp [z]
  obtain ⟨v, u, h, s⟩ := k Finset.univ
  refine ⟨v, by simpa using s, fun j => (h j).trans (mul_le_mul_of_nonneg_right ?_ H0)⟩
  exact_mod_cast (Nat.pow_le_pow_right b1 (by rw [Finset.card_univ]; omega)).trans b
theorem exists_scalar_height_le {v : α → Qbar} (h : algebraicTupleLogHeight v ≤ H) : ∃ s : Qbar, s ≠ 0 ∧ ∀ i, algebraicTupleLogHeight ![1, (s • v) i] ≤ H := by
  by_cases z : v = 0
  · exact ⟨1, one_ne_zero, fun i => le_trans (by simpa [z, AffineHeightClosure.S] using AffineHeightClosure.S.topPath (H := H)) ((normalized_log_height_nonneg3 v).trans h)⟩
  obtain ⟨m, m0⟩ := Function.ne_iff.1 z
  refine ⟨(v m)⁻¹, inv_ne_zero m0, fun i => le_trans (le_of_eq (congrArg algebraicTupleLogHeight (_root_.funext fun k => ?_)))
    ((AffineHeightClosure.sub2 ((v m)⁻¹ • v) ![m, i]).trans ((affineHeight_smul3 v (inv_ne_zero m0)).trans_le h))⟩
  fin_cases k
  exacts [(inv_mul_cancel₀ m0).symm, rfl]

variable [DecidableEq ι] [DecidableEq β] (a₀ : α)
def depth4 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ UniformResiduesBelowDepth ι α β δ t → R) : ((β × β) ⊕ (ι × ι)) ⊕ σ × ((ι × α) ⊕ (ι × ι) ⊕ ι) → R :=
  Sum.elim (inverseEquations a₀ (z ∘ inr)) fun p => E a₀ (z ∘ inr) (fun a => z (inl (p.1, inl a))) (fun l => z (inl (p.1, inr (inl l))))
    (fun l => z (inl (p.1, inr (inr l)))) p.2
theorem aeval_symbol_X {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ UniformResiduesBelowDepth ι α β δ t → R) (k) :
    aeval z (depth4 a₀ (X : _ → MvPolynomial _ ℤ) k) = depth4 a₀ z k := by
  rcases k with k | k <;> simp only [depth4, elim_inl, elim_inr, map_inverseEquations, map_equations, Function.comp_def, aeval_X]
theorem card_fin_fun_le_pow_self (h : card ι ≤ n) (hd : d ≤ n) (n0 : 0 < n) : card (Fin d → ι) ≤ n ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right n0 hd)
theorem system_bounded_complexity (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) (k) :
    Bounded2 (4 * (n ^ n + (n + 2) * (n + 2))) (depth4 (σ := σ) (ι := ι) (β := β) (δ := δ) (t := t) a₀ X k) := by
  have i : ∀ (p : Prop) [Decidable p] g, Bounded2 g (if p then 1 else 0 : MvPolynomial (σ × (α ⊕ β ⊕ β) ⊕ UniformResiduesBelowDepth ι α β δ t) ℤ) :=
    fun p _ g => by split_ifs; exacts [bounded_mono184 g.zero_le bounded_one6, busemann_zero_left]
  have u : ∀ a (q : β → σ × (α ⊕ β ⊕ β) ⊕ UniformResiduesBelowDepth ι α β δ t) j, Bounded2 (n + 2) (upperUnit a (X ∘ inr) (fun l => X (q l)) j) := fun a q j =>
    bounded_mono184 (by omega) (bounded_sum_and_prod2 fun l => bounded_mul50 (bounded_X8 _) (bounded_X8 _)).1
  have w : ∀ {d} (c : (Fin d → ι) → σ × (α ⊕ β ⊕ β) ⊕ UniformResiduesBelowDepth ι α β δ t) v, d ≤ n → (∀ j, Bounded2 (n + 2) (v j)) →
      Bounded2 (n ^ n + (n + 2) * (n + 2)) (dyadicScale (fun ω => X (c ω)) v) := fun {d} c v l hWitness =>
    bounded_mono184 (by have := card_fin_fun_le_pow_self h l n0; rw [Fintype.card_fin]; nlinarith) (bounded_sum_and_prod2 fun ω => bounded_mul50 (bounded_X8 _) (bounded_sum_and_prod2 fun k => hWitness _).2).1
  generalize n ^ n = N at w ⊢
  rcases k with (⟨l, l'⟩ | ⟨l, l'⟩) | ⟨s, ⟨l, l'⟩ | ⟨l, l'⟩ | l⟩
  · exact bounded_mono184 (by have := Nat.mul_le_mul h ha; rw [Fintype.card_prod]; nlinarith) (bounded_sub7 (bounded_sum_and_prod2 fun p => bounded_mul50 (bounded_X8 _) (bounded_X8 _)).1 (i _ _))
  · exact bounded_mono184 (by nlinarith) (bounded_sub7 (bounded_sum_and_prod2 fun p => bounded_mul50 (bounded_X8 _) (bounded_X8 _)).1 (i _ _))
  · exact bounded_mono184 (by nlinarith) (bounded_sub7 (bounded_mul50 (bounded_X8 _) (u _ _ _)) (bounded_mul50 (bounded_X8 _) (u _ _ _)))
  · exact bounded_mono184 (by nlinarith) (bounded_sub7 (bounded_mul50 (w _ _ hd (u _ _)) (u _ _ _)) (bounded_mul50 (w _ _ hd (u _ _)) (u _ _ _)))
  · exact bounded_mono184 (by nlinarith) (bounded_sub7 (g := 3 * (N + (n + 2) * (n + 2))) (bounded_mono184 (by nlinarith) (bounded_pow3 (u _ _ _) _))
      (bounded_mono184 (by nlinarith) (bounded_sum_and_prod2 fun j => bounded_mul50 (w _ _ ht (u _ _)) (w _ _ hd (u _ _))).1))
theorem coeffAbsSum2 : 4 * (n ^ n + (n + 2) * (n + 2)) ≤ T 9 n ∧ 4 * ((n + 2) * (n + 2) * (n ^ n + (n + 2))) ≤ T 9 n := by
  have r : ∀ j, Le j (T 0 n) (n + 2) := fun j => .pairSub ((Nat.add_le_add_left (by omega) n).trans (exponent_le_slotDegree 0 _))
  have r' : Le 2 (T 0 n) (n ^ n) := (Le.pairSub (j := 0) (self_le_T 0 n)).pow (.pairSub (self_le_T 0 n))
  exact ⟨boostedConfig 4 0 ((Le.discriminant_estimates_le_bound (j := 3) (a := 4)).mul (r'.add ((r 1).mul (r 1)))),
    boostedConfig 5 0 ((Le.discriminant_estimates_le_bound (j := 4) (a := 4)).mul (((r 2).mul (r 2)).mul (r'.add (r 2))))⟩
theorem routing_lower_bound (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) :
    card (σ × (α ⊕ β ⊕ β)) + card (UniformResiduesBelowDepth ι α β δ t) ≤ T 9 n := by
  refine le_trans ?_ coeffAbsSum2.2
  have a := card_fin_fun_le_pow_self h hd n0
  have b := card_fin_fun_le_pow_self h ht n0
  simp only [Fintype.card_prod, Fintype.card_sum]
  generalize n ^ n = N at a b ⊢
  calc _ ≤ n * (n + (n + n)) + (n * (n * n) + (n * (n * n) + (n * n + (n * N + n * (n * N))))) := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem system_isDefinable (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) :
    Definable3 (T 9 n) fun Ω _ (z : σ × (α ⊕ β ⊕ β) ⊕ UniformResiduesBelowDepth ι α β δ t → Ω) => ∀ k, depth4 a₀ z k = 0 := by
  classical
  refine coefficientDescent_holds.iff (fun Ω _ z => ?_) (definable_zeroLocus (R := Finset.univ.image (depth4 a₀ X)) fun r m => ?_)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, aeval_symbol_X]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact bounded_mono184 coeffAbsSum2.1 (system_bounded_complexity a₀ h ha hb hd ht n0 k)
theorem symbol_vanishes_iff {R : Type} [CommRing R] (p : σ → α → R) (q q' : σ → β → R) (y : UniformResiduesBelowDepth ι α β δ t → R) :
    (∀ k, depth4 a₀ (Sum.elim (fun k => Sum.elim (p k.1) (Sum.elim (q k.1) (q' k.1)) k.2) y) k = 0) ↔
      (∀ k, inverseEquations a₀ y k = 0) ∧ ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0 := Sum.forall.trans (and_congr .rfl Prod.forall)
theorem boundedHeightSubfield (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) (H1 : 1 ≤ H)
    {p : σ → α → Qbar} {q q' : σ → β → Qbar} (hp : ∀ s, algebraicTupleLogHeight (p s) ≤ H) (hq : ∀ s, algebraicTupleLogHeight (q s) ≤ H) (hq' : ∀ s, algebraicTupleLogHeight (q' s) ≤ H)
    {y : UniformResiduesBelowDepth ι α β δ t → Qbar} (e0 : ∀ k, inverseEquations a₀ y k = 0) (e : ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) : ∃ y : UniformResiduesBelowDepth ι α β δ t → Qbar,
      (∀ k, inverseEquations a₀ y k = 0) ∧ (∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) ∧ ∀ i, algebraicTupleLogHeight ![1, y i] ≤ (T 20 n : ℕ) * H := by
  choose a a0 a1 using fun s => exists_scalar_height_le (hp s)
  choose b base_specialization b1 using fun s => exists_scalar_height_le (hq s)
  choose c c0 c1 using fun s => exists_scalar_height_le (hq' s)
  have w := symbol_vanishes_iff (ι := ι) (δ := δ) (t := t) a₀ (fun s => a s • p s) (fun s => b s • q s) fun s => c s • q' s
  obtain ⟨z, hTrace, hTopGram⟩ := exists_bounded_solution_tuple (routing_lower_bound h ha hb hd ht hs n0) (system_isDefinable a₀ h ha hb hd ht n0) H1
    (by rintro ⟨s, i | i | i⟩; exacts [a1 s i, b1 s i, c1 s i]) ((w y).2 ⟨e0, fun s k => equations_zero_of_smul a₀ y (e s k) _ _ _⟩)
  refine ⟨z, ((w z).1 hTrace).1, fun s k => ?_, fun i => (hTopGram i).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (T_comp_le (j := 10) (k := 9) le_rfl)) (zero_le_one.trans H1))⟩
  have := equations_zero_of_smul a₀ z (((w z).1 hTrace).2 s k) (a s)⁻¹ (b s)⁻¹ (c s)⁻¹
  rwa [inv_smul_smul₀ (a0 s), inv_smul_smul₀ (base_specialization s), inv_smul_smul₀ (c0 s)] at this

theorem affineHeight_prod_fin_le (u : ι → Qbar) : algebraicTupleLogHeight (fun ω : Fin d → ι => ∏ k, u (ω k)) ≤ d * algebraicTupleLogHeight u := by
  induction d with
  | zero => simpa using (affineHeight_const (ι := Fin 0 → ι) 1).le
  | succ d ih =>
    have := PolynomialHeightBounds.ht.mul (u ∘ fun ω : Fin (d + 1) → ι => ω 0) ((fun ω : Fin d → ι => ∏ k, u (ω k)) ∘ Fin.tail)
    have a := AffineHeightClosure.sub2 u fun ω : Fin (d + 1) → ι => ω 0
    have b := AffineHeightClosure.sub2 (fun ω : Fin d → ι => ∏ k, u (ω k)) (Fin.tail : (Fin (d + 1) → ι) → _)
    simp only [Fin.prod_univ_succ]
    push_cast
    exact this.trans (by linarith)
theorem mul_algebraicTupleLogHeight_le_of_pow_eq_sum {y : UniformResiduesBelowDepth ι α β δ t → Qbar} {m : ℕ} (hy : ∀ i, algebraicTupleLogHeight ![1, y i] ≤ m * H) {u v : ι → Qbar}
    (h : ∀ i, u i ^ (t + δ) = ∑ j, dyadicPairEntry y u i j * v j) :
    δ * algebraicTupleLogHeight u ≤ card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * (m * H) + algebraicTupleLogHeight v := by
  have a := PolynomialHeightBounds.ht.lin (fun p => y (inr (inr (inr (inr p))))) ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd * v ∘ Prod.fst)
  have b := PolynomialHeightBounds.ht.mul ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd) (v ∘ Prod.fst)
  have c := AffineHeightClosure.sub2 (fun ω : Fin t → ι => ∏ k, u (ω k)) (Prod.snd : ι × _ → _)
  have e := AffineHeightClosure.sub2 v (Prod.fst : ι × (Fin t → ι) → _)
  have f := affineHeight_prod_fin_le (d := t) u
  have k := AffineHeightClosure.mul_vec_eq_of_cm_fixed_torsion (x := fun p => y (inr (inr (inr (inr p))))) fun p => hy _
  have l := affineHeight_pow u (t + δ)
  simp only [h, dyadicPairEntry, dyadicScale, Finset.sum_mul, mul_assoc] at l
  simp only [Fintype.sum_prod_type, Pi.mul_apply, Function.comp_apply, l] at a
  push_cast at a
  linarith
theorem relfinrank_bounds_of_orbit_card {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, 2 * a n ≤ C + a (n + 1)) {m : ℕ} (l : m < n) (e : a n ≤ a m) : a 0 ≤ C := by_contra fun z => by
  have : ∀ n, C < a n := fun n => by
    induction n with
    | zero => exact not_le.1 z
    | succ n ih => linarith [h n]
  exact e.not_gt (strictMono_nat_of_lt_succ (fun n => by linarith [h n, this n]) l)

end
end ValuationHeights3.EndomorphismEquations
