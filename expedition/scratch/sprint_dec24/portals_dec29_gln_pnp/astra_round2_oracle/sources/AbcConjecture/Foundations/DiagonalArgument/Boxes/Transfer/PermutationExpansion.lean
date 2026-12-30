module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.ProductOverPairsKey
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange
public import AbcConjecture.Foundations.DiagonalArgument.Expansion

@[expose] public section

namespace AbcFoundations.Diagonal.Transfer
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : UseSizes}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (SwapAuxiliaryIndex (Bool ⊕ R) w ⊕ Bool × L → F) → WeightRing} {c : J → Option (Bool × Fin τ) → F}

structure Host (D i : ℕ) (p : UseSizes) (γ : ℝ) (A : Bool → (SwapAuxiliaryIndex (Bool ⊕ R) w ⊕ Bool × L → F) → WeightRing) : Prop where
  mask : OnMask A
  light : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → hv a ≤ 1
  tri : ∀ y : Bool × Bool × L → F, Tri D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, ind (StOf a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, Cut (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * hv a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def cnt {T : Type} (y : (J × NodeSlot (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma state_of {a : Bool ⊕ R → F} (h : hv a ≤ 1) : ∃ t, ∀ t', StOf a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : hv a = 2 := by simp [hv, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases f01 (a (.inl false)) with h0 | h0 <;> rcases f01 (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [StOf, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [StOf, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [StOf, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma Host.exp (h : Host D i p γ A) : Exp D i p 1 0
    (fun y : Bool × Bool × L → F => ind (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : SwapAuxiliaryIndex (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (Exp.one h.tri).congr (fun _ => rfl) fun y n => ?_
  simp only [sum_sum_pi (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → WeightRing) (I : UseState → WeightRing),
      ∑ t, I t * ∑ a, ind (StOf a t) * S a = ∑ a, (∑ t, I t * ind (StOf a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (ind ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := state_of (h.light _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (ind (_ = t)), sum_ind']
  simp only [(ht t).2 rfl _, ind_eq_one]

lemma exp_comp {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → WeightRing} {f' : X → B → WeightRing} {n : X → B → Bool → ℕ}
    (h : Exp D i p u m f f' n) (r : X' → X) :
    Exp D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma exp_pt (h : Host D i p γ A) (C : Cy π) (r : J × Bool) : Exp D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      ind (∀ b k, X (cond b (C.mate r) r) (false, k) = X (cond (!b) (C.mate r) r) (true, k)))
    (fun X μ => C.pt A X r μ) fun _ μ b => if C.mate r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.mate r = r
  · refine ((Exp.const (m := 0) (f := fun X : J × Bool → Bool × L → F => ind (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (IsSignOrZero.ind _).ep) fun _ => nrm_ind_le _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [Cy.pt, n, ← mul_sum, ind_and]
  · refine (exp_comp h.exp fun X q => X (cond q.1 (C.mate r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [Cy.pt, n, ite_false, Ne, not_false_eq_true, true_and]

lemma all_pairs (C : Cy π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.Rep) b k, X (cond b (C.mate r) r) (false, k) = X (cond (!b) (C.mate r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.mate p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.rep_cases p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.mate_mate] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.mate_mate] using h (C.mate r)]

lemma cnt_sl (hk : card J ≤ 2 ^ k) (C : Cy π) (m : J × Bool → SwapAuxiliaryIndex (Bool ⊕ R) w → F) (b) :
    cnt (C.sl e₁ e₂ e₃ c m) b = #{p : J × Bool | C.ro p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [Cy.sl, slots_act e₁ e₂ e₃ hk, slots_role e₁ e₂ e₃ hk, ind_eq_one, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.involution_ne_of_ro t])

lemma cnt_rep (hk : card J ≤ 2 ^ k) (C : Cy π) (μ : C.Rep → SwapAuxiliaryIndex (Bool ⊕ R) w → F) (b) :
    cnt (C.sl e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.Rep, if C.mate r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [cnt_sl e₁ e₂ e₃ hk, card_filter, sum_pair C.pairing]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_mate, C.rep_val]
  by_cases n : C.mate r = r
  · simp [n, r.2]
  · have := (C.ro_involution_iff_not_ro (mt (C.mate_eq _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [Cy.mate, this]

theorem perm_exp (hk : card J ≤ 2 ^ k) (h : Host D i p γ A) (hc : EncodesPermutation c π) :
    Exp D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => ind (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => net e₁ e₂ e₃ A c x y * PairCheckIndicator y) fun _ y => cnt y := by
  obtain ⟨C⟩ := nonempty_cycleInvolutionData π
  refine (((Exp.prod fun r : C.Rep => exp_pt h C r).under (m' := card J * card L) (fun _ _ => 1) io
    (fun _ _ => IsSignOrZero.one.ep) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_ind, all_pairs, two_rounds C]
  · simp only [key_sum e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (cnt_rep e₁ e₂ e₃ hk C _)]

theorem perm_flags (hk : card J ≤ 2 ^ k) (h : OnMask A) (hc : EncodesPermutation c π) {x y}
    (n : net e₁ e₂ e₃ A c x y * PairCheckIndicator y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * cnt y b := by
  obtain ⟨C⟩ := nonempty_cycleInvolutionData π
  obtain ⟨m, hm, rfl⟩ := key_supp e₁ e₂ e₃ hk h hc C n
  rw [cnt_sl e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.mate _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, Cy.sl, slots_act e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := ind_ne (left_ne_zero_of_mul_eq_one hr)
  rw [ind_pos ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.ro r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.mate r, ⟨(C.ro_involution_iff_not_ro ne).2 t, by rw [← hm]; exact hr⟩, C.mate_mate r⟩

theorem perm_roles (hk : card J ≤ 2 ^ k) (h : OnMask A) (hc : EncodesPermutation c π) : ∃ ρ : J → Bool → F, ∀ x y,
    net e₁ e₂ e₃ A c x y * PairCheckIndicator y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := nonempty_cycleInvolutionData π
  refine ⟨fun j s => ind (C.ro s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := key_supp e₁ e₂ e₃ hk h hc C n
  exact slots_role e₁ e₂ e₃ hk C ..

end
end AbcFoundations.Diagonal.Transfer
