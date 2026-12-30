module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.PairConditions

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J Kt Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype Kt] [Fintype Kv] {s s' : ℕ}
def sg (u f : F) : WeightRing := if u = 1 then ind (f = 1) else if f = 1 then -1 else 1
lemma flip2 {α : Type} {P : α → Prop} {f : α → α} {W : α → WeightRing} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * ind (P a) + W (f a) * ind (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma sum_w {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → WeightRing} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * ind (p b) = ind q := by
  simp only [h, ← ind_mul, mul_left_comm (W _), sum_ind', w, one_mul]
lemma pairCheck_eq_sum_signed_consistency {k : ℕ} (hJ : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → WeightRing)
    (r : J × ((Unit ⊕ Kt) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    IsPlainNet (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, IsSignOrZero (L x)) ∧ ∀ x : J × ((Bool ⊕ Kt) ⊕ Kv) → F,
      PairCheckIndicator x = ∑ a, L (Sum.elim x a) * Cons fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using hJ)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], isPlainNet_mono (IsPlainNet.mul (isPlainNet_prod fun j => IsPlainNet.val (.var (.inr (j, .inr (false, 0))))
      (.var (.inr (j, .inr (true, 0)))) (.var (.inr (j, .inr (true, 0)))) fun u v _ => sg 0 (u + v)) (isPlainNet_forall fun j => plainNet_and (isPlainNet_forall fun t => isPlainNet_one_ind (.var (.inr (j, .inl t)))
      (.var (.inl (j, .inl (.inl true)))) (.var (.inl (j, .inr t))) fun u a v => u = a * v) (isPlainNet_forall fun t : Bool × _ =>
      isPlainNet_one_ind (.var (.inr (j, .inr t))) (.var (.inl (j, .inl (.inl true)))) (.var (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (IsSignOrZero.prod fun _ => by unfold sg; sg_tac).mul (IsSignOrZero.ind _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, Cons, mul_assoc, ind_mul, PairCheckIndicator, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have ro : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => f01 (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, Mate c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (sum_w (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, sg]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : Mate c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, Mate c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (ro _ _).1 (hμ j o).2; grind))
      · have := mt (ro _ _).1 (hμ i o).2; have := mt (ro _ _).1 (mt (u i j p) (Ne.symm n))
        exact (ro _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : Mate c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, l2, l3⟩ := h1 i r
      rcases l3 j m with rfl | rfl
      · rfl
      have a1 := (l3 _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (l3 (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (ro _ _).1 l2
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [ind_neg fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, i1, i2⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => ind (Mate c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have dd : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (flip2 dd ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, Mate, i1] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) dd).symm
  swap
  · have u : ∀ j, Mate c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [i2 j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨i1, i1, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases f01 (a (i, .inr (false, 0))) with p | p <;>
      rcases f01 (a (i, .inr (true, 0))) with q | q <;> simp [p, q, sg, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, Mate, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact ind_neg fun p => by have := (ro _ _).2 (i2 j p.1); grind
  · simp only [Pi.add_apply, δ, Mate, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma pairCheckIndicator_eq_sum_consistency {k : ℕ} (hJ : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → WeightRing)
    (r : J × ((Unit ⊕ Kt) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    IsPlainNet (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ Kt) ⊕ Kv) → F,
      PairCheckIndicator x = ∑ a, L (Sum.elim x a) * Cons fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := pairCheck_eq_sum_signed_consistency hJ
  ⟨A, i, L, r, h1, h2, h3⟩

lemma isPlainNet_consistency {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    IsPlainNet (1000 * card J * (card Kt + card Kv + 1) * (σ + 1) ^ 2) (Cons (J := J) (Kt := Kt) (Kv := Kv)) :=
  plainNet_congr (consistencyPlainNet_holds _ J Kt Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .var _)
    fun _ _ => .var _) fun x => by simp only [Cons, funext_iff]
variable {N k τ v b : ℕ}
lemma isPlainNet_pairCheckIndicator (hJ : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card Kt + card Kv + 2 * k + 4 ≤ b) :
    IsPlainNet (1002 * (N * b * (k + 1) ^ 2)) (PairCheckIndicator (J := J) (Kt := Kt) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := pairCheckIndicator_eq_sum_consistency (J := J) (Kt := Kt) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul hJ (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum (a2.mul (isPlainNet_mono (s' := 1000 * N * b * (k + 1) ^ 2) (plainNet_rename (isPlainNet_consistency (hJ.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def StableSortGraph {n h : ℕ} (ky : Fin h → Kv) (z : Bool × Fin n × Kv → F) : WeightRing :=
  ind (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => nv fun b => z (false, q, ky b)) p, i))
lemma stableSort_of_pairCheck_signed {n h : ℕ} (ky : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → WeightRing)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, Lit (r · i)) ∧
    IsPlainNet (n * (5 * (h + τ) + 3)) L ∧ (∀ x, IsSignOrZero (L x)) ∧
    ∀ z, StableSortGraph (n := n + 1) ky z = ∑ a, L (Sum.elim z a) * PairCheckIndicator (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (vn τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, isPlainNet_mono (isPlainNet_forall fun p : Fin n => IsPlainNet.lex
    (fun b => .var (.inl (true, p.castSucc, ky b))) (fun b => .var (.inl (true, p.succ, ky b)))
    (fun b => .var (.inr (p.castSucc, b))) fun b => .var (.inr (p.succ, b))) (by simp), fun _ => IsSignOrZero.ind _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .var _ | exact .const _
  have nvv : ∀ p : Fin (n + 1), nv (vn τ p) = p := fun p => nv_vn_of_lt_two_pow (p.2.trans_le hn)
  have vi : ∀ p q : Fin (n + 1), (∀ t, vn τ p t = vn τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← nvv, funext e, nvv]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [StableSortGraph, PairCheckIndicator, ind_mul, Sum.elim_inl, Sum.elim_inr, IsValidPairControl, Mate, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (Diagonal.NetAux.sum_ind (fun y => vn τ (Tuple.sort (fun q => nv fun b => z (false, q, ky b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = vn τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, o1, o2, o3⟩ := h2 (true, p)
      exacts [⟨q, o1, fun p' e => by simpa using o3 (true, p') e⟩, absurd rfl o2]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, nvv, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, nvv] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [vi, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [vi, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [vi, h2]
lemma stableSort_of_pairCheck {n h : ℕ} (ky : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → WeightRing)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, Lit (r · i)) ∧
    IsPlainNet (n * (5 * (h + τ) + 3)) L ∧ ∀ z, StableSortGraph (n := n + 1) ky z = ∑ a, L (Sum.elim z a) * PairCheckIndicator (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := stableSort_of_pairCheck_signed ky hn
  ⟨L, r, h1, h2, h3⟩

end
end AbcFoundations.Diagonal
