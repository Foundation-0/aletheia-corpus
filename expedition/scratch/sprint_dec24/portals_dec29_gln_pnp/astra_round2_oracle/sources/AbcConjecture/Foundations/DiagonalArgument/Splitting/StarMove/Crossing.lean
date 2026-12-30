module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.StarMove.Block

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting.Star
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil
variable {𝓦 : WordAlphabet} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma crossingWordCount_le (row s) : crossingWordCount row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [crossingWordCount]

def xS (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < crossingWordCount row (st t.1)
def blockWords {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def xg (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → WeightRing) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : WeightRing :=
  ind ok * ∏ j : Fin z, if j < c then ψ (st j) (blockWords cl j x) else 1
def crossingBlockOp (A : CrossingTable 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : WeightRing :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (crossingWordCount_le ..)))))
  else 1
def crossActive (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def crossLinks {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (crossingCorner row s true) (.inr (false, p)) = w (crossingCorner row s false) (.inl (cl (crossingCorner row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma count_xS_eq_sum_crossingWordCount : nb (xS row c st) = ∑ j : Fin z, if j < c then crossingWordCount row (st j) else 0 := by
  rw [predicateCount_prod]
  refine sum_congr rfl fun j _ => ?_
  have := crossingWordCount_le row (st j)
  split_ifs with h
  · simp [xS, h, predicateCount_eq_card_filter, Fin.card_filter_val_lt, this]
  · simp [xS, h]
lemma sum_lt_ite (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma predicateCount_le_eight_mul (hc : c ≤ z) : nb (xS row c st) ≤ 8 * c := by
  rw [count_xS_eq_sum_crossingWordCount, ← sum_lt_ite hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [crossingWordCount_le .., le_rfl]
lemma count_xS_eq_split_loads (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ nb (xS true c st) + J = 8 * c ∧
    nb (xS false c st) = 3 * c + 5 * J + 5 * nb fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨nb fun j : Fin z => j < c ∧ st j = .inl true,
    (predicateCount_mono fun _ h => h.1).trans (by simp [predicateCount_eq_card_filter, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [count_xS_eq_sum_crossingWordCount]
    simp only [predicateCount_eq_sum_ite, ← sum_lt_ite hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [crossingWordCount, h]

variable (row c st) in
abbrev Pass := Σ j : {j : Fin z // j < c}, Fin (crossingWordCount row (st j))
def slot (t : Pass row c st) : Fin z := .ofNat z (rk (xS row c st) (t.1, t.2.castLE (crossingWordCount_le ..)))
lemma slot_val (hc : 8 * c ≤ z) (t : Pass row c st) :
    slot t = rk (xS row c st) (t.1, t.2.castLE (crossingWordCount_le ..)) ∧ slot t < nb (xS row c st) := by
  have h1 : _ < nb _ := rk_lt (S := xS row c st) (j := (t.1, t.2.castLE (crossingWordCount_le ..))) ⟨t.1.2, t.2.2⟩
  have h2 := predicateCount_le_eight_mul (row := row) (c := c) (st := st) (by omega)
  simp only [slot, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma slot_inj (hc : 8 * c ≤ z) : (slot : Pass row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := rk_inj (S := xS row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((slot_val hc _).1.symm.trans ((congrArg _ H).trans (slot_val hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma slot_range (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : Pass row c st, slot t = p) ↔ p < nb (xS row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (slot_val hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := rk_surj h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((slot_val hc _).1.trans b)⟩⟩

def fill (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : Pass row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend slot θ 0 u.2)
      (if u.2 < c * 4 then x (crossingCorner row (v = 2) false) (cl (crossingCorner row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma fill_inj (hc : 8 * c ≤ z) : (fill cl x : (Pass row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [fill, (slot_inj hc).extend_apply] using congrFun₂ H 0 (true, slot t)
lemma fill_eq_zero_of_not_crossActive (hc : 8 * c ≤ z) (θ : Pass row c st → 𝓦.W) (v u) (h : ¬ crossActive c (nb (xS row c st)) v u) :
    fill cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (slot_range hc p).1 h'⟩]
lemma fill_links (θ : Pass row c st → 𝓦.W) :
    crossLinks row c (nb (xS row c st)) cl fun v => Sum.elim (x v) (fill cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma exists_fill (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (dead : ∀ v u, ¬ crossActive c (nb (xS row c st)) v u → y v u = 0)
    (links : crossLinks row c (nb (xS row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : Pass row c st → 𝓦.W, fill cl x θ = y := by
  refine ⟨fun t => y 0 (true, slot t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [fill]
  by_cases hv : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right hv, dead _ _ fun h => hv h.1]
  rw [ite_eq_left hv]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases hv with rfl | rfl
      exacts [(links.1 false p hp).symm, (links.1 true p hp).symm]
    · exact (dead _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : Pass row c st, slot t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (slot_inj hc).extend_apply]
      rcases hv with rfl | rfl
      exacts [rfl, links.2 _ (slot_val hc t).2]
    · rw [dead v (true, p) fun h => hp ((slot_range hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : CrossingTable 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → WeightRing}
lemma activeBlock_operations_eq_split_sides (hc : 8 * c ≤ z) (θ : Pass row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, crossingBlockOp A row c cl v j (st j) (fun i => rk (xS row c st) (j, i)) (Sum.elim (x v) (fill cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => blockWords cl j x (crossingCorner row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (slot_inj hc).extend_apply θ 0 ⟨j, i⟩
  simp only [crossingBlockOp, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def crossHostOps (A : CrossingTable 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → WeightRing :=
  j.elim (fun _ => ind ok) fun j => crossingBlockOp A row c cl v j (st j) fun i => rk (xS row c st) (j, i)

lemma xg_eq_prod_crossHostOps_mul_ind (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (crossingCorner row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : xg ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, ind (∀ u, ¬ crossActive c (nb (xS row c st)) v u → y v u = 0) *
        ∏ j, crossHostOps A row c cl st ok v j (Sum.elim (x v) (y v))) *
      ind (crossLinks row c (nb (xS row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases hok : ok
  swap; · simp [xg, crossHostOps, hok, Fintype.prod_option]
  have active : ∀ f : Fin z → WeightRing, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [xg, ind_pos hok, one_mul, active, h, ← sum_sigma_pi]
  refine Fintype.sum_of_injective (fill cl x) (fill_inj hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra hne
    exact hy (exists_fill hc (fun v => ind_ne (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) v (mem_univ v)))) (ind_ne (right_ne_zero_of_mul hne)))
  · simp only [ind_pos (fill_links θ), ind_pos (fill_eq_zero_of_not_crossActive hc θ _), one_mul, mul_one, Fintype.prod_option, crossHostOps,
      Option.elim, ind_pos hok, ← activeBlock_operations_eq_split_sides hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← active fun j => ∏ v, crossingBlockOp A row c cl v j (st j)
      (fun i => rk (xS row c st) (j, i)) (Sum.elim (x v) (fill cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [crossingBlockOp, hj]

lemma crossing_isGadget (hA : ∀ s side, 𝓦.At _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (crossingCorner row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    Go' (U := Bool × Fin z) (52 * c + 4) (xg ψ c cl st ok) (crossLinks row c (nb (xS row c st)) cl)
      (crossActive c (nb (xS row c st))) (crossHostOps A row c cl st ok) := by
  have hS := predicateCount_le_eight_mul (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => xg_eq_prod_crossHostOps_mul_ind h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.cst (ind _) (by rw [ind_eq]; split_ifs <;> simp)
    · unfold crossHostOps crossingBlockOp; dsimp only [Option.elim]; split_ifs; exacts [WordAlphabet.comp (hA ..) _, 𝓦.cst _ (.inr rfl)]
  · refine (predicateCount_mono fun _ h => h.2).trans ?_
    generalize nb (xS row c st) = r at *
    rw [predicateCount_prod]; simp [predicateCount_eq_card_filter, Fin.card_filter_val_lt]; omega
  · rw [predicateCount_eq_sum_ite, Fintype.sum_option, ← predicateCount_eq_sum_ite]
    refine add_le_add (by split_ifs <;> simp) ((predicateCount_mono (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [predicateCount_eq_card_filter, Fin.card_filter_val_lt]))

lemma prod_block_parts (κ : Fin z → BlockIndexBit) : ∏ j : Fin z, xb (fun s => ψ s (blockWords cl j x)) (j < c) (κ j) =
    xg ψ c cl (fun j => code (κ j)) (∀ j : Fin z, allowed (j < c) (κ j)) x := by
  simp only [xb, xg, prod_mul_distrib, prod_ind]

end
end AbcFoundations.Diagonal.Splitting.Star
