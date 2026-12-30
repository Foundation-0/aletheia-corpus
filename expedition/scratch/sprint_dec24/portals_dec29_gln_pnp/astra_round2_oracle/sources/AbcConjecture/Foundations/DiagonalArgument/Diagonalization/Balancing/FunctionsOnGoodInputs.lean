module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.ComputedFunctions
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.States

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.nil

def FnOn {ι κ : Type} (Gd : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → WeightRing, IsTableFreeNet s Φ ∧ ∀ x, Gd x → ∀ b, Φ (Sum.elim x b) = ind (b = g x)

variable {ι κ μ : Type} {Gd : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma Fn.on (h : Fn s a) : FnOn Gd s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma FnOn.le {a' : (ι → F) → κ → F} (h : FnOn Gd s a) (hs : s ≤ s') (e : ∀ x, Gd x → a' x = a x) :
    FnOn Gd s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, isPlainNet_mono h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma FnOn.ext (h : FnOn Gd s a) {Ψ : (κ ⊕ μ → F) → WeightRing} (h' : IsTableFreeNet s' Ψ)
    (e : ∀ x, Gd x → ∀ b, Ψ (Sum.elim (a x) b) = ind (b = g x)) :
    FnOn Gd (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (plainNet_rename h1 (Sum.map id .inl)).mul (plainNet_rename h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, ind_pos rfl, one_mul]
    exact ind_congr (by simp [funext_iff, ← q])
  · rw [ind_neg q, zero_mul, ind_neg fun o => q (by rw [o]; rfl)]

lemma FnOn.extFn (h : FnOn Gd s a) {f : (κ → F) → μ → F} (h' : Fn s' f) (e : ∀ x, Gd x → g x = f (a x)) :
    FnOn Gd (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma FnOn.proj [Fintype κ] [Fintype μ] (h : FnOn Gd s a) (r : μ → κ) :
    FnOn Gd (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, isPlainNet_sum ((plainNet_rename h1 (Sum.map .inl id)).mul (isPlainNet_eq (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .var _) fun _ => .var _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_ind', Sum.elim_inl, Sum.elim_inr]

lemma FnOn.look {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : FnOn Gd s a)
    (kq : (κ → F) → Q → K → F) (kd : (κ → F) → D → K → F) (vd : (κ → F) → D → V → F)
    (lq : ∀ j k, Lit (kq · j k)) (ld : ∀ j k, Lit (kd · j k)) (lv : ∀ j k, Lit (vd · j k))
    {key : Z → K → F} (hkey : key.Injective) (val : (ι → F) → Z → V → F) (zq : (ι → F) → Q → Z)
    (zd : (ι → F) → D → Z) (e1 : ∀ x, Gd x → ∀ j, kq (a x) j = key (zq x j))
    (e2 : ∀ x, Gd x → ∀ j, kd (a x) j = key (zd x j) ∧ vd (a x) j = val x (zd x j))
    (e3 : ∀ x, Gd x → ∀ j, ∃ d, zd x d = zq x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    FnOn Gd (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (zq x p.1) p.2 := by
  refine h.ext (isPlainNet_mono (consistencyPlainNet_holds (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (kq fun i => y (.inl i)) (kd fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (vd fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).ren _, (ld j k).ren _])
    (by rintro (j | j) k; exacts [.var _, (lv j k).ren _])) ?_) fun x hx b => ind_congr ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, hkey.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := e3 x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma FnOn.gate [Fintype μ] (h : FnOn Gd s g) (hG : Fn s' fun x (_ : Unit) => ind (Gd x)) :
    Fn (1 + (s' + (10 * s + 10 * card μ))) fun x k => ind (Gd x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : IsTableFreeNet (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => ind ((fun k => y (.inl (.inr k))) = 0) :=
    isPlainNet_eq (fun _ => .var _) fun _ => .const _
  refine plainNet_congr (isPlainNet_mono (Fn.use (hG.computedFunction_rename (R := ι ⊕ μ) .inl)
    (plainNet_ite (.var (.inr ())) (plainNet_rename h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ind_eq_one]
  by_cases q : Gd fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma Fn.cardLe {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, Lit (act · j))
    (hJ : card J < 2 ^ w) : Fn (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => ind (wt (act x) ≤ n) := by
  have v : ∀ t, Lit fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => Lit.var _
  have hc : ∀ (p : J → Prop) t, nv (vn w (ct p t)) = ct p t := fun p t => nv_vn_of_lt_two_pow ((card_le_univ _).trans_lt hJ)
  have hn : nv (vn w (min n (card J))) = min n (card J) := nv_vn_of_lt_two_pow ((min_le_right ..).trans_lt hJ)
  have hw : ∀ x, wt (act x) ≤ n ↔ ct (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [ct_card_eq_card_filter, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_running_counts (fun j => (ha j).ren fun i => .inl (.inl i)) fun t k => v (t, k))
    (Diagonal.NetAux.cmp_aux w (fun k => v (.last _, k)) (fun k => Lit.const (vn w (min n (card J)) k))
      (Lit.const 1) (Lit.var (.inl (.inr ()))))) (fun x p => vn w (ct (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, eq_ind]
  refine ⟨fun h => ⟨funext fun p => congrFun (binaryValue_injective ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma Fn.good [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {lab : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    Fn (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      ind ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ Splitting.Good σ lab fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let Fb := fun j : Fin k × Bool => {r // lab r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (Fb j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : Fn (∑ j, 20 * (card (Fb j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      ind (wt (fun r : Fb j => x (e r)) ≤ σ) :=
    plainNet_congr (IsPlainNet.prod' fun j => plainNet_rename (Fn.cardLe (w := w) σ (act := fun x (r : Fb j) => x (e r)) (fun _ => .var _)
      (by have := Fintype.card_subtype_le fun r => lab r = some (i₀ + j.1, j.2); simp only [Fb]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_ind, funext_iff]
  have h2 := Fn.cardLe (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(Lit.var _).map fun a => if ∃ r, e r = p then 0 else a, (Lit.var _).map (· + 1)])
    (by simp; omega)
  refine plainNet_congr (isPlainNet_mono (Fn.use (h1.computedFunction_rename (R := ι ⊕ Unit) .inl)
    (plainNet_rename h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => ind_congr ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => ind_congr ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : Fb j => x (e r)) = cnt lab (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt cnt
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have b1 : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have b2 : ∀ p : Prop, (ind p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, b1, b2, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [cnt, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end AbcFoundations.Diagonal
