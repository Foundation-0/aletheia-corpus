module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Arithmetic

@[expose] public section

namespace AbcFoundations.Diagonal.Euler
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def PP (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → WeightRing, IsTableFreeNet s Φ ∧ ∀ x, P x → Φ x = ind (q x)

lemma PP.of (h : IsTableFreeNet s fun x => ind (p x)) (e : ∀ x, P x → (p x ↔ q x)) : PP P s q :=
  ⟨_, h, fun x hx => ind_congr (e x hx)⟩

lemma PP.mono (h : PP P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : PP P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, isPlainNet_mono h1 hs, fun x hx => (h2 x (hP x hx)).trans (ind_congr (e x hx))⟩

lemma PP.and (h : PP P s p) (h' : PP (fun x => P x ∧ p x) s' q) : PP P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, k1, k2⟩ := h'
  refine ⟨_, h1.mul k1, fun x hx => ?_⟩
  rw [h2 x hx, ind_and]
  by_cases hp : p x
  · rw [k2 x ⟨hx, hp⟩]
  · simp [hp]

lemma PP.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : PP (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : PP P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, isPlainNet_sum h1, fun x hx => ?_⟩
  rw [← Diagonal.NetAux.sum_ind (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma plainNet_truth_value_bit (h : IsTableFreeNet s fun x => ind (P x)) {o : (ι → F) → F} (ho : Lit o) :
    IsTableFreeNet (10 * s + 2) fun x => ind (o x = ind (P x)) := by
  have v : Lit fun z : ι ⊕ Unit → F => z (.inr ()) := .var _
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((IsPlainNet.val (ho.ren Sum.inl) v v fun a b _ =>
    if a = 1 then ind (b = 1) else if b = 1 then -1 else 1).mul (ite_plainNet _ _ _ _ v (plainNet_rename h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases f01 (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma fn_le {g : (ι → F) → κ → F} (h : Fn s g) (hs : s ≤ s') : Fn s' g := isPlainNet_mono h hs

lemma PP.total [Fintype κ] {g : (ι → F) → κ → F} (hP : IsTableFreeNet s fun x => ind (P x))
    (h : PP (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    Fn (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : Lit fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .var _
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((plainNet_truth_value_bit (plainNet_rename hP fun i => Sum.inl (Sum.inl i)) v).mul
    (plainNet_ite v (plainNet_rename h1 Sum.inl) (isPlainNet_eq (fun k => Lit.var (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_ind']
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X Kt Kv : Type}

def IsPartnerMap (T : X → Kt → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace IsPartnerMap
variable {T : X → Kt → F} {r : X → F} {φ : X → X} (h : IsPartnerMap T r φ)
include h
lemma invol (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma ne (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma same {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.invol y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.invol]
end IsPartnerMap

lemma promiseTest_fetch_partner [Fintype X] [Fintype Kt] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → Kt → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, Lit (T · z k)) (hr : ∀ z, Lit (r · z))
    (hv : ∀ z k, Lit (v · z k)) (ho : ∀ z k, Lit (o · z k)) (φ : (ι → F) → X → X) :
    PP (fun x => IsPartnerMap (T x) (r x) (φ x)) (2000 * card X * (card Kt + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine PP.of (isPlainNet_mono (consistencyPlainNet_holds ι (X × Bool) (Option Kt) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [hv _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : Kt → F),
      ((fun k : Option Kt => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.same e.1 e.2]
  · rw [H, e, h.invol]
  · rw [H, e]
  · rw [h.same e.1 e.2]

end
end AbcFoundations.Diagonal.Euler
