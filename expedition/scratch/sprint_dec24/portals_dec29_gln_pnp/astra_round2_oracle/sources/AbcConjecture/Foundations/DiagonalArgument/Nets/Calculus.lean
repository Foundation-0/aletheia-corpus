module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Defs
import AbcConjecture.Foundations.DiagonalArgument.Nets.Calculus.Factors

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
variable [V₀ : Val]
lemma ind_and (p q : Prop) : (ind (p ∧ q) : WeightRing) = ind p * ind q := (ind_mul ..).symm
lemma ind_all {J : Type} [Fintype J] (p : J → Prop) : (ind (∀ j, p j) : WeightRing) = ∏ j, ind (p j) := (prod_ind ..).symm
lemma NetAux.sum_ind {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (ind (p b) : WeightRing) = ind q := by
  simp only [h, ind_and]
  rw [sum_eq_single a (fun b _ hb => by simp [ind, hb]) (by simp)]; simp [ind]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → WeightRing}
lemma NetAux.sum_fun_sum {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → WeightRing) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace IsPlainNet
lemma mono (h : IsPlainNet s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : IsPlainNet s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : IsPlainNet s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, Lit fun x => g x i) : IsPlainNet s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).sub fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [Fac.ev_sub]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : Lit f) (hg : Lit g) (hk : Lit k) (p : F → F → F → WeightRing)
    (hp : ∀ a b c, IsSignOrZero (p a b c) := by sg_tac) : IsPlainNet 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [Fac.ev, hq]
lemma tab [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.Has i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, Lit (g · k)) : IsPlainNet 1 fun x => Diagonal.mono i (ψ (g x)) := by
  obtain ⟨t, e, hvar, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [Fac.ev, hvar, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.ValuesSubset V') (H : @IsPlainNet V _ s Φ) : @IsPlainNet V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose rel' r e using fun c => Fac.exists_lift h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), rel', h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : IsTableFreeNet s Φ) : IsPlainNet s Φ := lift' (Val.nil_le V₀) H
lemma one {f g k : (ι → F) → F} (hf : Lit f) (hg : Lit g) (hk : Lit k) (p : F → F → F → Prop) :
    IsPlainNet 1 fun x => ind (p (f x) (g x) (k x)) := val hf hg hk fun a b c => ind (p a b c)
lemma prod' {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → WeightRing} (h : ∀ j, IsPlainNet (s j) (Φ j)) :
    IsPlainNet (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C i1 i3 arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : IsPlainNet s Φ) (h' : IsPlainNet s' Ψ) : IsPlainNet (s + s') fun x => Φ x * Ψ x :=
  (prod' (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma and {p q : (ι → F) → Prop} (h : IsPlainNet s fun x => ind (p x)) (h' : IsPlainNet s' fun x => ind (q x)) :
    IsPlainNet (s + s') fun x => ind (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (ind_and _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, IsPlainNet s fun x => ind (p j x)) :
    IsPlainNet (Fintype.card J * s) fun x => ind (∀ j, p j x) := (prod' h).mono (by simp) fun _ => (ind_all _).symm
lemma sum {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → WeightRing} (h : IsPlainNet s Φ) :
    IsPlainNet (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, NetAux.sum_fun_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : IsPlainNet s fun x => ind (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    IsPlainNet (Fintype.card B + s) fun x => ind (q x) := h.sum.mono le_rfl fun x => NetAux.sum_ind _ (e x)
end IsPlainNet

lemma NetAux.cmp_aux (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, Lit fun x => a x i) →
    (∀ i, Lit fun x => b x i) → Lit ci → Lit co →
    IsPlainNet (5 * n + 1) fun x => ind (co x = 1 ↔ nv (a x) < nv (b x) ∨ nv (a x) = nv (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (IsPlainNet.one ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [binaryValue_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, Lit fun x : ι ⊕ Bool → F => x (.inr t) := fun t => Lit.var _
    refine (((IsPlainNet.one (v false) ((ha 0).ren Sum.inl) ((hb 0).ren Sum.inl) fun e p q => e = p + q).and
      (((IsPlainNet.one (v false) (v true) (hi.ren Sum.inl) fun e c i => e = 0 → c = i).and
        (IsPlainNet.one (v false) (v true) ((hb 0).ren Sum.inl) fun e c q => e = 1 → c = q)).and
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).ren Sum.inl) (fun i => (hb _).ren Sum.inl) (v true) (ho.ren Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, nv c = (c 0).val + 2 * nv fun i => c i.succ := fun c => by
      simp only [binaryValue_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (nv fun i => a x i.succ) = A, (nv fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have k2 : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, k2]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma IsPlainNet.lex [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, Lit fun x => a x i) (hb : ∀ i, Lit fun x => b x i) (ha' : ∀ i, Lit fun x => a' x i)
    (hb' : ∀ i, Lit fun x => b' x i) : IsPlainNet (5 * (n + n') + 3) fun x =>
      ind (nv (a x) * 2 ^ n' + nv (a' x) < nv (b x) * 2 ^ n' + nv (b' x)) := by
  refine (((NetAux.cmp_aux n' (fun i => (ha' i).ren Sum.inl) (fun i => (hb' i).ren Sum.inl) (Lit.const 0)
    (Lit.var (.inr ()))).and (NetAux.cmp_aux n (fun i => (ha i).ren Sum.inl) (fun i => (hb i).ren Sum.inl)
    (Lit.var (.inr ())) (Lit.const 1))).elim (fun x _ => Comp.ind (nv (a' x) < nv (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ nv (a' x) < nv (b' x)) ↔ u () = Comp.ind (nv (a' x) < nv (b' x)) :=
    ⟨fun h => by rw [← h, Comp.ind_eq], fun h => by rw [h]; simp [Comp.ind]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := nv_lt_two_pow (a' x); have := nv_lt_two_pow (b' x)
  rw [h]
  show nv (a x) < nv (b x) ∨ nv (a x) = nv (b x) ∧ nv (a' x) < nv (b' x) ↔ _
  rcases lt_trichotomy (nv (a x)) (nv (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma ind_one (a : F) : ind (a = 1) = a := Comp.ind_eq a
lemma plainNet_iff_exists_sum_prod : IsPlainNet s Φ ↔ ∃ (A Cn : Type) (_ : Fintype A) (_ : Fintype Cn) (arg : Cn → Ar → ι ⊕ A)
    (rel : Cn → Fac), card A ≤ s ∧ card Cn ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma isPlainNet_mono (h : IsPlainNet s Φ) (hs : s ≤ s') : IsPlainNet s' Φ := h.mono hs fun _ => rfl
lemma plainNet_congr (h : IsPlainNet s Φ) (e : ∀ x, Ψ x = Φ x) : IsPlainNet s Ψ := h.mono le_rfl fun x => (e x).symm
lemma plainNet_rename (h : IsPlainNet s Φ) (r : ι → κ) : IsPlainNet s fun x => Φ fun i => x (r i) := h.comp fun _ => Lit.var _
lemma isPlainNet_one_ind {f g k : (ι → F) → F} (hf : Lit f) (hg : Lit g) (hk : Lit k) (p : F → F → F → Prop) :
    IsPlainNet 1 fun x => ind (p (f x) (g x) (k x)) := IsPlainNet.one hf hg hk p
lemma isPlainNet_prod {J : Type} [Fintype J] {Φ : J → (ι → F) → WeightRing} (h : ∀ j, IsPlainNet s (Φ j)) :
    IsPlainNet (Fintype.card J * s) fun x => ∏ j, Φ j x := isPlainNet_mono (IsPlainNet.prod' h) (by simp)
lemma plainNet_and {p q : (ι → F) → Prop} (h : IsPlainNet s fun x => ind (p x)) (h' : IsPlainNet s' fun x => ind (q x)) :
    IsPlainNet (s + s') fun x => ind (p x ∧ q x) := IsPlainNet.and h h'
lemma isPlainNet_forall {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, IsPlainNet s fun x => ind (p j x)) :
    IsPlainNet (Fintype.card J * s) fun x => ind (∀ j, p j x) := IsPlainNet.all h
lemma isPlainNet_sum {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → WeightRing} (h : IsPlainNet s Φ) :
    IsPlainNet (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.sum
lemma plainNet_elim_forced {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : IsPlainNet s fun x => ind (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : IsPlainNet (Fintype.card B + s) fun x => ind (q x) :=
  IsPlainNet.elim h f e

lemma Fn.use [Fintype κ] {g : (ι → F) → κ → F} (h : Fn s g) {Φ : (ι ⊕ κ → F) → WeightRing} (h' : IsPlainNet s' Φ) :
    IsPlainNet (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  plainNet_congr (isPlainNet_sum ((IsPlainNet.lift h).mul h')) fun x => (sum_ind' (g x) fun b => Φ (Sum.elim x b)).symm

def rk {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def pack {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ rk S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma rk_lt (h : S j) : rk S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma rk_inj (h : S i) (h' : S j) (e : rk S i = rk S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → rk S i < rk S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma rk_surj {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ rk S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => rk S j)
    (fun a ha => mem_range.2 (rk_lt (by simpa using ha)))
    (fun a b ha hb => rk_inj (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma pack_rk (h : S j) : pack S v (rk S j) = v j := by
  have : ∃ i, S i ∧ rk S i = rk S j := ⟨j, h, rfl⟩
  rw [pack, dif_pos this, rk_inj this.choose_spec.1 h this.choose_spec.2]
lemma pack_zero {n : ℕ} (h : #{j | S j} ≤ n) : pack S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := rk_lt a; omega
end

end
end AbcFoundations.Diagonal
