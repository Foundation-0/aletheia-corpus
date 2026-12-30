module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.RadixSort
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def PlainNetReduction (s a : ℕ) (f : (ι → F) → WeightRing) (g : (κ → F) → WeightRing) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → WeightRing) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ IsTableFreeNet s L ∧
    (∀ x, IsSignOrZero (L x)) ∧ (∀ k, Lit (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def GraphReducesLocally (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → WeightRing) : Prop :=
  PlainNetReduction s a (fun x : ι ⊕ μ → F => ind ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def pair (f : (ι → F) → WeightRing) (g : (κ → F) → WeightRing) (x : ι ⊕ κ → F) : WeightRing :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def batch (Q : Type) [Fintype Q] (f : (ι → F) → WeightRing) (x : Q × ι → F) : WeightRing := ∏ q, f fun i => x (q, i)

lemma literal_comp {f : (κ → F) → F} (hf : Lit f) {r : (ι → F) → κ → F} (hr : ∀ k, Lit (r · k)) :
    Lit fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace PlainNetReduction
variable {f f' : (ι → F) → WeightRing} {g : (κ → F) → WeightRing} {g' : (κ' → F) → WeightRing}

lemma mono (H : PlainNetReduction s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : PlainNetReduction s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, isPlainNet_mono p h1, o⟩

lemma congr (H : PlainNetReduction s a f g) (e : ∀ x, f' x = f x) : PlainNetReduction s a f' g := by rwa [funext e]

lemma of [IsEmpty κ] (H : IsTableFreeNet s f) (hf : ∀ x, IsSignOrZero (f x)) (hg : ∀ y, g y = 1) : PlainNetReduction s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, plainNet_rename H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : PlainNetReduction s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, Lit (ρ · i)) :
    PlainNetReduction s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, Lit fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).ren Sum.inl, .var _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => literal_comp (l k) hl, fun x => e _⟩

lemma target (H : PlainNetReduction s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, Lit (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    PlainNetReduction s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => literal_comp (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : PlainNetReduction s a f g) (H' : PlainNetReduction s' a' f' g') :
    PlainNetReduction (s + s') (a + a') (fun x => f x * f' x) (pair g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', sg', l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (plainNet_rename p (Sum.map id .inl)).mul (plainNet_rename p' (Sum.map id .inr)),
    fun _ => (sg _).mul (sg' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).ren _, (l' k).ren _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [sum_sum_pi]
  simp only [e x, e' x, sum_mul_sum, e1, e2, pair, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma sum [Fintype μ] {f : (ι ⊕ μ → F) → WeightRing} (H : PlainNetReduction s a f g) :
    PlainNetReduction s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    plainNet_rename p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).ren _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [sum_sum_pi]
  simp only [e1, e]

lemma prod (Q : Type) [Fintype Q] (H : PlainNetReduction s a f g) : PlainNetReduction (card Q * s) (card Q * a) (batch Q f) (batch Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, isPlainNet_prod fun q : Q => plainNet_rename p (Sum.map (q, ·) (q, ·)),
    fun _ => IsSignOrZero.prod fun _ => sg _, fun k => (l k.2).ren _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [batch, e, e1, ← prod_mul_distrib, ← sum_pi_prod, ← sum_curry]

lemma cred (T : ℕ) (H : PlainNetReduction s a f g) :
    CRed s 0 a (fun x : Bits T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, HasAdviceCoverNet.loc p, fun _ => IsSignOrZero.prod fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_pi_prod]

lemma comp_const (H : PlainNetReduction s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, Lit (ρ · i)) :
    PlainNetReduction (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : Lit fun x : ι' ⊕ Unit → F => x (.inr ()) := .var _
  have Z : PlainNetReduction 1 0 (fun x : ι' ⊕ Unit → F => ind (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    of (isPlainNet_one_ind v v v fun a _ _ => a = 0) (fun _ => IsSignOrZero.ind _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).sum.target (fun y k => y (.inr k)) (fun _ => .var _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_ind']

lemma assoc {κ'' : Type} {g'' : (κ'' → F) → WeightRing} (H : PlainNetReduction s a f (pair g (pair g' g''))) :
    PlainNetReduction s a f (pair (pair g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .var _) fun _ => (mul_assoc ..).symm

lemma cons {r : ℕ} (H : PlainNetReduction s a f (pair g (batch (Fin r) g))) : PlainNetReduction s a f (batch (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .var _) fun y => by
    simp only [pair, batch, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end PlainNetReduction

lemma GraphReducesLocally.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → WeightRing} {g : (κ → F) → WeightRing} {g' : (κ' → F) → WeightRing}
    (H : GraphReducesLocally s a φ g) (H' : PlainNetReduction s' a' f g') :
    PlainNetReduction (s + s') (card μ + (a + a')) (fun x => f (φ x)) (pair g g') :=
  (PlainNetReduction.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .var _)).sum.congr
    fun x => (sum_ind' (φ x) f).symm

end
end AbcFoundations.Diagonal.RadixSort
