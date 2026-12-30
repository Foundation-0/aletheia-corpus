module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Arithmetic
public import AbcConjecture.Foundations.DiagonalArgument.Rewriting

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
attribute [local instance] Val.nil
structure WordOperationMenu (l : ℕ) where
  Kd : Type
  Ar : Kd → Type
  [i1 : Fintype Kd] [i2 : ∀ k, Fintype (Ar k)]
  base : ∀ k, (Ar k → BitWord l) → WeightRing
attribute [instance] WordOperationMenu.i1 WordOperationMenu.i2
def WordOperationMenu.At {l} (𝓜 : WordOperationMenu l) (Λ : Type) (f : (Λ → BitWord l) → WeightRing) : Prop :=
  ∃ (k : 𝓜.Kd) (arg : 𝓜.Ar k → Option Λ) (sh : 𝓜.Ar k → Bits l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def IsDecodedObservable {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ Fn S μ
def Sat {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace Splitting
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def O (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ Fn S μ
lemma O.mono (h : O M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : O M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, isPlainNet_mono c h2⟩
lemma O.map (h : O M S ν) (g : N → α) : O M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma O.comp (h : O M S ν) (r : R → R') : O M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, plainNet_rename c (Sum.map r id)⟩
lemma O.const (n : N) : O 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    plainNet_congr plainNet_one fun _ => by simp [funext_iff]⟩
lemma O.pi [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, O M S (ν i)) :
    O (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, plainNet_congr (isPlainNet_forall fun i => plainNet_rename (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma O.pair {ν' : (R → F) → α} (h : O M S ν) (h' : O M' S' ν') :
    O (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    plainNet_congr (plainNet_and (plainNet_rename c (Sum.map id .inl)) (plainNet_rename c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma O.sum [Fintype ι] (h : O M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    O (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
      ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => vn _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), nv, by simp,
    fun ω => (nv_vn_of_lt_two_pow (hw _ _)).symm, ?_⟩
  have k := Fn.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (plainNet_rename c (Sum.map Sum.inl id))
    (plainNet_forced_numbers (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => nv (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (isPlainNet_forall fun j => plainNet_function_of_literals (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [Lit.const _, Lit.var _]
          · exact Lit.var _)
        fun u => ind (nv (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (pc_total (fun _ _ => Lit.var _) fun _ => Lit.var _))
  refine plainNet_congr (isPlainNet_mono k ?_) fun x => ind_congr ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ nv_vn_of_lt_two_pow (hw _ _), eq_vn_of_nv_eq⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : Ctx (Fin z) z}
lemma szl (h : c ≤ c') : Γ.sz c ≤ Γ.sz c' := sz_le h
lemma mul_size_le_size_add (n) : n * Γ.sz c ≤ Γ.sz (n + c) := sz_mul n
lemma sza {a b} (h : a ≤ Γ.sz c) (h' : b ≤ Γ.sz c') : a + b ≤ Γ.sz (2 + (c + c')) := sz_add h h'
lemma pow_le_size₂ : z ^ c ≤ Γ.sz c := le_sz
def IsShortObservable (Γ : Ctx (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := O (z ^ (c + 2)) (Γ.sz c) ν
def IsLongObservable (Γ : Ctx (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := O (Γ.sz c) (Γ.sz c) ν
lemma IsShortObservable.mono (h : IsShortObservable Γ c ν) (hc : c ≤ c') : IsShortObservable Γ c' ν := O.mono h (base_pow_le_pow_of_le (by omega)) (szl hc)
lemma IsLongObservable.mono (h : IsLongObservable Γ c ν) (hc : c ≤ c') : IsLongObservable Γ c' ν := O.mono h (szl hc) (szl hc)
lemma IsShortObservable.isLongObservable_of_isShortObservable (h : IsShortObservable Γ c ν) : IsLongObservable Γ (c + 2) ν := O.mono h pow_le_size₂ (szl (by omega))
lemma IsLongObservable.up (h : IsLongObservable Γ c ν) : IsLongObservable (Γ.up c) 0 ν :=
  O.mono h (by simp [Ctx.up, Ctx.sz]) (by simp [Ctx.up, Ctx.sz])
lemma IsShortObservable.map (h : IsShortObservable Γ c ν) (g : N → α) : IsShortObservable Γ c fun ω => g (ν ω) := O.map h g
lemma IsShortObservable.congr (h : IsShortObservable Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : IsShortObservable Γ c ν' := by rwa [funext e]
lemma IsShortObservable.comp (h : IsShortObservable Γ c ν) (r : R → R') : IsShortObservable Γ c fun ω => ν fun i => ω (r i) := O.comp h r
lemma IsShortObservable.const (n : N) : IsShortObservable Γ c fun _ : R → F => n := (O.const n).mono (base_pow_le_pow_of_le (c := 0) zero_le) zero_le
lemma IsShortObservable.pi [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, IsShortObservable Γ c (ν i)) :
    IsShortObservable Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (O.pi h).mono (by rw [← pow_mul]; exact base_pow_le_pow_of_le (by nlinarith)) ((mul_size_le_size_add _).trans (szl (by nlinarith)))
lemma IsShortObservable.pair {ν' : (R → F) → α} (h : IsShortObservable Γ c ν) (h' : IsShortObservable Γ c' ν') :
    IsShortObservable Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (O.pair h h').mono ((zmul le_rfl le_rfl).trans (base_pow_le_pow_of_le (by omega))) (sza le_rfl le_rfl)
lemma IsShortObservable.sum' [Fintype ι] (h : IsShortObservable Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : IsSmallType z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    O (2 * m) (Γ.sz (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (O.sum h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((sza le_rfl ((zmul (zmul (zmul (exponent_le_pow 400)
    (add_le_pow_add_succ hι (base_pow_le_pow_of_le (c := 0) le_rfl))) le_rfl) (k.trans (zmul (exponent_le_pow 2) hm))).trans pow_le_size₂)).trans (szl (by omega)))
lemma IsShortObservable.cnt [Fintype ι] (h : IsShortObservable Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : IsSmallType z c' ι) :
    IsShortObservable Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (base_pow_le_pow_of_le (c := 0) zero_le)).mono
    ((zmul (exponent_le_pow 2) le_rfl).trans (base_pow_le_pow_of_le (by omega))) le_rfl
lemma IsShortObservable.read (r : R) : IsShortObservable Γ 412 fun ω => ω r :=
  (((IsShortObservable.const (c := 0) ()).cnt (fun _ : Unit => r) (fun _ _ t => t = 1) (IsSmallType.cst _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma IsShortObservable.up {n : (R → F) → ℕ} (h : IsShortObservable Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    IsShortObservable (Γ.up c') 0 n := by
  have := hz.out
  refine IsShortObservable.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (IsSmallType.cst _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((szl hc).trans (by simp [Ctx.up, Ctx.sz]))) (by simp [hn])
lemma IsLongObservable.ite {p : (R → F) → Prop} (h : IsLongObservable Γ c ν) (hp : IsShortObservable Γ c' p) (g : N → α) (d : α) :
    IsLongObservable Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (IsSmallType.cst _) (m := 1)
    (base_pow_le_pow_of_le (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).pair h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((mul_size_le_size_add 2).trans (szl (by omega : _ ≤ c + 2 * c' + 414)))
    ((sza le_rfl le_rfl).trans (szl (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [IsLongObservable] using this

end Splitting
end
end AbcFoundations.Diagonal
