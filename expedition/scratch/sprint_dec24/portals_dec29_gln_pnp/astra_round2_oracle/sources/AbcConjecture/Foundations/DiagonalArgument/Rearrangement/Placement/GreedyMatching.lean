module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Dealing
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil

namespace Greedy
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def hit (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def nextFreeItems (a : J) : F := A a + ind (hit E g A B a)
def nextFreeSlots (s : J) : F := B s + ind (hit E g A B (g.symm s))
def greedyMatching : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: gs, A, B, a => if hit E g A B a then some (g a) else greedyMatching gs (nextFreeItems E g A B) (nextFreeSlots E g A B) a

variable {E g A B} {gs : List (Equiv.Perm J)} {a a' s : J}

lemma nextFreeItems_eq_one : nextFreeItems E g A B a = 1 ↔ A a = 1 ∧ ¬ hit E g A B a := by
  by_cases h : hit E g A B a
  · simp [nextFreeItems, h, h.1]
  · simp [nextFreeItems, h]

lemma nextFreeSlots_eq_one : nextFreeSlots E g A B s = 1 ↔ B s = 1 ∧ ¬ hit E g A B (g.symm s) := by
  by_cases h : hit E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [nextFreeSlots, h, this]
  · simp [nextFreeSlots, h]

lemma greedyMatching_cons_of_hit (h : hit E g A B a) : greedyMatching E (g :: gs) A B a = some (g a) := by simp [greedyMatching, h]
lemma greedyMatching_cons_of_not_hit (h : ¬ hit E g A B a) : greedyMatching E (g :: gs) A B a = greedyMatching E gs (nextFreeItems E g A B) (nextFreeSlots E g A B) a := by
  simp [greedyMatching, h]

lemma free_and_fit_of_greedyMatching (h : greedyMatching E gs A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction gs generalizing A B with
  | nil => exact absurd h nofun
  | cons g gs ih =>
    by_cases c : hit E g A B a
    · obtain rfl := Option.some.inj ((greedyMatching_cons_of_hit c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((greedyMatching_cons_of_not_hit c).symm.trans h)
      exact ⟨(nextFreeItems_eq_one.1 h1).1, (nextFreeSlots_eq_one.1 h2).1, h3⟩

lemma greedyMatching_next_eq_none_of_hit (h : hit E g A B a) : greedyMatching E gs (nextFreeItems E g A B) (nextFreeSlots E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (nextFreeItems_eq_one.1 (free_and_fit_of_greedyMatching e).1).2 h

lemma greedyMatching_injective (h : greedyMatching E gs A B a = some s) (h' : greedyMatching E gs A B a' = some s) : a = a' := by
  induction gs generalizing A B with
  | nil => exact absurd h nofun
  | cons g gs ih =>
    have mixed : ∀ {a a'}, hit E g A B a → ¬ hit E g A B a' → greedyMatching E (g :: gs) A B a = some s →
        greedyMatching E (g :: gs) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((greedyMatching_cons_of_hit c).symm.trans h)
      exact (nextFreeSlots_eq_one.1 (free_and_fit_of_greedyMatching ((greedyMatching_cons_of_not_hit c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : hit E g A B a <;> by_cases c' : hit E g A B a'
    · rw [greedyMatching_cons_of_hit c] at h
      rw [greedyMatching_cons_of_hit c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (mixed c c' h)
    · exact absurd h (mixed c' c h')
    · exact ih ((greedyMatching_cons_of_not_hit c).symm.trans h) ((greedyMatching_cons_of_not_hit c').symm.trans h')

lemma ne_of_greedyMatching_unmatched (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : greedyMatching E gs A B a = none)
    (h' : ∀ a', greedyMatching E gs A B a' ≠ some s) : ∀ g ∈ gs, g a ≠ s := by
  induction gs generalizing A B with
  | nil => exact nofun
  | cons g gs ih =>
    have c : ¬ hit E g A B a := fun c => absurd ((greedyMatching_cons_of_hit c).symm.trans h) nofun
    have c' : ¬ hit E g A B (g.symm s) := fun c => h' _ ((greedyMatching_cons_of_hit c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (nextFreeItems_eq_one.2 ⟨ha, c⟩)
      (nextFreeSlots_eq_one.2 ⟨hs, c'⟩) ((greedyMatching_cons_of_not_hit c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (greedyMatching_cons_of_not_hit (nextFreeItems_eq_one.1 (free_and_fit_of_greedyMatching n).1).2).trans n

lemma ind_greedyMatching_cons : (ind (greedyMatching E (g :: gs) A B a ≠ none) : F) =
    ind (hit E g A B a) + ind (greedyMatching E gs (nextFreeItems E g A B) (nextFreeSlots E g A B) a ≠ none) := by
  by_cases c : hit E g A B a
  · simp [greedyMatching_cons_of_hit c, greedyMatching_next_eq_none_of_hit c, c]
  · simp [greedyMatching_cons_of_not_hit c, c]

lemma moved_cons [Fintype J] (u : J → F) : moved (fun _ => 1) (greedyMatching E (g :: gs) A B) u (some s) =
    ind (hit E g A B (g.symm s)) * u (g.symm s) +
      moved (fun _ => 1) (greedyMatching E gs (nextFreeItems E g A B) (nextFreeSlots E g A B)) u (some s) := by
  rw [← sum_ind' (g.symm s) fun a => ind (hit E g A B a) * u a, moved, moved, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : hit E g A B a
  · simp [greedyMatching_cons_of_hit c, greedyMatching_next_eq_none_of_hit c, c, Equiv.eq_symm_apply]
  · simp [greedyMatching_cons_of_not_hit c, c]
end

lemma plainNet_forced_bits {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → WeightRing}
    (h : ∀ k, IsPlainNet s fun x : ι ⊕ κ → F => ind (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : IsPlainNet s' Φ) :
    IsPlainNet (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  Fn.use (plainNet_congr (isPlainNet_forall h) fun _ => ind_congr funext_iff) h'

lemma plainNet_keys_agree {Kk : Type} (L : Finset Kk) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → Kk → F},
    Lit o → Lit a → Lit b → (∀ t, Lit (f · t)) → (∀ t, Lit (f' · t)) →
    IsPlainNet (129 * #L + 1) fun x => ind (o x = ind (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => plainNet_congr (isPlainNet_one_ind ho ha hb fun o a b => o = ind (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.var (.inr ())) (ha.ren .inl) (hb.ren .inl) (fun t => (hf t).ren .inl)
      fun t => (hf' t).ren .inl
    have step := pc4 (ι := ι ⊕ Unit) (ho.ren .inl) (.var (.inr ())) ((hf t).ren .inl) ((hf' t).ren .inl)
      fun o w c c' => o = w * ind (c = c')
    refine (plainNet_forced_bits (G := fun x _ => ind (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, ind_mul, forall_mem_insert]
    exact congrArg (fun p => ind (o x = ind p)) (propext (by tauto))

variable {J Kk Kv : Type} [Fintype J] [Fintype Kk] [Fintype Kv]

lemma plainNet_greedyMatching (gs : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → Kk → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, Lit (A · a)) → (∀ s, Lit (B · s)) → (∀ a, Lit (m · a)) →
    (∀ a t, Lit (f · a t)) → (∀ s t, Lit (f' · s t)) → (∀ a v, Lit (u · a v)) → (∀ s v, Lit (o · s v)) →
    IsPlainNet ((400 * gs.length + 1) * (card J * (card Kk + card Kv + 1))) fun x =>
      ind ((∀ a, m x a = ind (greedyMatching (fun a s => ∀ t, f x a t = f' x s t) gs (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = moved (fun _ => 1) (greedyMatching (fun a s => ∀ t, f x a t = f' x s t) gs (A x) (B x))
          (u x · v) (some s)) := by
  induction gs with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (plainNet_and (isPlainNet_forall fun a => isPlainNet_one_ind (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (isPlainNet_forall fun p : J × Kv => isPlainNet_one_ind (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card Kk)]
    · simp [greedyMatching, moved]
  | cons g gs ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have old : ∀ {φ : (ι → F) → F}, Lit φ →
        Lit fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.ren fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, Lit fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .var _
    have later := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .var _) (fun _ => .var _) (fun _ => .var _)
      (fun a t => old (hf a t)) (fun s t => old (hf' s t)) (fun a v => old (hu a v)) fun _ _ => .var _
    have update := plainNet_forced_bits (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact isPlainNet_mono (isPlainNet_one_ind (.var _) (old (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact isPlainNet_mono (isPlainNet_one_ind (.var _) (old (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact isPlainNet_mono (isPlainNet_one_ind (.var _) (old (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact pc4 (.var _) (old (ho s v)) (hh (g.symm s)) (old (hu (g.symm s) v)) fun w c h y => w = c + h * y) later
    have round := plainNet_forced_bits (G := fun x a => ind (hit (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => plainNet_congr (plainNet_keys_agree univ (.var (.inr a)) ((hA a).ren .inl) ((hB (g a)).ren .inl)
        (fun t => (hf a t).ren .inl) fun t => (hf' (g a) t).ren .inl) fun x => by simp [hit]) update
    refine round.mono ?_ fun x => ind_congr ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card Kk), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, ind_greedyMatching_cons, moved_cons, flip]
    rfl

end Greedy

open Greedy in
theorem match_keys' : ∃ c, ∀ (J Kk Kv : Type) [Fintype J] [Fintype Kk] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option Kk → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : Kk → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      IsPlainNet (c * q ^ 2 * card J * (card Kk + card Kv + 1)) fun x : Bool × J × Option Kk ⊕ J ⊕ Bool × J × Kv → F =>
        ind ((∀ a, x (.inr (.inl a)) = ind (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = moved (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J Kk Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := mixing (J := J) q
  refine ⟨fun k => greedyMatching (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => greedyMatching_injective, fun k a s => free_and_fit_of_greedyMatching,
    fun k γ => ?_, ?_⟩
  · by_contra big
    rw [not_or, not_le, not_le] at big
    obtain ⟨r, a, ha, hs⟩ := hg _ _ big.1 big.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, s3⟩ := mem_filter.1 hs
    refine ne_of_greedyMatching_unmatched ?_ ?_ ?_ a3 s3 (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine isPlainNet_mono (plainNet_greedyMatching (List.ofFn g) (fun _ => .var _) (fun _ => .var _) (fun _ => .var _) (fun _ _ => .var _)
      (fun _ _ => .var _) (fun _ _ => .var _) fun _ _ => .var _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end AbcFoundations.Diagonal
