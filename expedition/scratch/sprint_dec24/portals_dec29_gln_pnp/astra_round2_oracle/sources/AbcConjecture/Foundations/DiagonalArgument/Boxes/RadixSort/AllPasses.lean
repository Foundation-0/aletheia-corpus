module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.RadixSort.OnePass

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

def Sorts (N v h s a : ℕ) {X : Type} (P : (X → F) → WeightRing) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (ky : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, IsStableSort (fun p => nv fun b => x (p, ky b)) (σ x)) ∧ GraphReducesLocally s a (perm σ) P

lemma sorts_pairCheckIndicator {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    Sorts N v h (N * (5 * (h + τ) + 3)) (N * τ) (PairCheckIndicator (J := Fin (2 * N)) (Kt := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ ky hI hv => sort_red ky hI hN hv

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → WeightRing} {P₂ : (X₂ → F) → WeightRing}

def sortGroups (σ : (GroupPlace (2 ^ h + B) β × Rec L h Kv → F) → Equiv.Perm (GroupPlace (2 ^ h + B) β))
    (x : RadixSortPlace G B β × Rec L h Kv → F) (y : RadixSortPlace G (2 ^ h + B) β × Rec L h Kv) : F :=
  perm σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def bundles {W : Type} (a : RadixSortPlace G B β × W → F) (z : Bd G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def sortBundles {W : Type} (π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B)) (a : RadixSortPlace G B β × W → F)
    (y : RadixSortPlace G B β × W) : F := perm π (bundles a) (y.1.1, y.1.2, y.2)

lemma sortGroups_fn {σ : (GroupPlace (2 ^ h + B) β × Rec L h Kv → F) → Equiv.Perm (GroupPlace (2 ^ h + B) β)}
    (H : GraphReducesLocally s₁ a₁ (perm σ) P₁) :
    GraphReducesLocally ((G + 1) * s₁) ((G + 1) * a₁) (sortGroups (G := G) σ) (batch (Fin (G + 1)) P₁) := by
  refine (((PlainNetReduction.prod (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : RadixSortPlace G B β × Rec L h Kv ⊕ RadixSortPlace G (2 ^ h + B) β × Rec L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(literal_ext g i).ren Sum.inl, .var _]
  · simp only [batch, prod_ind, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact ind_congr ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma sortBundles_fn {W : Type} {π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B)}
    (H : GraphReducesLocally s₂ a₂ (perm π) P₂) : GraphReducesLocally s₂ a₂ (sortBundles π) P₂ := by
  refine (PlainNetReduction.comp H (fun (x : RadixSortPlace G B β × W ⊕ RadixSortPlace G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .var _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact ind_congr ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_places (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (RadixSortPlace G B β × Rec L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma radix (H₁ : Sorts (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : Sorts ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (RadixSortPlace G B β × Rec L h Kv → F) → WeightRing,
      PlainNetReduction (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (batch (Fin r) (pair (batch (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, Adj (r ≤ ·.1.1) x.curry → Φ x = ind (RealRecordsConsistent x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := pc_consistency_of_adjacent (I := RadixSortPlace G B β) (Kt := Fin L × Fin h) (Kv := Kv)
    have := card_places (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (RadixSortPlace G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (RadixSortPlace G B β × Rec L h Kv) := by
      rw [Fintype.card_prod (RadixSortPlace G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (PlainNetReduction.of h1 h2 fun _ => by simp [batch]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, i1, i2⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (GroupPlace (2 ^ h + B) β) (Rec L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (Bd G (2 ^ h + B)) (Fin (β + 1) × Rec L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := card_places (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((sortGroups_fn s2).use ((sortBundles_fn p2).use i1)).assoc.cons.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : Pass ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => sortGroups σ x (toLex (u, i), t))
        (π (bundles (sortGroups σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (bundles (sortGroups σ x))⟩
    exact (i2 (sortBundles π (sortGroups σ x)) (P.spec.2 hx)).trans (ind_congr P.spec.1)

variable {J Kt : Type} [Fintype J] [Fintype Kt]

def records (f : RadixSortPlace G B β → Option J) (f' : Fin L × Fin h → Option Kt) (x : J × (Kt ⊕ Kv) ⊕ Unit → F)
    (y : RadixSortPlace G B β × Rec L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma literal_records (f : RadixSortPlace G B β → Option J) (f' : Fin L × Fin h → Option Kt) (y : RadixSortPlace G B β × Rec L h Kv) :
    Lit (records f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold records
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .var _]
  exacts [.const _, .var _]

lemma consistentRecords_records_eq {f : RadixSortPlace G B β → Option J} {f' : Fin L × Fin h → Option Kt} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (Kt ⊕ Kv) → F) : ind (RealRecordsConsistent (records f f' (Sum.elim x 0)).curry) = Cons x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine ind_congr ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, records, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, records]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma cons_sorts (H₁ : Sorts (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : Sorts ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hJ : card J ≤ (G + 1) * (B + 1) * (β + 1)) (hv : card Kt + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    PlainNetReduction (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (Cons (J := J) (Kt := Kt) (Kv := Kv))
      (batch (Fin L) (pair (batch (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, i1, i2⟩ := radix (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := RadixSortPlace G B β) (by simpa using hJ)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option Kt) (β := Fin L × Fin h) (by simpa using hv)
  refine (i1.comp_const _ (literal_records (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [i2 _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (consistentRecords_records_eq (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end AbcFoundations.Diagonal.RadixSort
