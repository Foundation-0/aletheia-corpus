module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement.PartialMoves

@[expose] public section

namespace AbcFoundations.Diagonal.Place
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma rc_elim {B : Type} [Fintype B] {p : (Bits T → ι ⊕ B → F) → Prop} {q : (Bits T → ι → F) → Prop}
    (h : HasCoverNet s fun x => ind (p x)) (f : (Bits T → ι → F) → Bits T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : HasCoverNet (card B + s) fun x => ind (q x) :=
  rc_congr (rc_sum h) le_rfl fun x => (NetAux.sum_ind _ (e x)).symm

lemma rc_and {p q : (Bits T → ι → F) → Prop} (h : HasCoverNet s fun x => ind (p x)) (h' : HasCoverNet s' fun x => ind (q x)) :
    HasCoverNet (s + s') fun x => ind (p x ∧ q x) := rc_congr (rc_mul h h') le_rfl fun _ => ind_and _ _

lemma rc_all {I : Type} [Fintype I] {p : I → (Bits T → ι → F) → Prop} (h : ∀ i, HasCoverNet s fun x => ind (p i x)) :
    HasCoverNet (card I * s) fun x => ind (∀ i, p i x) := by
  have key : ∀ S : Finset I, HasCoverNet (#S * s) fun x => ind (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact rc_congr (rc.loc (plainNet_one (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact rc_congr (rc_and (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def IsRecordMovingNet (Kv : Type) (s : ℕ) (Good : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  IsPlainNet s fun x : (J ⊕ P) × (C ⊕ Kv) → F => ind (Good (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = mv (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def CoverNetMovesRecords (Kv : Type) (s : ℕ) (Good : (Bits T × J → C → F) → Prop)
    (Ψ : (Bits T × J → C → F) → Bits T × J → Option (Bits T × P)) : Prop :=
  HasCoverNet s fun x : Bits T → (J ⊕ P) × (C ⊕ Kv) → F => ind (Good (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = mv (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma CoverNetMovesRecords.mono {Good : (Bits T × J → C → F) → Prop} {Ψ : (Bits T × J → C → F) → Bits T × J → Option (Bits T × P)}
    (h : CoverNetMovesRecords Kv s Good Ψ) (hs : s ≤ s') : CoverNetMovesRecords Kv s' Good Ψ := rc.mono h hs

lemma IsRecordMovingNet.glob {Good : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : IsRecordMovingNet Kv s Good φ) (d : P → Bits T) :
    CoverNetMovesRecords Kv s (fun c => ∀ g, Good fun a => c (g, a)) fun c => glob d fun g => φ fun a => c (g, a) := by
  refine rc_congr (rc_of (plainNet_rename h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_ind, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine ind_congr (and_congr_right' ⟨fun H g p r => by rw [H, mv_glob], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, mv_glob]

def nxt {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  mv (lft Ψ) (c · t) o

lemma CoverNetMovesRecords.cmp [Fintype C] [Fintype Kv] {Good : (Bits T × J → C → F) → Prop} {Good' : (Bits T × J' → C → F) → Prop}
    {Ψ : (Bits T × J → C → F) → Bits T × J → Option (Bits T × (J' ⊕ P))}
    {Ψ' : (Bits T × J' → C → F) → Bits T × J' → Option (Bits T × Q)} (h : CoverNetMovesRecords Kv s Good Ψ) (h' : CoverNetMovesRecords Kv s' Good' Ψ') :
    CoverNetMovesRecords Kv (card J' * (card C + card Kv) + (s + s')) (fun c => Good c ∧ Good' (nxt (Ψ c) c))
      fun c => cmp (Ψ c) (Ψ' (nxt (Ψ c) c)) := by
  have h1 := rc_comp (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => Lit.var _
  have h2 := rc_comp (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => Lit.var _
  refine rc_congr (rc_elim (rc_and h1 h2) (fun x g i => mv (lft (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), mv_cmp_inl, mv_cmp_inr]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => mv (lft (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (mv_lft_eq_mv_inl _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => mv_lft_eq_mv_inl .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end AbcFoundations.Diagonal.Place
