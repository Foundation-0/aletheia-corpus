module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting.Cloud
open Finset SortingNetworks Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable {𝓦 : WordAlphabet} {V P S J E H G Λ : Type} [Fintype V] [Fintype S] [Fintype J] [Fintype E] [Fintype H] [Fintype G]

lemma at_zero (t : Prop) (l : Λ) : 𝓦.At Λ fun a => ind (t → a l = 0) := by
  by_cases ht : t
  · simpa [ht] using 𝓦.ren (𝓦.eq true false) fun b => cond b (some l) none
  · simpa [ht] using 𝓦.cst 1 (.inr rfl)

lemma program_zero_tests (en : P → Bool → V) (T : S → Prop) (v : S → V) (l : S → Λ) :
    IsRoutedProgram (card S) en (fun _ => 0) fun x : V → Λ → 𝓦.W => ind (∀ s, T s → x (v s) (l s) = 0) :=
  ((IsRoutedProgram.prod (N := fun _ => 1) (n := fun _ _ => 0) fun s => IsRoutedProgram.loc (v s) (at_zero (T s) (l s))).mono
    (by simp) (by simp)).congr fun x => (prod_ind _).symm

lemma walk [AddCommGroup H] (g : G → H) {pos : ℕ → E → H} {mv : ℕ → E → Option G}
    (step : ∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) (i : ℕ) :
    IsRoutableWireFamily 𝓦 ((4 * i + 3) * card E) (edgeEndpoint fun o => Equiv.addRight (g o))
      (fun p => ∑ s : Fin i, nb fun e => pos s e = p.1 ∧ mv s e = some p.2) (pos 0) (pos i) := by
  induction i with
  | zero => exact (IsRoutableWireFamily.edge (fun _ => none) fun _ => rfl).mono (by simp) (by simp)
  | succ i ih =>
    have edge := IsRoutableWireFamily.edge (𝓦 := 𝓦) (en := edgeEndpoint fun o => Equiv.addRight (g o)) (a := pos i) (b := pos (i + 1))
      (fun e => (mv i e).map fun o => (pos i e, o)) fun e => by
        rw [step]
        cases mv i e
        exacts [(add_zero _).symm, ⟨false, true, rfl, rfl⟩]
    refine (ih.trans edge).mono (le_of_eq (by ring)) ?_
    rintro ⟨u, o⟩
    rw [Fin.sum_univ_castSucc]
    refine add_le_add le_rfl (predicateCount_mono fun e he => ?_)
    obtain ⟨o', ho, e'⟩ := Option.map_eq_some_iff.1 he
    cases e'
    exact ⟨rfl, ho⟩

variable [AddCommGroup H] {Q B : Type} [Fintype Q] [Fintype B]

lemma sum_router {W : Type} [Fintype W] [Zero W] {p c : E → H} {s : E → (Q × H) × B}
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e) (w : E → W) (T : (E → W) → Prop) :
    ∑ y : H → (Q × H) × Bool × B → W,
      ind (∀ e, w e = y (p e) ((s e).1, true, (s e).2)) * ind (T fun e => y (c e) ((s e).1, false, (s e).2)) *
        ind (∀ z : H × (Q × H) × B, (¬ ∃ e, (p e, s e) = z) → y z.1 (z.2.1, true, z.2.2) = 0) *
        ∏ q : Q × H, ind (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) = (ind (T w) : WeightRing) := by
  simp only [prod_ind, ind_mul]
  let start : H × (Q × H) × B → W := Function.extend (fun e => (p e, s e)) w fun _ => 0
  have used : ∀ e, start (p e, s e) = w e := inj.extend_apply w _
  have unused : ∀ z, (¬ ∃ e, (p e, s e) = z) → start z = 0 := Function.extend_apply' w _
  refine sum_ind_uniq ?_ fun hT => ?_
  · rintro y ⟨⟨⟨put, test⟩, -⟩, carry⟩
    convert test using 1
    exact funext fun e => by rw [put, carry, hc]
  refine ⟨fun v u => start (cond u.2.1 v (v - u.1.2), u.1, u.2.2),
    ⟨⟨⟨fun e => (used e).symm, ?_⟩, unused⟩, ?_⟩, ?_⟩
  · convert hT using 1
    exact funext fun e => by simp only [cond, ← hc, add_sub_cancel_right, used]
  · intro q v t
    simp only [cond, add_sub_cancel_right]
  · rintro y ⟨⟨⟨put, -⟩, zero⟩, carry⟩
    have first : ∀ z : H × (Q × H) × B, y z.1 (z.2.1, true, z.2.2) = start z := fun z => by
      by_cases hz : ∃ e, (p e, s e) = z
      · obtain ⟨e, rfl⟩ := hz
        rw [used, put]
      · rw [unused z hz, zero z hz]
    funext v ⟨q, b, t⟩
    cases b
    · exact ((congrArg (y · (q, false, t)) (sub_add_cancel v q.2)).symm.trans (carry q _ t).symm).trans
        (first (v - q.2, q, t))
    · exact first (v, q, t)

lemma wires_eq_up_to_router_uses {en : P → Bool → H} {N : ℕ} {n : P → ℕ} {a b c : J → H} {p : J × Bool → H}
    {s : J × Bool → (Q × H) × B} (hw : IsRoutableWireFamily 𝓦 N en n (fun e => cond e.2 a b e.1) p)
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e.1) (cl cl' : J → Λ) :
    ∃ g : (H → Λ ⊕ (Q × H) × Bool × B → 𝓦.W) → WeightRing,
      IsRoutedProgram (N + 3 * card J + card H * (card H * (card Q * card B))) en n g ∧
      ∀ x : H → Λ → 𝓦.W, ind (∀ j, x (a j) (cl j) = x (b j) (cl' j)) =
        ∑ y : H → (Q × H) × Bool × B → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Q × H, ind (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) := by
  let cell : Bool → (Q × H) × B → Λ ⊕ (Q × H) × Bool × B := fun o u => .inr (u.1, o, u.2)
  have walks := hw _ (fun e => .inl (cond e.2 cl cl' e.1)) fun e => cell true (s e)
  have meet := IsRoutableWireFamily.edge (𝓦 := 𝓦) (en := en) (a := c) (b := c) (fun _ => none) (fun _ => rfl) _
    (fun j => cell false (s (j, true))) fun j => cell false (s (j, false))
  have zero := program_zero_tests (𝓦 := 𝓦) en (fun z : H × (Q × H) × B => ¬ ∃ e, (p e, s e) = z) Prod.fst
    fun z => cell true z.2
  refine ⟨_, ((walks.mul meet).mul zero).mono (le_of_eq ?_) (by simp), fun x => ?_⟩
  · simp only [Fintype.card_prod]
    ring
  · exact (sum_router inj hc (fun e => x (cond e.2 a b e.1) (cond e.2 cl cl' e.1))
      fun w => ∀ j, w (j, true) = w (j, false)).symm

end
end AbcFoundations.Diagonal.Splitting.Cloud
