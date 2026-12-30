module

public import AbcConjecture.Foundations.JetTheory.IndependentCopies.Renamings

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory.FreshCopies

variable {Γ Δ Θ : Type}

theorem exists_exchange_seq_pairwise_disjoint (I₁ A : Finset Name) : ∃ (σ : ℕ → Ren) (J : ℕ → Finset Name),
    (∀ i, ExchangesNames (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J fresh exch using exists_exchange_disjoint I₁
  let used : ℕ → Finset Name := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((fresh (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => exch _, fun i => ?_, fun i i' h => ?_⟩
  · exact (fresh (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem prob_congr₃ {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : pr A = pr B :=
  congrArg pr (funext fun ω => propext (h ω))

private theorem prob_eq_zero_of_forall_not₂ {A : NameSampleSpace → Prop} (h : ∀ ω, ¬A ω) : pr A = 0 := by
  rw [prob_congr₃ (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [pr]

theorem condIndep_of_indep {V : NameSampleSpace → Θ} {Z : NameSampleSpace → Γ} {W : NameSampleSpace → Δ} (h : Indep W V) (hZ : FunOf Z V) :
    CondIndep V (pair Z W) Z := by
  have locZ : Loc Z := h.2.1.funOf hZ
  refine ⟨h.2.1, locZ.pair h.1, locZ, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := pair V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (hZ _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) hZ).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [prob_congr₃ (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      prob_congr₃ (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(pair Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [prob_eq_zero_of_forall_not₂ none, prob_eq_zero_of_forall_not₂ fun ω h => none ω h.2, zero_mul, mul_zero]

theorem condIndep_unit {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') : CondIndep Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [pr] using h.2.2 c z⟩

def others (Z : NameSampleSpace → Γ) (W : ℕ → NameSampleSpace → Δ) (i N : ℕ) : NameSampleSpace → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  pair Z fun ω l => W l ω

theorem funOf_others {Z : NameSampleSpace → Γ} {W : ℕ → NameSampleSpace → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    FunOf (pair Z (W j)) (others Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem indep_others {Z : NameSampleSpace → Γ} {W : ℕ → NameSampleSpace → Δ} (h : ∀ i, Indep (W i) (pair Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (others Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (pair (W i) (others Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.assoc ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end AbcFoundations.JetTheory.FreshCopies
