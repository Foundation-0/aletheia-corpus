module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : UseSizes} {X A Fl : Type} [Fintype A] [Fintype Fl] {f : X → WeightRing} {f' : X → A → WeightRing}
  {n : X → A → Bool → ℕ}
lemma exp_pt (h : ∀ x, Exp D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : Exp D i p u m f f' n :=
  fun x => h x ()
lemma exp_at (h : Exp D i p u m f f' n) (x : X) :
    Exp D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma exp_zero (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : Exp D i p u m f f' n :=
  ((Exp.const (f := fun _ : X => 0) (m := m) (fun _ => VariablesInRange.zero) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma exp_mul (h : Exp D i p u m f f' n) (M : X → WeightRing) (he : ∀ x, VariablesInRange 0 i (M x)) (hn : ∀ x, nrm D (M x) ≤ 2 ^ m') :
    Exp D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.under (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma exp_count (h : Exp D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    Exp D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma exp_flags {f' : X → (A → F) → WeightRing} {g : X → (A → F) → Bool × Fl → F}
    (h : Exp D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    Exp D i p u m f (fun x (a : A ⊕ Bool × Fl → F) =>
      ind ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [sum_sumElim₂]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (ind (_ = g x _))]
  exact sum_ind' (g x a) fun b => ind ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma fac_wt (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → WeightRing) (f : J → V → WeightRing) :
    ∑ u : J → V, G (fun j => u j) * (ind (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (ind_neg fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, ind_congr (iff_true_intro (by grind)), ind_true, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma wt_eq_sum (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma wt_sum (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [wt_eq_sum, Fintype.sum_sum_type]
lemma wt_prod (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt_eq_sum, Fintype.sum_prod_type]
lemma wt_comm (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [wt_eq_sum]; exact sum_comm
lemma wt_zero : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma wt_le (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (kd : J → K)
def merge (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => ind (κ = kd p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma pairCheckIndicator_merge {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, kd (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (kd j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    PairCheckIndicator (merge e kd y) = ∏ κ, PairCheckIndicator fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, merge e kd y (i, .inl (.inr k)) = merge e kd y (j, .inl (.inr k))) ↔
      (∀ κ, (ind (κ = kd i) : F) = ind (κ = kd j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (ext_eq e (Sum.elim (fun κ => ind (κ = kd i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => ind (κ = kd j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine pairCheckIndicator_eq_prod_of_cover _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, ind_true] at this
    exact ind_eq_one.1 this.symm
  · simp [tg, hk]
lemma literal_merge {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, Lit (y · p)) (p) :
    Lit fun z => merge e kd (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [merge, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine Lit.dite (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [Lit.const (ι := ι) (ind (a = kd j)), h _]
  · exact h _
end

lemma pairCheckIndicator_merge_sum {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : PairCheckIndicator (merge e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, PairCheckIndicator fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, PairCheckIndicator fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [pairCheckIndicator_merge e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end AbcFoundations.Diagonal.InstanceStep
