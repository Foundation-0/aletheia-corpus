module

public import AbcConjecture.Foundations.Tiling.HolderBound.Defs
import AbcConjecture.Foundations.Tiling.HolderBound.GreedyChoice

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.HolderBound
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : PFun P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem withHolder_ne_zero (h0 : T ≠ 0) : withHolder T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [withHolder] using hx

theorem le_twist [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, withHolder (keep (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (at' (withHolder (keep (A j) T u c) u c) (place₁ p y))) :
    s + F.g (place₁ p y) * Real.log (Fintype.card J) ≤ F.val (at' (twist w T u c) (place₂ p p y)) := by
  have chain := F.chain (X := fun _ => X × I) (fun j => withHolder (keep (A j) T u c) u c) (place₁ p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => place₁ p y v) = F.g (place₁ p y) :=
    F.g_congr (by ext b; simp)
  have hy : place₂ p p y = place₁ p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.le_of_reads (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, twist, withHolder, keep, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem le_keep [Nonempty I] [MulAction.IsPretransitive G I] (hG : Moves G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    withHolder (keep A T u c) u c ≠ 0 ∧ F.val (at' (withHolder T u c) y') - F.g y' * Real.log R ≤
      F.val (at' (withHolder (keep A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := exists_cover G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := withHolder (keep {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = withHolder T u c := by
    ext z
    simp only [part, withHolder, keep, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, Res (part k) (withHolder (keep A T u c) u c) := by
    intro k
    refine Res.sub (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, withHolder, keep, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have hne : ∑ k, part k ≠ 0 := hsum ▸ withHolder_ne_zero u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hne
  refine ⟨(hres k).ne_zero hk, ?_⟩
  have := F.sum_le part y' (fun k _ => F.res (hres k) y') hne
  rw [hsum, Fintype.card_fin] at this
  linarith

end AbcFoundations.Tiling.HolderBound
