module

public import AbcConjecture.Foundations.Spectral.Degeneration

@[expose] public section

open Finset

namespace AbcFoundations.Chain

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : PFun P)

theorem le_of_forall_nat_mul {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def gOn (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem gOn_univ (y : V → P) : gOn F y univ = F.g y := by
  refine F.g_congr (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def slices (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem slices_of_eq {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : slices S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [slices, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem slices_of_ne {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (hv : v ∈ S) (h : (z u).2 ≠ (z v).2) : slices S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v hv).symm)

theorem val_slices_insert (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (at' (slices (insert q S) T) y) ≤
      F.val (at' (slices S T) y) + (gOn F y (insert q S) - gOn F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, slices S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v hv => by_contra fun h => hz (slices_of_ne T hu hv h)
  refine le_trans (F.res (Res.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.party_val_label_extension_le (slices S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, slices_of_eq hS T h, slices_of_eq (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact slices_of_ne T (mem_insert_of_mem hu) (mem_insert_self q S) hne

theorem val_slices_union (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (at' (slices (B ∪ S) T) y) ≤
      F.val (at' (slices S T) y) + (gOn F y (B ∪ S) - gOn F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := val_slices_insert F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem res_perm [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    Res (kr (unitOn (A := Equiv.Perm M) univ) (tensorProdFamily (X := fun _ : M => X) T))
      (tensorProdFamily (X := fun (_ : M) v => X v × M) fun _ => slices univ T) := by
  refine Res.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [kr, tensorProdFamily, unitOn]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [slices_of_eq univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, hne⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (slices_of_ne T (mem_univ u) (mem_univ v) hne)).symm

theorem le_log_factorial (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem val_slices_univ_sub [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (at' (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (at' (slices univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : slices univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (Res.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (slices_of_eq univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).ne_zero (hT m)
  have h1 := F.res (res_perm T) y
  rw [F.mul _ _ y (unitOn_ne_zero _) (kroneckerPi_ne_zero hT), F.unit, F.val_kroneckerPi _ hT, F.val_kroneckerPi _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (at' (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (at' (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (le_log_factorial (Fintype.card M)) (F.g_nonneg y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem res_words [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    Res (slices univ fun w : Fin n → M => tensorProdFamily (X := fun _ : Fin n => X) fun i => T (w i))
      (pw n (slices univ T)) := by
  refine Res.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [slices_of_eq univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (slices_of_eq univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [slices_of_ne _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (slices_of_ne T (mem_univ u) (mem_univ o) hi)).symm

theorem val_slices_univ [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (at' (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (at' (slices univ T) y) := by
  refine le_of_forall_nat_mul (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := val_slices_univ_sub F (fun w : Fin n → M => tensorProdFamily (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨kroneckerPi_ne_zero fun i => hT (w i), by
      rw [F.val_kroneckerPi _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (at' (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.res (res_words T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem val_slices [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (at' (T m) y)) :
    s + gOn F y S * Real.log (Fintype.card M) ≤ F.val (at' (slices S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := val_slices_univ F T y h
  have h2 := val_slices_union F T y hS univ
  rw [union_eq_left.2 (subset_univ S), gOn_univ] at h2
  linarith

end AbcFoundations.Chain
