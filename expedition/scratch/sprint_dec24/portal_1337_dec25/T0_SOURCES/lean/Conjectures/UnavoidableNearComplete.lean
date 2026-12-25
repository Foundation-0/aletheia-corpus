import Conjectures.UnavoidableUpper
import Conjectures.UnavoidableEstimates
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! # Unavoidable hypergraphs near complete density

Fix `r ≥ 3` and `0 < δ < 1`. An `r`-graph on `n` vertices is unavoidable for `e` if every
`r`-graph with `n` vertices and `e` edges contains a copy of it. The theorem
`order_of_magnitude` shows that for all large `n` and all `e ≥ δ * n.choose r` the largest
number of edges of such an `r`-graph lies between two positive constant multiples of
`min (n^r) (n^(r+1) * log n / m)`, where `m = n.choose r - e` is the number of missing edges
(and of `n^r` when `m = 0`). The constants and the threshold for `n` depend only on `r` and
`δ`. `largest_unavoidable_order` states it for the maximum itself.

The upper bound uses `UnavoidableUpper.union_bound`. For the lower bound write `r = k + 2`.

* If `r^2 * m ≤ n^(9/8)`, the pattern consists of all `r`-sets that contain a pair of a fixed
  bipartite graph. The graph is the most frequent colour of a colouring of a square grid
  chosen by a counting argument; Hall's theorem places it away from the pairs inside missing
  edges. This replaces the theorem of Bucić, Draganić and Sudakov quoted in the written proof.
* If `r^2 * m ≥ n^(9/8)`, the pattern is a disjoint union of equal copies. A copy has three
  vertex classes of sizes `z`, `s`, `t`, and its edges take `k` vertices from the first class
  and one from each of the others. Averaging gives a first class for which few pairs of other
  vertices form a missing edge with `k` of its vertices. A double count of common
  neighbours gives the other two classes. The written proof uses complete `r`-partite copies
  and a convexity argument for each class instead.
-/

namespace UnavoidableNearComplete
open Finset
open Filter (Tendsto atTop eventually_ge_atTop eventually_atTop)
open scoped Filter
open scoped Classical

/-- Families of finite subsets of `Fin n`. -/
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

/-- The `r`-uniform family `P` is carried by a permutation of the vertices into every
`r`-uniform family with exactly `e` members. -/
def unavoidable {n : ℕ} (r e : ℕ) (P : Family n) : Prop :=
  (∀ U ∈ P, U.card = r) ∧
  ∀ H : Family n, (∀ U ∈ H, U.card = r) → H.card = e →
    ∃ σ : Equiv.Perm (Fin n), ∀ U ∈ P, U.image σ ∈ H

/-- The order of magnitude, with `m` the number of missing edges. -/
noncomputable def estimate (n r m : ℕ) : ℝ :=
  if m = 0 then (n : ℝ) ^ r else
    min ((n : ℝ) ^ r) ((n : ℝ) ^ (r + 1) * Real.log n / m)

/-! ### The upper bound -/

theorem upper_bound {n r e : ℕ} (hn : 1 ≤ n) (he : e ≤ n.choose r) (he0 : 0 < e)
    (P : Family n) (hP : unavoidable r e P) :
    (P.card : ℝ) ≤ estimate n r (n.choose r - e) := by
  have hN : (n.choose r : ℝ) ≤ (n:ℝ)^r := by exact_mod_cast Nat.choose_le_pow n r
  have hc : P.card ≤ n.choose r := by
    have : P ⊆ powersetCard r univ := fun U hU => mem_powersetCard.mpr ⟨subset_univ _, hP.1 U hU⟩
    simpa using card_le_card this
  have hc' : (P.card : ℝ) ≤ (n:ℝ)^r := le_trans (by exact_mod_cast hc) hN
  unfold estimate
  split_ifs with hm
  · exact hc'
  refine le_min hc' ?_
  have hub := UnavoidableUpper.union_bound (H := P) (A := Fin n) hP.1 he (by
    intro S h1 h2
    obtain ⟨σ, hσ⟩ := hP.2 S h1 h2
    refine ⟨σ.toEmbedding, fun E hE => ?_⟩
    rw [map_eq_image]; exact hσ E hE)
  rw [Fintype.card_fin] at hub
  have hub' : (n.choose r : ℝ)^P.card ≤ (n:ℝ)^n * (e:ℝ)^P.card := by exact_mod_cast hub
  have hm0 : 0 < n.choose r - e := Nat.pos_of_ne_zero hm
  set m := n.choose r - e with hmdef
  have hmR : (m:ℝ) = n.choose r - e := by rw [hmdef, Nat.cast_sub he]
  have hNpos : (0:ℝ) < n.choose r := by exact_mod_cast (show 0 < n.choose r by omega)
  have heR : (0:ℝ) < e := by exact_mod_cast he0
  have hmR0 : (0:ℝ) < m := by exact_mod_cast hm0
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_log (by positivity) hub'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have h1 : Real.log e - Real.log (n.choose r) ≤ -(m / n.choose r) := by
    rw [← Real.log_div heR.ne' hNpos.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    rw [hmR]; field_simp; ring
  have h2 : (P.card:ℝ) * (m / n.choose r) ≤ n * Real.log n := by
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) P.card)
    linarith
  have h3 : (P.card:ℝ) * m ≤ n * Real.log n * n.choose r := by
    rw [← mul_div_assoc, div_le_iff₀ hNpos] at h2; exact h2
  rw [le_div_iff₀ hmR0]
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  calc _ ≤ _ := h3
    _ ≤ n * Real.log n * (n:ℝ)^r := by gcongr
    _ = _ := by ring

/-! ### Patterns on other index types -/

theorem exists_perm {n : ℕ} {I : Type*} (f g : I ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (f i) = g i := by
  classical
  have : Finite I := Finite.of_injective f f.injective
  have := Fintype.ofFinite I
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨1, fun i => (h.false i).elim⟩
  obtain ⟨σ, hσ⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n) (β := Fin n)
    (t := univ) (by simp) (s := univ.map f) (f := fun x => g (Function.invFun f x))
    (subset_univ _) (by
      intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_coe.mp hy)
      have := g.injective hxy
      rw [Function.leftInverse_invFun f.injective, Function.leftInverse_invFun f.injective] at this
      rw [this])
  refine ⟨σ.trans (Equiv.subtypeUnivEquiv (by simp)), fun i => ?_⟩
  have := hσ (f i) (mem_map_of_mem _ (mem_univ i))
  rw [Function.leftInverse_invFun f.injective] at this
  exact this

/-! ### Independence of disjoint blocks -/

section Blocks
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Events that depend on complementary sets of coordinates are independent. -/
theorem card_inter_mul (A : Finset ι) (E₁ E₂ : Finset (ι → κ))
    (h₁ : ∀ f g, (∀ x ∈ A, f x = g x) → f ∈ E₁ → g ∈ E₁)
    (h₂ : ∀ f g, (∀ x ∉ A, f x = g x) → f ∈ E₂ → g ∈ E₂) :
    (E₁ ∩ E₂).card * (univ : Finset (ι → κ)).card = E₁.card * E₂.card := by
  classical
  rw [← card_product, ← card_product]
  refine card_nbij' (fun p => (A.piecewise p.1 p.2, A.piecewise p.2 p.1))
    (fun p => (A.piecewise p.1 p.2, A.piecewise p.2 p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨f, g⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_inter, mem_univ, and_true] at h ⊢
    exact ⟨h₁ f _ (fun x hx => by simp [hx]) h.1, h₂ f _ (fun x hx => by simp [hx]) h.2⟩
  · rintro ⟨f, g⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_inter, mem_univ, and_true] at h ⊢
    exact ⟨h₁ f _ (fun x hx => by simp [hx]) h.1, h₂ g _ (fun x hx => by simp [hx]) h.2⟩
  · rintro ⟨f, g⟩ _
    ext x <;> by_cases hx : x ∈ A <;> simp [hx]
  · rintro ⟨f, g⟩ _
    ext x <;> by_cases hx : x ∈ A <;> simp [hx]

/-- A block of size at most `s` contains the colour `c` with probability at most
`1 - (1 - 1/K)^s`. -/
theorem card_block (B : Finset ι) (c : κ) {s : ℕ} (hB : B.card ≤ s) :
    ((univ.filter fun f : ι → κ => ∃ x ∈ B, f x = c).card : ℝ) ≤
      (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ s) * (univ : Finset (ι → κ)).card := by
  classical
  have hK : (1:ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c⟩
  have hK0 : (0:ℝ) < Fintype.card κ := by linarith
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ι → κ)))
    (fun f => ∃ x ∈ B, f x = c)
  have h2 : (univ.filter fun f : ι → κ => ¬ ∃ x ∈ B, f x = c) =
      Fintype.piFinset (fun x => if x ∈ B then univ.erase c else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and, Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have h3 : ((univ.filter fun f : ι → κ => ¬ ∃ x ∈ B, f x = c).card : ℝ) =
      (1 - 1 / (Fintype.card κ : ℝ)) ^ B.card * (univ : Finset (ι → κ)).card := by
    rw [h2, Fintype.card_piFinset, card_univ, Fintype.card_fun]
    push_cast
    have : ∀ x : ι, (((if x ∈ B then univ.erase c else univ : Finset κ).card : ℕ) : ℝ) =
        (if x ∈ B then (1 - 1 / (Fintype.card κ : ℝ)) else 1) * Fintype.card κ := by
      intro x
      by_cases hx : x ∈ B
      · simp only [hx, ite_true, card_erase_of_mem (mem_univ c), card_univ]
        rw [Nat.cast_sub (by exact_mod_cast hK)]
        field_simp; simp
      · simp [hx]
    rw [prod_congr rfl fun x _ => this x, prod_mul_distrib]
    simp
  have h4 : (1 - 1 / (Fintype.card κ : ℝ)) ^ s ≤ (1 - 1 / (Fintype.card κ : ℝ)) ^ B.card := by
    refine pow_le_pow_of_le_one ?_ ?_ hB
    · rw [sub_nonneg, div_le_one hK0]; exact hK
    · have : 0 < 1 / (Fintype.card κ : ℝ) := by positivity
      linarith
  have h5 : ((univ.filter fun f : ι → κ => ∃ x ∈ B, f x = c).card : ℝ) +
    (univ.filter fun f : ι → κ => ¬ ∃ x ∈ B, f x = c).card = (univ : Finset (ι → κ)).card := by
    exact_mod_cast h1
  have h6 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (univ : Finset (ι → κ)).card)
  rw [h3] at h5
  linarith

theorem card_blocks {τ : Type*} (T : Finset τ) (B : τ → Finset ι) (c : κ) {s : ℕ}
    (hB : ∀ j ∈ T, (B j).card ≤ s)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (B i) (B j)) :
    ((univ.filter fun f : ι → κ => ∀ j ∈ T, ∃ x ∈ B j, f x = c).card : ℝ) ≤
      (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ s) ^ T.card * (univ : Finset (ι → κ)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have ih' := ih (fun i hi => hB i (mem_insert_of_mem hi))
      (fun a ha b hb => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    have hb := card_block (κ := κ) (B j) c (hB j (mem_insert_self _ _))
    have hi := card_inter_mul (κ := κ) (B j) (univ.filter fun f => ∃ x ∈ B j, f x = c)
      (univ.filter fun f => ∀ i ∈ T, ∃ x ∈ B i, f x = c)
      (by
        intro f g h hf
        obtain ⟨x, hx, hfx⟩ := (mem_filter.mp hf).2
        exact mem_filter.mpr ⟨mem_univ _, x, hx, (h x hx) ▸ hfx⟩)
      (by
        intro f g h hf
        refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
        obtain ⟨x, hx, hfx⟩ := (mem_filter.mp hf).2 i hi
        have hx' : x ∉ B j := fun hxj => disjoint_left.mp
          (hd i (mem_insert_of_mem hi) j (mem_insert_self _ _) (fun h => hj (h ▸ hi))) hx hxj
        exact ⟨x, hx, (h x hx') ▸ hfx⟩)
    have he : (univ.filter fun f : ι → κ => ∀ i ∈ insert j T, ∃ x ∈ B i, f x = c) =
        (univ.filter fun f => ∃ x ∈ B j, f x = c) ∩
          (univ.filter fun f => ∀ i ∈ T, ∃ x ∈ B i, f x = c) := by
      ext f; simp
    have hU : (0:ℝ) < (univ : Finset (ι → κ)).card := by
      exact_mod_cast card_pos.mpr ⟨fun _ => c, mem_univ _⟩
    rw [he, card_insert_of_notMem hj]
    refine le_of_mul_le_mul_right ?_ hU
    have hi' : (((univ.filter fun f : ι → κ => ∃ x ∈ B j, f x = c) ∩
          (univ.filter fun f => ∀ i ∈ T, ∃ x ∈ B i, f x = c)).card : ℝ) *
          (univ : Finset (ι → κ)).card =
          (univ.filter fun f : ι → κ => ∃ x ∈ B j, f x = c).card *
          (univ.filter fun f : ι → κ => ∀ i ∈ T, ∃ x ∈ B i, f x = c).card := by exact_mod_cast hi
    rw [hi']
    calc _ ≤ _ := mul_le_mul hb ih' (by positivity) (le_trans (by positivity) hb)
      _ = _ := by ring

end Blocks

/-! ### A bipartite graph with the domination property -/

/-- Among any `r₀` rows and any `t` disjoint column sets of size at most `s` there are a row
and a column set with no entry of `F` between them. The column sets are the fibres of a
partial function. -/
def Dominates {a : ℕ} (F : Fin a → Fin a → Prop) (r₀ s t : ℕ) : Prop :=
  ∀ R : Finset (Fin a), r₀ ≤ R.card → ∀ S : Fin a → Option (Fin t),
    (∀ i, (univ.filter fun x => S x = some i).card ≤ s) →
    ∃ w ∈ R, ∃ i, ∀ x, S x = some i → ¬ F w x

/-- Under the counting condition some colouring of the grid has the domination property in every
colour. Its most frequent colour gives a graph with at least `a^2 / K` edges. -/
theorem exists_dominating {a K r₀ s t : ℕ} (hK : 0 < K)
    (hsmall : (K : ℝ) * 2 ^ a * (t + 1) ^ a *
      (1 - (1 - 1 / (K:ℝ)) ^ s) ^ (r₀ * t) < 1) :
    ∃ F : Finset (Fin a × Fin a), a * a ≤ K * F.card ∧
      Dominates (fun w x => (w, x) ∈ F) r₀ s t := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let bad : Fin K × Finset (Fin a) × (Fin a → Option (Fin t)) →
      Finset (Fin a × Fin a → Fin K) := fun p =>
    if r₀ ≤ p.2.1.card ∧ ∀ i, (univ.filter fun x => p.2.2 x = some i).card ≤ s then
      univ.filter fun f => ∀ j ∈ p.2.1 ×ˢ (univ : Finset (Fin t)),
        ∃ x ∈ ({j.1} : Finset (Fin a)) ×ˢ (univ.filter fun x => p.2.2 x = some j.2), f x = p.1
    else ∅
  have hq0 : 0 ≤ 1 - (1 - 1 / (K:ℝ)) ^ s := by
    have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
    rw [sub_nonneg]
    refine pow_le_one₀ ?_ ?_
    · rw [sub_nonneg, div_le_one (by linarith)]; exact hK1
    · have : 0 < 1 / (K:ℝ) := by positivity
      linarith
  have hq1 : 1 - (1 - 1 / (K:ℝ)) ^ s ≤ 1 := by
    have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
    have : 0 ≤ (1 - 1 / (K:ℝ)) ^ s := by
      refine pow_nonneg ?_ _
      rw [sub_nonneg, div_le_one (by linarith)]; exact hK1
    linarith
  have hbad : ∀ p, ((bad p).card : ℝ) ≤ (1 - (1 - 1 / (K:ℝ)) ^ s) ^ (r₀ * t) *
      (univ : Finset (Fin a × Fin a → Fin K)).card := by
    rintro ⟨c, R, S⟩
    by_cases h : r₀ ≤ R.card ∧ ∀ i, (univ.filter fun x => S x = some i).card ≤ s
    · simp only [bad, h, ite_true, true_and, implies_true]
      refine (le_of_eq (by congr!)).trans ((card_blocks (κ := Fin K)
        (R ×ˢ (univ : Finset (Fin t)))
        (fun j => ({j.1} : Finset (Fin a)) ×ˢ (univ.filter fun x => S x = some j.2)) c
        (s := s) ?_ ?_).trans ?_)
      · intro j _
        rw [card_product, card_singleton, one_mul]; exact h.2 _
      · rintro ⟨w, i⟩ _ ⟨w', i'⟩ _ hne
        rw [disjoint_left]
        rintro ⟨u, x⟩ h1 h2
        simp only [mem_product, mem_singleton, mem_filter, mem_univ, true_and] at h1 h2
        apply hne
        have := h1.2.symm.trans h2.2
        rw [← h1.1, ← h2.1, Option.some.inj this]
      · rw [Fintype.card_fin, card_product, card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hq0 hq1 (Nat.mul_le_mul_right t h.1)) (Nat.cast_nonneg _)
    · simp only [bad, h, ite_false, card_empty, Nat.cast_zero]
      positivity
  have hlt : (univ.biUnion bad).card < (univ : Finset (Fin a × Fin a → Fin K)).card := by
    have hU : (0:ℝ) < (univ : Finset (Fin a × Fin a → Fin K)).card := by
      exact_mod_cast card_pos.mpr univ_nonempty
    have : ((univ.biUnion bad).card : ℝ) < (univ : Finset (Fin a × Fin a → Fin K)).card := by
      calc ((univ.biUnion bad).card : ℝ) ≤ ∑ p, ((bad p).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _p, _ := sum_le_sum fun p _ => hbad p
        _ = ((K : ℝ) * 2 ^ a * (t + 1) ^ a * (1 - (1 - 1 / (K:ℝ)) ^ s) ^ (r₀ * t)) *
            (univ : Finset (Fin a × Fin a → Fin K)).card := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
              Fintype.card_fun, Fintype.card_option]
            push_cast; ring
        _ < 1 * _ := mul_lt_mul_of_pos_right hsmall hU
        _ = _ := one_mul _
    exact_mod_cast this
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hf' : ∀ p, f ∉ bad p := fun p hp => hf (mem_biUnion.mpr ⟨p, mem_univ _, hp⟩)
  obtain ⟨c, hc⟩ : ∃ c : Fin K, a * a ≤ K * (univ.filter fun x => f x = c).card := by
    by_contra hcon
    push Not at hcon
    have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin K)) (fun c _ => hcon c)
    rw [← mul_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)] at h1
    simp at h1
  refine ⟨univ.filter fun x => f x = c, hc, ?_⟩
  · intro R hR S hS
    by_contra hcon
    push Not at hcon
    apply hf' (c, R, S)
    simp only [bad, hR, hS, implies_true, and_self, ite_true]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨w, i⟩ hj
    obtain ⟨x, hx, hF⟩ := hcon w (mem_product.mp hj).1 i
    exact ⟨(w, x), by simp [hx], (mem_filter.mp hF).2⟩

/-! ### Placing the bipartite graph away from few forbidden pairs -/

theorem disjoint_subfamily {V : Type*} [DecidableEq V] {a s : ℕ} (B : Finset V)
    (N : V → Finset (Fin a)) (h₁ : ∀ v ∈ B, (N v).card ≤ s)
    (h₂ : ∀ x, (B.filter fun v => x ∈ N v).card ≤ s) (t : ℕ) (ht : t * (s * s) < B.card) :
    ∃ f : ℕ → V, (∀ i < t, f i ∈ B) ∧ ∀ i < t, ∀ j < t, i ≠ j → Disjoint (N (f i)) (N (f j)) := by
  induction t with
  | zero =>
    obtain ⟨v, _⟩ := card_pos.mp (Nat.zero_lt_of_lt ht)
    exact ⟨fun _ => v, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨f, hf, hd⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ t.le_succ) ht)
    let U := (range t).biUnion fun i => N (f i)
    have hU : U.card ≤ t * s := by
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _i ∈ range t, s := sum_le_sum fun i hi => h₁ _ (hf i (mem_range.mp hi))
        _ = _ := by simp
    have hbad : (U.biUnion fun x => B.filter fun v => x ∈ N v).card < B.card := by
      refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun x _ => h₂ x)) ?_
      rw [sum_const, smul_eq_mul]
      calc _ ≤ t * s * s := Nat.mul_le_mul_right _ hU
        _ ≤ (t+1) * (s * s) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ t.le_succ
        _ < _ := ht
    obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hbad
    have key : ∀ i < t, Disjoint (N (f i)) (N v) := by
      intro i hi
      rw [disjoint_left]
      intro x hx hxv
      exact hv' (mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨i, mem_range.mpr hi, hx⟩,
        mem_filter.mpr ⟨hv, hxv⟩⟩)
    refine ⟨fun i => if i = t then v else f i, ?_, ?_⟩
    · intro i hi
      by_cases h : i = t
      · simp [h, hv]
      · simpa [h] using hf i (by omega)
    · intro i hi j hj hij
      by_cases h : i = t <;> by_cases h' : j = t
      · omega
      · simpa [h, h'] using (key j (by omega)).symm
      · simpa [h, h'] using key i (by omega)
      · simpa [h, h'] using hd i (by omega) j (by omega) hij

theorem high_card {V : Type*} [Fintype V] [DecidableEq V] (J : Finset (V × V))
    (g : V × V → V) (s : ℕ) :
    s * (univ.filter fun v => s < (J.filter fun p => g p = v).card).card ≤ J.card := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_univ _), mul_comm,
    ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum fun v hv => (mem_filter.mp hv).2.le).trans
    (sum_le_sum_of_subset (subset_univ _))

/-- The dominating graph can be placed on disjoint sets of vertices so that none of its
edges is a forbidden pair. The placement of the rows comes from Hall's theorem. -/
theorem place {n a r₀ s t h : ℕ} {F : Finset (Fin a × Fin a)}
    (hF : Dominates (fun w x => (w, x) ∈ F) r₀ s t) (hs : 0 < s)
    (J : Finset (Fin n × Fin n)) (hJ : 2 * J.card ≤ s * h)
    (hn : h + r₀ * (1 + s) + 2 * a + t * (s * s) + 1 ≤ n) :
    ∃ α β : Fin a ↪ Fin n, (∀ w x, α w ≠ β x) ∧ ∀ w x, (w, x) ∈ F → (α w, β x) ∉ J := by
  let Lo : Finset (Fin n) := univ.filter fun v =>
    (J.filter fun p => p.1 = v).card ≤ s ∧ (J.filter fun p => p.2 = v).card ≤ s
  have hLo : n ≤ Lo.card + h := by
    have h1 := high_card J Prod.fst s
    have h2 := high_card J Prod.snd s
    have h3 : (univ : Finset (Fin n)) ⊆ Lo ∪
        ((univ.filter fun v => s < (J.filter fun p => p.1 = v).card) ∪
          (univ.filter fun v => s < (J.filter fun p => p.2 = v).card)) := by
      intro v _
      simp only [Lo, mem_union, mem_filter, mem_univ, true_and]
      omega
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_univ, Fintype.card_fin] at h4
    have h5 := Nat.le_of_mul_le_mul_left ((by rw [Nat.mul_add]; omega) :
      s * ((univ.filter fun v => s < (J.filter fun p => p.1 = v).card).card +
          (univ.filter fun v => s < (J.filter fun p => p.2 = v).card).card) ≤ s * h) hs
    omega
  have hr : r₀ * (1 + s) = r₀ + r₀ * s := by ring
  obtain ⟨W, hWL, hW⟩ := exists_subset_card_eq (s := Lo) (n := r₀) (by omega)
  let NW := W.biUnion fun w => (J.filter fun p => p.1 = w).image Prod.snd
  have hNW : NW.card ≤ r₀ * s := by
    refine card_biUnion_le.trans ?_
    rw [← hW, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun w hw => card_image_le.trans (mem_filter.mp (hWL hw)).2.1
  obtain ⟨X, hXL, hX⟩ := exists_subset_card_eq (s := (Lo \ W) \ NW) (n := a) (by
    have h1 := le_card_sdiff NW (Lo \ W)
    have h2 := le_card_sdiff W Lo
    omega)
  let β : Fin a ↪ Fin n := (X.orderEmbOfFin hX).toEmbedding
  have hβ : ∀ x, β x ∈ X := fun x => X.orderEmbOfFin_mem hX x
  let B := (Lo \ W) \ X
  have hB : r₀ * s + 2 * a + t * (s * s) + 1 ≤ B.card + a := by
    have h1 := le_card_sdiff X (Lo \ W)
    have h2 := le_card_sdiff W Lo
    simp only [B]; omega
  let Γ : Fin a → Finset (Fin n) := fun w =>
    (B ∪ W).filter fun v => ∀ x, (w, x) ∈ F → (v, β x) ∉ J
  have hall : ∀ T : Finset (Fin a), T.card ≤ (T.biUnion Γ).card := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · simp
    by_cases hT : T.card ≤ r₀
    · rw [← hW] at hT
      refine hT.trans (card_le_card fun v hv => mem_biUnion.mpr ⟨w₀, hw₀,
        mem_filter.mpr ⟨mem_union_right _ hv, fun x _ hx => ?_⟩⟩)
      exact (mem_sdiff.mp (hXL (hβ x))).2 (mem_biUnion.mpr ⟨v, hv,
        mem_image.mpr ⟨_, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩)
    · by_contra hcon
      have hTa : T.card ≤ a := by simpa using card_le_univ T
      let N : Fin n → Finset (Fin a) := fun v => univ.filter fun x => (v, β x) ∈ J
      have hBlo : ∀ v ∈ B \ T.biUnion Γ, v ∈ Lo := fun v hv =>
        (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).1
      obtain ⟨f, hf, hd⟩ := disjoint_subfamily (s := s) (B \ T.biUnion Γ) N (by
          intro v hv
          refine le_trans ?_ (mem_filter.mp (hBlo v hv)).2.1
          refine card_le_card_of_injOn (fun x => (v, β x)) ?_ ?_
          · intro x hx
            exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
          · intro x _ y _ hxy
            exact β.injective (Prod.ext_iff.mp hxy).2)
        (by
          intro x
          have hx := (mem_sdiff.mp (mem_sdiff.mp (hXL (hβ x))).1).1
          refine le_trans ?_ (mem_filter.mp hx).2.2
          refine card_le_card_of_injOn (fun v => (v, β x)) ?_ ?_
          · intro v hv
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).2).2, rfl⟩
          · intro x _ y _ hxy
            exact (Prod.ext_iff.mp hxy).1) t (by
          have := le_card_sdiff (T.biUnion Γ) B
          omega)
      let S : Fin a → Option (Fin t) := fun x =>
        if h : ∃ i : Fin t, x ∈ N (f i) then some h.choose else none
      have hS : ∀ x i, S x = some i → x ∈ N (f i) := by
        intro x i hx
        by_cases h : ∃ i : Fin t, x ∈ N (f i)
        · simp only [S, h, dite_true] at hx
          rw [← Option.some.inj hx]; exact h.choose_spec
        · simp [S, h] at hx
      have hS' : ∀ x (i : Fin t), x ∈ N (f i) → S x = some i := by
        intro x i hx
        have h : ∃ i : Fin t, x ∈ N (f i) := ⟨i, hx⟩
        simp only [S, h, dite_true]
        congr 1
        by_contra hne
        exact disjoint_left.mp (hd _ h.choose.2 _ i.2 (fun h' => hne (Fin.ext h')))
          h.choose_spec hx
      obtain ⟨w, hw, i, hwi⟩ := hF T (by omega) S (by
        intro i
        have hv := hBlo _ (hf i i.2)
        refine (card_le_card (t := N (f i)) fun x hx => hS x i (mem_filter.mp hx).2).trans ?_
        refine le_trans ?_ (mem_filter.mp hv).2.1
        refine card_le_card_of_injOn (fun x => (f i, β x)) ?_ ?_
        · intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
        · intro x _ y _ hxy
          exact β.injective (Prod.ext_iff.mp hxy).2)
      obtain ⟨h1, h2⟩ := mem_sdiff.mp (hf i i.2)
      refine h2 (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_union_left _ h1, fun x hx hJx => ?_⟩⟩)
      exact hwi x (hS' x i (mem_filter.mpr ⟨mem_univ _, hJx⟩)) hx
  obtain ⟨α, hα, hαΓ⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective Γ).mp hall
  refine ⟨⟨α, hα⟩, β, ?_, fun w x hx => (mem_filter.mp (hαΓ w)).2 x hx⟩
  intro w x hwx
  have h1 := (mem_filter.mp (hαΓ w)).1
  change α w = β x at hwx
  rw [hwx] at h1
  rcases mem_union.mp h1 with h1 | h1
  · exact (mem_sdiff.mp h1).2 (hβ x)
  · exact (mem_sdiff.mp (mem_sdiff.mp (hXL (hβ x))).1).2 h1

/-- A fixed graph that some permutation moves away from any set of at most `M`
forbidden pairs. -/
theorem graph_pattern {n a r₀ s t h M : ℕ} {F : Finset (Fin a × Fin a)}
    (hF : Dominates (fun w x => (w, x) ∈ F) r₀ s t) (hs : 0 < s) (hM : 2 * M ≤ s * h)
    (hn : h + r₀ * (1 + s) + 2 * a + t * (s * s) + 1 ≤ n) :
    ∃ F' : Finset (Fin n × Fin n), F'.card = F.card ∧ (∀ p ∈ F', p.1 ≠ p.2) ∧
      ∀ J : Finset (Fin n × Fin n), J.card ≤ M →
        ∃ σ : Equiv.Perm (Fin n), ∀ p ∈ F', (σ p.1, σ p.2) ∉ J := by
  let ι : Fin a ⊕ Fin a ↪ Fin n :=
    finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (show a + a ≤ n by omega))
  let φ : Fin a × Fin a ↪ Fin n × Fin n :=
    ⟨fun p => (ι (.inl p.1), ι (.inr p.2)), by
      rintro ⟨u, v⟩ ⟨u', v'⟩ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      have h1 := ι.injective h1
      have h2 := ι.injective h2
      simp only [Sum.inl.injEq, Sum.inr.injEq] at h1 h2
      rw [h1, h2]⟩
  refine ⟨F.map φ, card_map _, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := mem_map.mp hp
    exact fun h => by simpa using ι.injective h
  · intro J hJ
    obtain ⟨α, β, hne, hF'⟩ := place hF hs J (by omega) hn
    obtain ⟨σ, hσ⟩ := exists_perm ι ⟨Sum.elim α β, by
      rintro (u | u) (v | v) huv
      · exact congrArg _ (α.injective huv)
      · exact (hne _ _ huv).elim
      · exact (hne _ _ huv.symm).elim
      · exact congrArg _ (β.injective huv)⟩
    refine ⟨σ, fun p hp => ?_⟩
    obtain ⟨⟨u, v⟩, hq, rfl⟩ := mem_map.mp hp
    change (σ (ι (.inl u)), σ (ι (.inr v))) ∉ J
    rw [hσ, hσ]
    exact hF' u v hq

/-! ### From pairs to hyperedges -/

/-- All sets of size `k + 2` that contain a pair of `F`. -/
noncomputable def lift {n : ℕ} (k : ℕ) (F : Finset (Fin n × Fin n)) : Family n :=
  (powersetCard (k + 2) univ).filter fun U => ∃ p ∈ F, p.1 ∈ U ∧ p.2 ∈ U

theorem lift_card {n k : ℕ} {F : Finset (Fin n × Fin n)} (hF : ∀ p ∈ F, p.1 ≠ p.2) :
    F.card * (n - 2).choose k ≤ (lift k F).card * ((k + 2) * (k + 2)) := by
  refine card_mul_le_card_mul (fun p U => p.1 ∈ U ∧ p.2 ∈ U) ?_ ?_
  · intro p hp
    have hc : ((univ : Finset (Fin n)) \ {p.1, p.2}).card = n - 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_pair (hF p hp)]; simp
    rw [← hc, ← card_powersetCard]
    have hd : ∀ T ∈ powersetCard k ((univ : Finset (Fin n)) \ {p.1, p.2}),
        Disjoint {p.1, p.2} T := fun T hT =>
      disjoint_sdiff.mono_right (mem_powersetCard.mp hT).1
    refine card_le_card_of_injOn (fun T => {p.1, p.2} ∪ T) ?_ ?_
    · intro T hT
      have h1 : ({p.1, p.2} ∪ T).card = k + 2 := by
        rw [card_union_of_disjoint (hd T hT), card_pair (hF p hp),
          (mem_powersetCard.mp hT).2, add_comm]
      simp only [bipartiteAbove, coe_filter, Set.mem_ofPred_eq, lift, mem_filter,
        mem_powersetCard, subset_univ, true_and, h1]
      exact ⟨⟨p, hp, by simp, by simp⟩, by simp, by simp⟩
    · intro T hT T' hT' h
      have h1 := congrArg (· \ {p.1, p.2}) h
      simpa only [union_sdiff_cancel_left (hd T hT), union_sdiff_cancel_left (hd T' hT')] using h1
  · intro U hU
    have hU' := (mem_powersetCard.mp (mem_filter.mp hU).1).2
    rw [← hU', ← card_product]
    refine card_le_card fun p hp => ?_
    have := (mem_filter.mp hp).2
    exact mem_product.mpr this

theorem lift_unavoidable {n k e M : ℕ} {F : Finset (Fin n × Fin n)}
    (hM : (n.choose (k + 2) - e) * ((k + 2) * (k + 2)) ≤ M)
    (hF : ∀ J : Finset (Fin n × Fin n), J.card ≤ M →
        ∃ σ : Equiv.Perm (Fin n), ∀ p ∈ F, (σ p.1, σ p.2) ∉ J) :
    unavoidable (k + 2) e (lift k F) := by
  refine ⟨fun U hU => (mem_powersetCard.mp (mem_filter.mp hU).1).2, fun H hH hHe => ?_⟩
  let G := powersetCard (k + 2) (univ : Finset (Fin n)) \ H
  have hG : G.card = n.choose (k + 2) - e := by
    rw [card_sdiff_of_subset (fun U hU => mem_powersetCard.mpr ⟨subset_univ _, hH U hU⟩), hHe]
    simp
  obtain ⟨σ, hσ⟩ := hF (G.biUnion fun U => U ×ˢ U) (by
    refine le_trans ?_ hM
    rw [← hG, ← smul_eq_mul, ← sum_const]
    refine card_biUnion_le.trans (sum_le_sum fun U hU => le_of_eq ?_)
    rw [card_product, (mem_powersetCard.mp (mem_sdiff.mp hU).1).2])
  refine ⟨σ, fun U hU => ?_⟩
  obtain ⟨hU1, p, hp, h1, h2⟩ := mem_filter.mp hU
  by_contra hcon
  refine hσ p hp (mem_biUnion.mpr ⟨U.image σ, mem_sdiff.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _, ?_⟩, hcon⟩, mem_product.mpr ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩⟩)
  rw [card_image_of_injective _ σ.injective]
  exact (mem_powersetCard.mp hU1).2

/-! ### Few missing edges: the choice of parameters -/

theorem tendsto_pow_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ ε) atTop atTop :=
  (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop

theorem log_le_pow {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n:ℝ) ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  have h1 : (0:ℝ) ≤ (n:ℝ) ^ ε := by positivity
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1] at hn
  exact (le_abs_self _).trans hn

theorem log_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

/-- The parameters of the dominating graph, expressed through the eighth root `u` of `n`. -/
theorem graph_step {n M : ℕ} {u : ℝ} (hu : u ^ 8 = n) (hu0 : 20000 ≤ u)
    (hl1 : 1 ≤ Real.log n) (hlu : Real.log n ≤ u)
    (hM1 : (n:ℝ) * Real.log n ≤ M) (hM2 : (M:ℝ) ≤ u ^ 9) :
    ∃ F' : Finset (Fin n × Fin n), (∀ p ∈ F', p.1 ≠ p.2) ∧
      (∀ J : Finset (Fin n × Fin n), J.card ≤ M →
        ∃ σ : Equiv.Perm (Fin n), ∀ p ∈ F', (σ p.1, σ p.2) ∉ J) ∧
      (n:ℝ) ^ 3 * Real.log n ≤ 262656 * M * F'.card := by
  have hupos : 0 < u := by linarith
  have hnu : u ≤ n := by
    rw [← hu]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hnR : (0:ℝ) < n := by linarith
  have hn16 : 16 ≤ n := by exact_mod_cast (show (16:ℝ) ≤ n by linarith)
  have hn0 : 0 < n := by omega
  have hMn : (n:ℝ) ≤ M := le_trans (by nlinarith) hM1
  have hMR : (0:ℝ) < M := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = 32 * (M / n + 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hsn : (s:ℝ) * n ≤ 64 * M := by
    have h1 : ((M / n : ℕ) : ℝ) * n ≤ M := by exact_mod_cast Nat.div_mul_le_self M n
    rw [hsdef]; push_cast; linarith
  have hsu : (s:ℝ) ≤ 64 * u := by
    refine le_of_mul_le_mul_right ?_ hnR
    calc _ ≤ _ := hsn
      _ ≤ 64 * u ^ 9 := by linarith
      _ = 64 * u * n := by rw [← hu]; ring
  have hsM : 2 * M ≤ s * (n / 8) := by
    have h1 : M < (M / n + 1) * n := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ M hn0
    have h2 : n ≤ 16 * (n / 8) := by omega
    calc 2 * M ≤ 2 * ((M / n + 1) * n) := by omega
      _ ≤ 2 * ((M / n + 1) * (16 * (n / 8))) := by gcongr
      _ = s * (n / 8) := by rw [hsdef]; ring
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = ⌈u ^ 6⌉₊ := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = ⌈u ^ 5⌉₊ := ⟨_, rfl⟩
  have hr1 : u ^ 6 ≤ r₀ := hr₀ ▸ Nat.le_ceil _
  have ht1 : u ^ 5 ≤ t := htd ▸ Nat.le_ceil _
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hr2 : (r₀:ℝ) ≤ 2 * u ^ 6 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u ^ 6 by positivity)
    have h1 : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    rw [hr₀]; linarith
  have ht2 : (t:ℝ) ≤ 2 * u ^ 5 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u ^ 5 by positivity)
    have h1 : 1 ≤ u ^ 5 := one_le_pow₀ hu1
    rw [htd]; linarith
  have hsp : n / 8 + r₀ * (1 + s) + 2 * (n / 8) + t * (s * s) + 1 ≤ n := by
    have h1 : ((r₀ * (1 + s) + t * (s * s) + 1 : ℕ) : ℝ) ≤ n / 2 := by
      push_cast
      calc (r₀:ℝ) * (1 + s) + t * (s * s) + 1
          ≤ (2 * u ^ 6) * (u + 64 * u) + (2 * u ^ 5) * ((64 * u) * (64 * u)) + u ^ 7 := by
            gcongr
            exact one_le_pow₀ hu1
        _ = 8323 * u ^ 7 := by ring
        _ ≤ (u / 2) * u ^ 7 := by gcongr; linarith
        _ = n / 2 := by rw [← hu]; ring
    have h2 : 2 * (r₀ * (1 + s) + t * (s * s) + 1) ≤ n := by
      have : (2:ℝ) * ((r₀ * (1 + s) + t * (s * s) + 1 : ℕ) : ℝ) ≤ n := by linarith
      exact_mod_cast this
    omega
  -- the number of colours
  obtain ⟨L, hLd⟩ : ∃ L, L = ⌈16 * (s:ℝ) / Real.log n⌉₊ := ⟨_, rfl⟩
  have hlpos : 0 < Real.log n := by linarith
  have hsR : (0:ℝ) < s := by exact_mod_cast hs0
  have hL0 : 0 < L := by rw [hLd]; exact Nat.ceil_pos.mpr (by positivity)
  have hLR : (0:ℝ) < L := by exact_mod_cast hL0
  have hL1 : 16 * (s:ℝ) ≤ L * Real.log n := by
    rw [← div_le_iff₀ hlpos, hLd]; exact Nat.le_ceil _
  have hL2 : (L:ℝ) * Real.log n ≤ 16 * s + Real.log n := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 16 * (s:ℝ) / Real.log n by positivity)).le
    rw [← hLd] at this
    have h := mul_le_mul_of_nonneg_right this hlpos.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hlpos.ne'] at h
  have hx : u⁻¹ ≤ (1 - 1 / ((L + 1 : ℕ):ℝ)) ^ s := by
    have h1 : Real.exp (-(1 / (L:ℝ))) ≤ 1 - 1 / ((L + 1 : ℕ):ℝ) := by
      have h2 := Real.add_one_le_exp (1 / (L:ℝ))
      rw [Real.exp_neg]
      have h3 : 1 - 1 / ((L + 1 : ℕ):ℝ) = (1 / (L:ℝ) + 1)⁻¹ := by push_cast; field_simp; ring
      rw [h3]
      exact inv_anti₀ (by positivity) h2
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 s)
    rw [← Real.exp_nat_mul]
    have h4 : u⁻¹ = Real.exp (-(Real.log n / 8)) := by
      rw [Real.exp_neg]
      congr 1
      rw [← hu, Real.log_pow]
      push_cast
      rw [mul_div_cancel_left₀ _ (by norm_num), Real.exp_log hupos]
    rw [h4]
    apply Real.exp_le_exp.mpr
    have h5 : (s:ℝ) * (1 / L) ≤ Real.log n / 16 := by
      rw [mul_one_div, div_le_iff₀ hLR]; linarith
    linarith
  have hsmall : ((L + 1 : ℕ) : ℝ) * 2 ^ (n / 8) * ((t:ℝ) + 1) ^ (n / 8) *
      (1 - (1 - 1 / ((L + 1 : ℕ):ℝ)) ^ s) ^ (r₀ * t) < 1 := by
    have hn2 : u ^ 2 ≤ n := by rw [← hu]; exact pow_le_pow_right₀ hu1 (by norm_num)
    have hn6 : u ^ 6 ≤ n := by rw [← hu]; exact pow_le_pow_right₀ hu1 (by norm_num)
    have hK : ((L + 1 : ℕ) : ℝ) ≤ n := by
      push_cast
      have h1 : (L:ℝ) ≤ L * Real.log n := le_mul_of_one_le_right hLR.le hl1
      nlinarith
    have ht3 : (t:ℝ) + 1 ≤ n := by
      have h1 : 1 ≤ u ^ 5 := one_le_pow₀ hu1
      calc _ ≤ 3 * u ^ 5 := by linarith
        _ ≤ u * u ^ 5 := by gcongr; linarith
        _ = u ^ 6 := by ring
        _ ≤ _ := hn6
    have h2n : (2:ℝ) ≤ n := by linarith
    have hcount : ((L + 1 : ℕ) : ℝ) * 2 ^ (n / 8) * ((t:ℝ) + 1) ^ (n / 8) ≤
        Real.exp (u ^ 8 * Real.log n) := by
      calc _ ≤ (n:ℝ) * n ^ (n / 8) * n ^ (n / 8) := by gcongr
        _ = (n:ℝ) ^ (1 + n / 8 + n / 8) := by rw [pow_add, pow_add, pow_one]
        _ ≤ (n:ℝ) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
        _ = _ := by rw [hu, Real.exp_nat_mul, Real.exp_log hnR]
    have hx1 : 0 ≤ 1 - (1 - 1 / ((L + 1 : ℕ):ℝ)) ^ s := by
      rw [sub_nonneg]
      refine pow_le_one₀ ?_ ?_
      · rw [sub_nonneg, div_le_one (by positivity)]; push_cast; linarith
      · have : 0 < 1 / ((L + 1 : ℕ):ℝ) := by positivity
        linarith
    have hpow : (1 - (1 - 1 / ((L + 1 : ℕ):ℝ)) ^ s) ^ (r₀ * t) ≤ Real.exp (-(u ^ 10)) := by
      have h1 : 1 - (1 - 1 / ((L + 1 : ℕ):ℝ)) ^ s ≤ Real.exp (-u⁻¹) := by
        have := Real.add_one_le_exp (-u⁻¹)
        linarith
      refine (pow_le_pow_left₀ hx1 h1 _).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h2 : u ^ 11 ≤ ((r₀ * t : ℕ) : ℝ) := by
        push_cast
        calc u ^ 11 = u ^ 6 * u ^ 5 := by ring
          _ ≤ _ := by gcongr
      have h3 := mul_le_mul_of_nonneg_right h2 (inv_pos.mpr hupos).le
      have h4 : u ^ 11 * u⁻¹ = u ^ 10 := by field_simp
      linarith
    calc _ ≤ Real.exp (u ^ 8 * Real.log n) * Real.exp (-(u ^ 10)) :=
          mul_le_mul hcount hpow (pow_nonneg hx1 _) (Real.exp_pos _).le
      _ = Real.exp (u ^ 8 * (Real.log n - u ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 := by
        rw [Real.exp_lt_one_iff]
        apply mul_neg_of_pos_of_neg (by positivity)
        nlinarith
  obtain ⟨F, hF1, hF2⟩ := exists_dominating (a := n / 8) (K := L + 1) (r₀ := r₀) (s := s)
    (t := t) (Nat.succ_pos L) hsmall
  obtain ⟨F', h1, h2, h3⟩ := graph_pattern hF2 hs0 hsM hsp
  refine ⟨F', h2, h3, ?_⟩
  rw [h1]
  have hF1' : (((n / 8 : ℕ):ℝ)) * ((n / 8 : ℕ):ℝ) ≤ (L + 1) * F.card := by exact_mod_cast hF1
  have ha : (n:ℝ) / 16 ≤ ((n / 8 : ℕ):ℝ) := by
    have : (n:ℝ) ≤ 16 * ((n / 8 : ℕ):ℝ) := by exact_mod_cast (show n ≤ 16 * (n / 8) by omega)
    linarith
  have h4 : ((n:ℝ) / 16) * (n / 16) ≤ (L + 1) * F.card :=
    (mul_le_mul ha ha (by positivity) (by positivity)).trans hF1'
  have h5 : ((L:ℝ) + 1) * Real.log n * n ≤ 1026 * M := by nlinarith
  calc (n:ℝ) ^ 3 * Real.log n = 256 * ((n / 16) * (n / 16)) * (Real.log n * n) := by ring
    _ ≤ 256 * ((L + 1) * F.card) * (Real.log n * n) := by gcongr
    _ = 256 * (((L:ℝ) + 1) * Real.log n * n) * F.card := by ring
    _ ≤ 256 * (1026 * M) * F.card := by gcongr
    _ = _ := by ring

/-- The lower estimate when `(k+2)^2` times the number of missing edges is at most `n^(9/8)`. -/
theorem few_missing (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ e ≤ n.choose (k + 2),
    (((n.choose (k + 2) - e) * ((k + 2) * (k + 2)) : ℕ) : ℝ) ≤ (n:ℝ) ^ (9 / 8 : ℝ) →
    ∃ P : Family n, unavoidable (k + 2) e P ∧
      c * estimate n (k + 2) (n.choose (k + 2) - e) ≤ P.card := by
  let D : ℝ := 262656 * (UnavoidableEstimates.Q k * 2 ^ k) * ((k + 2) * (k + 2))
  have hQ := UnavoidableEstimates.Q_pos k
  have hD : 0 < D := by positivity
  let R : ℝ := (k + 2) * (k + 2)
  have hR : 1 ≤ R := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [R]; nlinarith
  refine ⟨1 / (2 * R * D), by positivity, ?_⟩
  filter_upwards [(tendsto_pow_atTop (show (0:ℝ) < 1 / 8 by norm_num)).eventually
      (eventually_ge_atTop 20000), log_ge 1, log_le_pow (show (0:ℝ) < 1 / 16 by norm_num),
    eventually_ge_atTop (4 * k + 4)] with n hu hl1 hlu hnk e _ hm
  set m := n.choose (k + 2) - e with hmd
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu8 : ((n:ℝ) ^ (1 / 8 : ℝ)) ^ 8 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  have hu9 : ((n:ℝ) ^ (1 / 8 : ℝ)) ^ 9 = (n:ℝ) ^ (9 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  have hv2 : ((n:ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (n:ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  set u := (n:ℝ) ^ (1 / 8 : ℝ) with hud
  set v := (n:ℝ) ^ (1 / 16 : ℝ) with hvd
  have hv0 : 0 < v := by positivity
  have hv100 : 100 ≤ v := by nlinarith
  have hlogu : Real.log n ≤ u / 100 := by nlinarith
  have hnl1 : (1:ℝ) ≤ n * Real.log n := by nlinarith
  obtain ⟨M, hMd⟩ : ∃ M, M = max (m * ((k + 2) * (k + 2))) ⌈(n:ℝ) * Real.log n⌉₊ := ⟨_, rfl⟩
  have hceil : (⌈(n:ℝ) * Real.log n⌉₊ : ℝ) ≤ 2 * (n * Real.log n) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ) * Real.log n by positivity)
    linarith
  have hM1 : (n:ℝ) * Real.log n ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast hMd ▸ le_max_right _ _)
  have hM2 : (M:ℝ) ≤ u ^ 9 := by
    rw [hMd, Nat.cast_max]
    refine max_le (hu9 ▸ hm) (hceil.trans ?_)
    calc 2 * (n * Real.log n) ≤ 2 * (n * (u / 100)) := by gcongr
      _ ≤ u ^ 8 * u := by
        rw [← hu8]
        have : 0 ≤ u ^ 8 * u := by positivity
        linarith
      _ = _ := by ring
  obtain ⟨F, hF1, hF2, hF3⟩ := graph_step hu8 hu hl1 (by linarith) hM1 hM2
  refine ⟨lift k F, lift_unavoidable (hMd ▸ le_max_left _ _) hF2, ?_⟩
  have hcard : (F.card : ℝ) * (n - 2).choose k ≤ (lift k F).card * R := by
    simp only [R]; exact_mod_cast lift_card (k := k) hF1
  have hch : (n:ℝ) ^ k ≤ UnavoidableEstimates.Q k * 2 ^ k * (n - 2).choose k := by
    have h1 := UnavoidableEstimates.choose_lower (r := k) (n := n - 2) (by omega)
    have h2 : (n:ℝ) ≤ 2 * ((n - 2 : ℕ):ℝ) := by exact_mod_cast (show n ≤ 2 * (n - 2) by omega)
    calc (n:ℝ) ^ k ≤ (2 * ((n - 2 : ℕ):ℝ)) ^ k := pow_le_pow_left₀ hnR.le h2 k
      _ = 2 ^ k * ((n - 2 : ℕ):ℝ) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (UnavoidableEstimates.Q k * (n - 2).choose k) := by gcongr
      _ = _ := by ring
  have hMpos : (0:ℝ) < M := by linarith
  have hmain : (n:ℝ) ^ (k + 3) * Real.log n ≤ D * M * (lift k F).card := by
    calc (n:ℝ) ^ (k + 3) * Real.log n = (n ^ 3 * Real.log n) * n ^ k := by ring
      _ ≤ (262656 * M * F.card) * (UnavoidableEstimates.Q k * 2 ^ k * (n - 2).choose k) := by
        gcongr
      _ = 262656 * M * (UnavoidableEstimates.Q k * 2 ^ k) * (F.card * (n - 2).choose k) := by ring
      _ ≤ 262656 * M * (UnavoidableEstimates.Q k * 2 ^ k) * ((lift k F).card * R) := by gcongr
      _ = _ := by simp only [D, R]; ring
  have hest0 : 0 ≤ estimate n (k + 2) m := by
    unfold estimate; split_ifs <;> positivity
  have hest : estimate n (k + 2) m * M ≤ 2 * R * ((n:ℝ) ^ (k + 3) * Real.log n) := by
    have hle : estimate n (k + 2) m ≤ (n:ℝ) ^ (k + 2) := by
      unfold estimate; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hX : 0 ≤ (n:ℝ) ^ (k + 3) * Real.log n := by positivity
    rcases le_total (m * ((k + 2) * (k + 2))) ⌈(n:ℝ) * Real.log n⌉₊ with h | h
    · rw [max_eq_right h] at hMd
      calc estimate n (k + 2) m * M ≤ (n:ℝ) ^ (k + 2) * (2 * (n * Real.log n)) := by
            rw [hMd]; gcongr
        _ = 2 * 1 * ((n:ℝ) ^ (k + 3) * Real.log n) := by ring
        _ ≤ _ := by gcongr
    · rw [max_eq_left h] at hMd
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_mul] at hMd
        rw [hMd] at hMpos
        simp at hMpos
      have hmR : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have h2 : estimate n (k + 2) m ≤ (n:ℝ) ^ (k + 3) * Real.log n / m := by
        unfold estimate; rw [ite_eq_right hm0]; exact min_le_right _ _
      calc estimate n (k + 2) m * M ≤ ((n:ℝ) ^ (k + 3) * Real.log n / m) * (m * R) := by
            rw [hMd]; push_cast; gcongr
        _ = R * ((n:ℝ) ^ (k + 3) * Real.log n) := by field_simp
        _ ≤ _ := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right (hest.trans ?_) hMpos
  calc _ ≤ 2 * R * (D * M * (lift k F).card) := by gcongr
    _ = _ := by ring

/-! ### One copy avoiding many missing edges -/

theorem choose_identity {ν z k : ℕ} (hk : k ≤ z) (hz : z ≤ ν) :
    ν.choose (k + 2) * ((k + 2) * (k + 1) * (ν - 2 - k).choose (z - k)) =
      ν.choose z * (z.choose k * ((ν - z) * (ν - z - 1))) := by
  have h1 : ν.choose z * z.choose k = ν.choose k * (ν - k).choose (z - k) := Nat.choose_mul hk
  have h2 : ν.choose (k + 2) * ((k + 2) * (k + 1)) =
      ν.choose k * ((ν - k) * (ν - k - 1)) := by
    have a := Nat.choose_succ_right_eq ν (k + 1)
    have b := Nat.choose_succ_right_eq ν k
    calc _ = (ν.choose (k + 1 + 1) * (k + 1 + 1)) * (k + 1) := by ring
      _ = (ν.choose (k + 1) * (k + 1)) * (ν - (k + 1)) := by rw [a]; ring
      _ = _ := by rw [b, Nat.sub_sub]; ring
  obtain ⟨N, hN⟩ : ∃ N, N = ν - k := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = z - k := ⟨_, rfl⟩
  have h3 : (N * (N - 1)) * (N - 2).choose j = N.choose j * ((N - j) * (N - j - 1)) := by
    match N with
    | 0 => simp
    | 1 => cases j <;> simp
    | N + 2 =>
      have a := Nat.choose_mul_succ_eq (N + 1) j
      have b := Nat.choose_mul_succ_eq N j
      have c : N + 2 - j - 1 = N + 1 - j := by omega
      rw [c]
      calc _ = (N.choose j * (N + 1)) * (N + 1 + 1) := by simp; ring
        _ = ((N + 1).choose j * (N + 1 + 1)) * (N + 1 - j) := by rw [b]; ring
        _ = _ := by rw [a]; ring
  rw [show ν - 2 - k = N - 2 by omega, ← hj]
  rw [← hN] at h1 h2
  rw [← hj] at h1
  rw [show ν - z = N - j by omega]
  calc _ = (ν.choose (k + 2) * ((k + 2) * (k + 1))) * (N - 2).choose j := by ring
    _ = ν.choose k * ((N * (N - 1)) * (N - 2).choose j) := by rw [h2]; ring
    _ = (ν.choose k * N.choose j) * ((N - j) * (N - j - 1)) := by rw [h3]; ring
    _ = _ := by rw [← h1]; ring

section Copy
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The ordered pairs outside `A` that some `k` elements of `A` complete to a member of `G`. -/
noncomputable def badPairs (k : ℕ) (G : Finset (Finset α)) (A : Finset α) : Finset (α × α) :=
  univ.filter fun p => p.1 ∉ A ∧ p.2 ∉ A ∧ p.1 ≠ p.2 ∧
    ∃ T ⊆ A, T.card = k ∧ insert p.1 (insert p.2 T) ∈ G

/-- Averaging over all sets `A` of size `z`. -/
theorem exists_core {k z : ℕ} (G : Finset (Finset α)) (hG : ∀ U ∈ G, U.card = k + 2)
    (hk : k ≤ z) (hz : z ≤ Fintype.card α) :
    ∃ A : Finset α, A.card = z ∧ (badPairs k G A).card * (Fintype.card α).choose (k + 2) ≤
      G.card * (z.choose k * ((Fintype.card α - z) * (Fintype.card α - z - 1))) := by
  set ν := Fintype.card α with hν
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ν.choose z := Nat.choose_pos hz
  have hsum : ∑ A ∈ powersetCard z (univ : Finset α), (badPairs k G A).card ≤
      G.card * ((k + 2) * (k + 1) * (ν - 2 - k).choose (z - k)) := by
    let t := G.sigma fun U => U.offDiag
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := powersetCard z (univ : Finset α)) (t := t)
      (fun A q => q.2.1 ∉ A ∧ q.2.2 ∉ A ∧ q.1 \ {q.2.1, q.2.2} ⊆ A)
    have h2 : ∀ A ∈ powersetCard z (univ : Finset α), (badPairs k G A).card ≤
        (bipartiteAbove (fun (A : Finset α) (q : (_ : Finset α) × (α × α)) =>
          q.2.1 ∉ A ∧ q.2.2 ∉ A ∧ q.1 \ {q.2.1, q.2.2} ⊆ A) t A).card := by
      intro A _
      refine le_trans (card_le_card (t := (bipartiteAbove (fun (A : Finset α)
        (q : (_ : Finset α) × (α × α)) =>
          q.2.1 ∉ A ∧ q.2.2 ∉ A ∧ q.1 \ {q.2.1, q.2.2} ⊆ A) t A).image Sigma.snd) ?_)
          card_image_le
      rintro ⟨x, y⟩ hp
      obtain ⟨hx, hy, hne, T, hT, _, hTG⟩ := (mem_filter.mp hp).2
      refine mem_image.mpr ⟨⟨_, (x, y)⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨hTG, ?_⟩, hx, hy, ?_⟩, rfl⟩
      · simp only at hne
        simp [mem_offDiag, hne]
      · intro w hw
        simp only [mem_sdiff, mem_insert, mem_singleton] at hw
        exact hT (by tauto)
    refine (sum_le_sum h2).trans (h1.trans_le ?_)
    have h3 : ∀ q ∈ t, (bipartiteBelow (fun (A : Finset α) (q : (_ : Finset α) × (α × α)) =>
          q.2.1 ∉ A ∧ q.2.2 ∉ A ∧ q.1 \ {q.2.1, q.2.2} ⊆ A)
          (powersetCard z (univ : Finset α)) q).card ≤ (ν - 2 - k).choose (z - k) := by
      rintro ⟨U, x, y⟩ hq
      obtain ⟨hU, hxy⟩ := mem_sigma.mp hq
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
      have hp : ({x, y} : Finset α) ⊆ U := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hx
        · rw [mem_singleton.mp hw]; exact hy
      have hUc : (U \ ({x, y} : Finset α)).card = k := by
        rw [card_sdiff_of_subset hp, card_pair hne, hG U hU]; rfl
      have hSc : ((univ : Finset α) \ {x, y}).card = ν - 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_pair hne, card_univ]
      have hsub : U \ ({x, y} : Finset α) ⊆ (univ : Finset α) \ ({x, y} : Finset α) :=
        sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
      have := UnavoidableUpper.containing _ _ hsub z
      rw [hUc, hSc] at this
      refine le_trans (card_le_card
        (t := (((univ : Finset α) \ ({x, y} : Finset α)).powersetCard z).filter
          fun T => U \ ({x, y} : Finset α) ⊆ T) ?_) (le_trans (le_of_eq (by congr!)) this)
      intro A hA
      obtain ⟨hA1, hxA, hyA, hsubA⟩ := mem_filter.mp hA
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, (mem_powersetCard.mp hA1).2⟩, hsubA⟩
      intro w hw
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hxA (h ▸ hw), fun h => hyA (h ▸ hw)⟩
    refine (sum_le_sum h3).trans ?_
    rw [sum_const, smul_eq_mul, card_sigma]
    have h4 : ∑ U ∈ G, U.offDiag.card = G.card * ((k + 2) * (k + 1)) := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun U hU => ?_
      rw [offDiag_card, hG U hU, ← Nat.mul_sub_one]; rfl
    rw [h4]
    exact le_of_eq (by ring)
  have hlt : ∑ _A ∈ powersetCard z (univ : Finset α),
      G.card * (z.choose k * ((ν - z) * (ν - z - 1))) <
      ∑ A ∈ powersetCard z (univ : Finset α), (badPairs k G A).card * ν.choose (k + 2) := by
    refine sum_lt_sum_of_nonempty ?_ fun A hA => hcon A (mem_powersetCard.mp hA).2
    rw [← card_pos, card_powersetCard, card_univ]; exact hpos
  rw [sum_const, card_powersetCard, card_univ, smul_eq_mul, ← sum_mul] at hlt
  have := hlt.trans_le (Nat.mul_le_mul_right _ hsum)
  refine this.ne ?_
  calc _ = G.card * (ν.choose z * (z.choose k * ((ν - z) * (ν - z - 1)))) := by ring
    _ = G.card * (ν.choose (k + 2) * ((k + 2) * (k + 1) * (ν - 2 - k).choose (z - k))) := by
      rw [choose_identity hk hz]
    _ = _ := by ring

theorem choose_ratio_lower {d v s : ℕ} (hd : d ≤ v) :
    ∀ j ≤ s, (d - s) ^ j * v.choose j ≤ (v - s) ^ j * d.choose j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hr : (d - s) * (v - j) ≤ (v - s) * (d - j) := by
      rcases le_total d s with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [show j + 1 + c + a - (j + 1 + c) = a by omega,
          show j + 1 + c + a + b - j = 1 + c + a + b by omega,
          show j + 1 + c + a + b - (j + 1 + c) = a + b by omega,
          show j + 1 + c + a - j = 1 + c + a by omega]
        nlinarith [Nat.zero_le (b * c)]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
    calc _ = ((d - s) ^ j * (d - s)) * (v.choose (j + 1) * (j + 1)) := by
          rw [pow_succ, Nat.succ_eq_add_one]; ring
      _ = ((d - s) ^ j * v.choose j) * ((d - s) * (v - j)) := by
        rw [Nat.choose_succ_right_eq]; ring
      _ ≤ ((v - s) ^ j * d.choose j) * ((v - s) * (d - j)) :=
        Nat.mul_le_mul (ih (by omega)) hr
      _ = ((v - s) ^ j * (v - s)) * (d.choose (j + 1) * (j + 1)) := by
        rw [Nat.choose_succ_right_eq]; ring
      _ = _ := by rw [pow_succ, Nat.succ_eq_add_one]; ring

/-- A set of `s` vertices with many common good neighbours. The density `P` of the bad pairs
may be any positive number up to `1 - 2 θ`; the proportion of common neighbours is at least
`θ / 2 * exp (-(8 P s / θ))`. -/
theorem common_neighbours (V : Finset α) (Q : Finset (α × α)) (hQ : Q ⊆ V ×ˢ V) {P θ : ℝ}
    {s : ℕ} (hV : 0 < V.card) (hP0 : 0 < P) (hθ : 0 < θ) (hP : P ≤ 1 - 2 * θ)
    (hQc : (Q.card : ℝ) ≤ P * V.card ^ 2) (hs : (s:ℝ) ≤ θ * V.card / 4) :
    ∃ B ⊆ V, B.card = s ∧ θ / 2 * V.card * Real.exp (-(8 * P * s / θ)) ≤
      (V.filter fun y => ∀ x ∈ B, (x, y) ∉ Q).card := by
  set v := V.card with hv
  have hvR : (0:ℝ) < v := by exact_mod_cast hV
  have hθ1 : θ ≤ 1 / 2 := by linarith
  have hsv : s ≤ v := by
    have : (s:ℝ) ≤ v := hs.trans (by nlinarith)
    exact_mod_cast this
  let b : α → ℕ := fun y => (V.filter fun x => (x, y) ∈ Q).card
  let d : α → ℕ := fun y => (V.filter fun x => (x, y) ∉ Q).card
  have hbd : ∀ y, b y + d y = v := fun y => card_filter_add_card_filter_not _
  have hbQ : ∑ y ∈ V, b y = Q.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := V)
      (fun p hp => (mem_product.mp (hQ hp)).2)]
    refine sum_congr rfl fun y _ => ?_
    refine card_nbij' (fun x => (x, y)) Prod.fst ?_ ?_ ?_ ?_
    · intro x hx; simpa using (mem_filter.mp hx).2
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨(mem_product.mp (hQ h1)).1, ?_⟩
      rw [← h2]; exact h1
    · intro x _; rfl
    · intro p hp
      rw [← (mem_filter.mp hp).2]
  let Y := V.filter fun y => (b y : ℝ) ≤ (1 + θ) * P * v
  have hY : θ / 2 * v ≤ Y.card := by
    have h1 : ((V.filter fun y => ¬ (b y : ℝ) ≤ (1 + θ) * P * v).card : ℝ) *
        ((1 + θ) * P * v) ≤ P * v ^ 2 := by
      calc _ = ∑ _y ∈ V.filter fun y => ¬ (b y : ℝ) ≤ (1 + θ) * P * v, (1 + θ) * P * v := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ V.filter fun y => ¬ (b y : ℝ) ≤ (1 + θ) * P * v, (b y : ℝ) :=
            sum_le_sum fun y hy => (not_le.mp (mem_filter.mp hy).2).le
        _ ≤ ∑ y ∈ V, (b y : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
        _ = Q.card := by exact_mod_cast hbQ
        _ ≤ _ := hQc
    have h2 : (Y.card : ℝ) + (V.filter fun y => ¬ (b y : ℝ) ≤ (1 + θ) * P * v).card = v := by
      exact_mod_cast card_filter_add_card_filter_not (s := V) (fun y => (b y : ℝ) ≤ (1 + θ) * P * v)
    set c := ((V.filter fun y => ¬ (b y : ℝ) ≤ (1 + θ) * P * v).card : ℝ)
    have h3 : c * (1 + θ) ≤ v := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hP0 hvR)
      calc _ = c * ((1 + θ) * P * v) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have h4 : v * 1 ≤ (v:ℝ) * ((1 - θ / 2) * (1 + θ)) := by
      gcongr; nlinarith
    have h5 : c ≤ v * (1 - θ / 2) := by
      refine le_of_mul_le_mul_right (h3.trans ?_) (show 0 < 1 + θ by linarith)
      linarith
    linarith
  have hd : ∀ y ∈ Y, Real.exp (-(8 * P * s / θ)) * v.choose s ≤ (d y).choose s := by
    intro y hy
    have hby := (mem_filter.mp hy).2
    have hdv : d y ≤ v := by have := hbd y; omega
    have hbR : (b y : ℝ) + d y = v := by exact_mod_cast hbd y
    have hvs : (1 - θ / 4) * v ≤ (v:ℝ) - s := by linarith
    have hvs0 : 0 < (v:ℝ) - s := lt_of_lt_of_le (mul_pos (by linarith) hvR) hvs
    have hsd : s ≤ d y := by
      have : (s:ℝ) ≤ d y := by
        have : (1 + θ) * P * v ≤ (1 + θ) * (1 - 2 * θ) * v := by gcongr
        nlinarith
      exact_mod_cast this
    have hrat := choose_ratio_lower (s := s) hdv s le_rfl
    have hrat' : ((d y:ℝ) - s) ^ s * v.choose s ≤ ((v:ℝ) - s) ^ s * (d y).choose s := by
      rw [← Nat.cast_sub hsd, ← Nat.cast_sub hsv]; exact_mod_cast hrat
    set u := (b y : ℝ) / (v - s) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 - θ / 2 := by
      rw [hu, div_le_iff₀ hvs0]
      calc (b y : ℝ) ≤ (1 + θ) * P * v := hby
        _ ≤ (1 + θ) * (1 - 2 * θ) * v := by gcongr
        _ ≤ ((1 - θ / 2) * (1 - θ / 4)) * v :=
          mul_le_mul_of_nonneg_right (by nlinarith) hvR.le
        _ = (1 - θ / 2) * ((1 - θ / 4) * v) := by ring
        _ ≤ _ := by gcongr; linarith
    have hu2 : u ≤ 4 * P := by
      rw [hu, div_le_iff₀ hvs0]
      calc (b y : ℝ) ≤ (1 + θ) * P * v := hby
        _ ≤ (4 * (1 - θ / 4)) * P * v := by gcongr; linarith
        _ = 4 * P * ((1 - θ / 4) * v) := by ring
        _ ≤ _ := by gcongr
    have h1u : 0 < 1 - u := by linarith
    have hexp : Real.exp (-(8 * P / θ)) ≤ 1 - u := by
      have h1 := Real.add_one_le_exp (u / (1 - u))
      have h2 : u / (1 - u) + 1 = (1 - u)⁻¹ := by field_simp; ring
      rw [h2] at h1
      have h3 : u / (1 - u) ≤ 8 * P / θ := by
        rw [div_le_div_iff₀ h1u hθ]
        have : θ / 2 ≤ 1 - u := by linarith
        nlinarith
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ h1u (h1.trans (Real.exp_le_exp.mpr h3))
    have h1u' : 1 - u = ((d y:ℝ) - s) / (v - s) := by
      rw [hu, eq_div_iff hvs0.ne', sub_mul, div_mul_cancel₀ _ hvs0.ne']; linarith
    calc _ = Real.exp (-(8 * P / θ)) ^ s * v.choose s := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (1 - u) ^ s * v.choose s := by
        gcongr
      _ ≤ _ := by
        rw [h1u', div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hvs0 s)]
        linarith
  by_contra hcon
  push Not at hcon
  have hcount : ∑ B ∈ powersetCard s V, (V.filter fun y => ∀ x ∈ B, (x, y) ∉ Q).card =
      ∑ y ∈ V, (d y).choose s := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := powersetCard s V) (t := V) (fun B y => ∀ x ∈ B, (x, y) ∉ Q)
    refine h1.trans (sum_congr rfl fun y _ => ?_)
    rw [← card_powersetCard]
    congr 1
    ext B
    simp only [bipartiteBelow, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun x hx => mem_filter.mpr ⟨h1 hx, h3 x hx⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun x hx => (mem_filter.mp (h1 hx)).1, h2⟩, fun x hx => (mem_filter.mp (h1 hx)).2⟩
  have hlt : ∑ B ∈ powersetCard s V, ((V.filter fun y => ∀ x ∈ B, (x, y) ∉ Q).card : ℝ) <
      ∑ _B ∈ powersetCard s V, θ / 2 * v * Real.exp (-(8 * P * s / θ)) := by
    refine sum_lt_sum_of_nonempty ?_ fun B hB =>
      hcon B (mem_powersetCard.mp hB).1 (mem_powersetCard.mp hB).2
    rw [← card_pos, card_powersetCard]; exact Nat.choose_pos hsv
  rw [sum_const, card_powersetCard, nsmul_eq_mul, ← Nat.cast_sum, hcount, Nat.cast_sum] at hlt
  have hge : (Y.card : ℝ) * (Real.exp (-(8 * P * s / θ)) * v.choose s) ≤
      ∑ y ∈ V, ((d y).choose s : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum hd).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _))
  have h6 := mul_le_mul_of_nonneg_right hY
    (show 0 ≤ Real.exp (-(8 * P * s / θ)) * v.choose s by positivity)
  linarith

/-- An edge of the pattern: `k` vertices of the first part and one vertex of each other part. -/
def edge {z s t : ℕ} (T : Finset (Fin z)) (x : Fin s) (y : Fin t) :
    Finset (Fin z ⊕ Fin s ⊕ Fin t) :=
  T.disjSum (({x} : Finset (Fin s)).disjSum {y})

/-- One copy of the pattern that contains no member of `G`. -/
theorem exists_copy {k z s t : ℕ} (G : Finset (Finset α)) (hG : ∀ U ∈ G, U.card = k + 2)
    (hk : k ≤ z) (hz : z < Fintype.card α) (hk2 : k + 2 ≤ Fintype.card α) {p θ : ℝ}
    (hp0 : 0 ≤ p) (hp : (G.card : ℝ) ≤ p * (Fintype.card α).choose (k + 2)) (hθ : 0 < θ)
    (hP : p * z.choose k + 1 / ((Fintype.card α - z : ℕ) : ℝ) ≤ 1 - 2 * θ)
    (hs : (s:ℝ) ≤ θ * (Fintype.card α - z : ℕ) / 4)
    (ht : (t:ℝ) ≤ θ / 2 * (Fintype.card α - z : ℕ) *
      Real.exp (-(8 * (p * z.choose k + 1 / ((Fintype.card α - z : ℕ) : ℝ)) * s / θ))) :
    ∃ g : (Fin z ⊕ Fin s ⊕ Fin t) ↪ α, ∀ T : Finset (Fin z), T.card = k → ∀ x y,
      (edge T x y).map g ∉ G := by
  set ν := Fintype.card α with hν
  obtain ⟨A, hA, hbad⟩ := exists_core G hG hk hz.le
  let V := (univ : Finset α) \ A
  have hVc : V.card = ν - z := by
    rw [card_sdiff_of_subset (subset_univ _), hA, card_univ]
  let Q := badPairs k G A ∪ V.image fun x => (x, x)
  have hvR : (0:ℝ) < ((ν - z : ℕ):ℝ) := by exact_mod_cast (show 0 < ν - z by omega)
  have hQV : Q ⊆ V ×ˢ V := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨h1, h2, _⟩ := (mem_filter.mp hq).2
      simp [V, h1, h2]
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
      exact mem_product.mpr ⟨hx, hx⟩
  have hQc : (Q.card : ℝ) ≤ (p * z.choose k + 1 / ((ν - z : ℕ) : ℝ)) * V.card ^ 2 := by
    have h1 : (Q.card : ℝ) ≤ (badPairs k G A).card + V.card := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have hN : (0:ℝ) < ν.choose (k + 2) := by exact_mod_cast Nat.choose_pos hk2
    have h2 : ((badPairs k G A).card : ℝ) ≤ p * z.choose k * ((ν - z : ℕ):ℝ) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hN
      calc _ ≤ (G.card : ℝ) * (z.choose k * (((ν - z : ℕ):ℝ) * ((ν - z - 1 : ℕ):ℝ))) := by
            exact_mod_cast hbad
        _ ≤ (p * ν.choose (k + 2)) * (z.choose k * (((ν - z : ℕ):ℝ) * ((ν - z : ℕ):ℝ))) := by
            have h5 : ((ν - z - 1 : ℕ):ℝ) ≤ ((ν - z : ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
            gcongr
        _ = _ := by ring
    rw [hVc] at h1 ⊢
    have h3 : (p * z.choose k + 1 / ((ν - z : ℕ) : ℝ)) * ((ν - z : ℕ):ℝ) ^ 2 =
        p * z.choose k * ((ν - z : ℕ):ℝ) ^ 2 + ((ν - z : ℕ):ℝ) := by field_simp
    linarith
  obtain ⟨B, hBV, hB, hD⟩ := common_neighbours V Q hQV (s := s) (by omega) (by positivity) hθ hP
    hQc (by rw [hVc]; exact hs)
  rw [hVc] at hD
  obtain ⟨D, hDs, hDc⟩ := exists_subset_card_eq (n := t) (by exact_mod_cast ht.trans hD)
  let f1 := (A.equivFinOfCardEq hA).symm
  let f2 := (B.equivFinOfCardEq hB).symm
  let f3 := (D.equivFinOfCardEq hDc).symm
  have hBA : ∀ x ∈ B, x ∉ A := fun x hx => (mem_sdiff.mp (hBV hx)).2
  have hDA : ∀ x ∈ D, x ∉ A := fun x hx => (mem_sdiff.mp (mem_filter.mp (hDs hx)).1).2
  have hDQ : ∀ y ∈ D, ∀ x ∈ B, (x, y) ∉ Q := fun y hy => (mem_filter.mp (hDs hy)).2
  have hDB : ∀ y ∈ D, y ∉ B := fun y hy hyB => hDQ y hy y hyB
    (mem_union_right _ (mem_image.mpr ⟨y, hBV hyB, rfl⟩))
  let g0 : (Fin z ⊕ Fin s ⊕ Fin t) → α :=
    Sum.elim (fun i => (f1 i : α)) (Sum.elim (fun i => (f2 i : α)) (fun i => (f3 i : α)))
  have hg0 : Function.Injective g0 := by
    rintro (i | i | i) (j | j | j) h <;> simp only [g0, Sum.elim_inl, Sum.elim_inr] at h
    · rw [f1.injective (Subtype.ext h)]
    · exact (hBA _ (f2 j).2 (h ▸ (f1 i).2)).elim
    · exact (hDA _ (f3 j).2 (h ▸ (f1 i).2)).elim
    · exact (hBA _ (f2 i).2 (h ▸ (f1 j).2)).elim
    · rw [f2.injective (Subtype.ext h)]
    · exact (hDB _ (f3 j).2 (h ▸ (f2 i).2)).elim
    · exact (hDA _ (f3 i).2 (h ▸ (f1 j).2)).elim
    · exact (hDB _ (f3 i).2 (h ▸ (f2 j).2)).elim
    · rw [f3.injective (Subtype.ext h)]
  refine ⟨⟨g0, hg0⟩, fun T hT x y hmem => ?_⟩
  refine hDQ _ (f3 y).2 _ (f2 x).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
    hBA _ (f2 x).2, hDA _ (f3 y).2, fun h => hDB _ (f3 y).2 (show (f3 y : α) ∈ B from
      (show (f2 x : α) = f3 y from h) ▸ (f2 x).2),
    T.map (f1.toEmbedding.trans (Function.Embedding.subtype _)), ?_, by rw [card_map, hT], ?_⟩))
  · intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact (f1 i).2
  · convert hmem using 1
    ext w
    simp only [edge, mem_insert, mem_map, mem_disjSum, mem_singleton, Function.Embedding.coeFn_mk]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact ⟨.inr (.inl x), by simp, rfl⟩
      · exact ⟨.inr (.inr y), by simp, rfl⟩
      · exact ⟨.inl i, by simp [hi], rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases hi with ⟨j, hj, rfl⟩ | ⟨j, ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩, rfl⟩
      · exact .inr (.inr ⟨j, hj, rfl⟩)
      · exact .inl (by rw [hl]; rfl)
      · exact .inr (.inl (by rw [hl]; rfl))

end Copy

/-! ### Packing copies -/

theorem edge_injective {z s t : ℕ} {T T' : Finset (Fin z)} {x x' : Fin s} {y y' : Fin t}
    (h : edge T x y = edge T' x' y') : T = T' ∧ x = x' ∧ y = y' := by
  have h1 : ∀ w, w ∈ edge T x y ↔ w ∈ edge T' x' y' := fun w => by rw [h]
  refine ⟨?_, ?_, ?_⟩
  · ext i; simpa [edge] using h1 (.inl i)
  · simpa [edge] using h1 (.inr (.inl x))
  · simpa [edge] using h1 (.inr (.inr y))

theorem edge_card {z s t : ℕ} (T : Finset (Fin z)) (x : Fin s) (y : Fin t) :
    (edge T x y).card = T.card + 2 := by
  simp [edge]

/-- Greedy choice of `q` disjoint copies. -/
theorem greedy {n q : ℕ} {Ω : Type*} [Fintype Ω] (good : (Ω ↪ Fin n) → Prop)
    (h : ∀ Z : Finset (Fin n), Z.card ≤ q * Fintype.card Ω →
      ∃ g : Ω ↪ Fin n, (∀ ω, g ω ∉ Z) ∧ good g) :
    ∃ f : Fin q × Ω ↪ Fin n, ∀ j, good ⟨fun ω => f (j, ω), fun a b hab => by
      simpa using f.injective hab⟩ := by
  have main : ∀ q' ≤ q, ∃ f : ℕ → Ω ↪ Fin n, (∀ j < q', good (f j)) ∧
      ∀ i < q', ∀ j < q', i ≠ j → ∀ a b, f i a ≠ f j b := by
    intro q'
    induction q' with
    | zero =>
      intro _
      obtain ⟨g, _⟩ := h ∅ (by simp)
      exact ⟨fun _ => g, by simp, by simp⟩
    | succ q' ih =>
      intro hq
      obtain ⟨f, hf, hd⟩ := ih (by omega)
      obtain ⟨g, hg, hgood⟩ := h ((range q').biUnion fun j => univ.map (f j)) (by
        refine card_biUnion_le.trans ?_
        simp only [card_map, card_univ, sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega))
      have key : ∀ i < q', ∀ a b, f i a ≠ g b := by
        intro i hi a b hab
        exact hg b (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_map.mpr ⟨a, mem_univ _, hab⟩⟩)
      refine ⟨fun j => if j = q' then g else f j, ?_, ?_⟩
      · intro j hj
        by_cases hjq : j = q'
        · simpa [hjq] using hgood
        · simpa [hjq] using hf j (by omega)
      · intro i hi j hj hij a b
        by_cases h1 : i = q' <;> by_cases h2 : j = q'
        · omega
        · simpa [h1, h2] using (key j (by omega) b a).symm
        · simpa [h1, h2] using key i (by omega) a b
        · simpa [h1, h2] using hd i (by omega) j (by omega) hij a b
  obtain ⟨f, hf, hd⟩ := main q le_rfl
  refine ⟨⟨fun p => f p.1 p.2, ?_⟩, fun j => hf j j.2⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  by_cases hij : i = j
  · subst hij
    exact congrArg (Prod.mk i) ((f i).injective hab)
  · exact (hd i i.2 j j.2 (fun h => hij (Fin.ext h)) a b hab).elim

/-- The disjoint union of `q` copies is a fixed pattern. If a copy can always be found outside
the vertices used before, the pattern is unavoidable. -/
theorem packed_pattern {n k z s t q e : ℕ} (hsize : q * (z + s + t) ≤ n)
    (hstep : ∀ G : Finset (Finset (Fin n)), (∀ U ∈ G, U.card = k + 2) →
      G.card = n.choose (k + 2) - e → ∀ Z : Finset (Fin n), Z.card ≤ q * (z + s + t) →
      ∃ g : (Fin z ⊕ Fin s ⊕ Fin t) ↪ Fin n, (∀ ω, g ω ∉ Z) ∧
        ∀ T : Finset (Fin z), T.card = k → ∀ x y, (edge T x y).map g ∉ G) :
    ∃ P : Family n, unavoidable (k + 2) e P ∧ P.card = q * (z.choose k * (s * t)) := by
  have hΩ : Fintype.card (Fin z ⊕ Fin s ⊕ Fin t) = z + s + t := by simp [add_assoc]
  obtain ⟨ι⟩ : Nonempty (Fin q × (Fin z ⊕ Fin s ⊕ Fin t) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, hΩ, Fintype.card_fin, Fintype.card_fin]; exact hsize)
  let I := (univ : Finset (Fin q)) ×ˢ (powersetCard k (univ : Finset (Fin z)) ×ˢ
    ((univ : Finset (Fin s)) ×ˢ (univ : Finset (Fin t))))
  let φ : Fin q × Finset (Fin z) × Fin s × Fin t → Finset (Fin n) := fun p =>
    (edge p.2.1 p.2.2.1 p.2.2.2).image fun ω => ι (p.1, ω)
  have hinj : ∀ j, Function.Injective fun ω => ι (j, ω) := fun j a b hab => by
    simpa using ι.injective hab
  refine ⟨I.image φ, ⟨?_, ?_⟩, ?_⟩
  · intro U hU
    obtain ⟨⟨j, T, x, y⟩, hp, rfl⟩ := mem_image.mp hU
    have hT := (mem_powersetCard.mp (mem_product.mp (mem_product.mp hp).2).1).2
    rw [card_image_of_injective _ (hinj j), edge_card, hT]
  · intro H hH hHe
    let G := powersetCard (k + 2) (univ : Finset (Fin n)) \ H
    have hG : G.card = n.choose (k + 2) - e := by
      rw [card_sdiff_of_subset (fun U hU => mem_powersetCard.mpr ⟨subset_univ _, hH U hU⟩), hHe]
      simp
    have hGu : ∀ U ∈ G, U.card = k + 2 := fun U hU =>
      (mem_powersetCard.mp (mem_sdiff.mp hU).1).2
    obtain ⟨f, hf⟩ := greedy (q := q) (fun g : (Fin z ⊕ Fin s ⊕ Fin t) ↪ Fin n =>
      ∀ T : Finset (Fin z), T.card = k → ∀ x y, (edge T x y).map g ∉ G)
      (by rw [hΩ]; exact hstep G hGu hG)
    obtain ⟨σ, hσ⟩ := exists_perm ι f
    refine ⟨σ, fun U hU => ?_⟩
    obtain ⟨⟨j, T, x, y⟩, hp, rfl⟩ := mem_image.mp hU
    have hT := (mem_powersetCard.mp (mem_product.mp (mem_product.mp hp).2).1).2
    have h1 := hf j T hT x y
    have h2 : (φ (j, T, x, y)).image σ = (edge T x y).map ⟨fun ω => f (j, ω), fun a b hab => by
        simpa using f.injective hab⟩ := by
      rw [map_eq_image]
      simp only [φ, image_image]
      exact image_congr fun ω _ => hσ (j, ω)
    rw [h2]
    by_contra hcon
    refine h1 (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hcon⟩)
    rw [card_map, edge_card, hT]
  · rw [card_image_of_injOn, card_product, card_product, card_product, card_powersetCard]
    · simp
    · rintro ⟨j, T, x, y⟩ _ ⟨j', T', x', y'⟩ _ h
      have hx : ι (j, .inr (.inl x)) ∈ φ (j', T', x', y') := by
        rw [← h]; exact mem_image.mpr ⟨_, by simp [edge], rfl⟩
      obtain ⟨ω, _, hω⟩ := mem_image.mp hx
      have hj : j' = j := (Prod.ext_iff.mp (ι.injective hω)).1
      subst hj
      obtain ⟨rfl, rfl, rfl⟩ := edge_injective ((image_injective (hinj j')) h)
      rfl

/-- One copy outside a given set `Z` of used vertices. -/
theorem copy_outside {n k z s t : ℕ} (G : Finset (Finset (Fin n)))
    (hG : ∀ U ∈ G, U.card = k + 2) (Z : Finset (Fin n)) {ν : ℕ} (hν : ν = n - Z.card)
    (hk : k ≤ z) (hz : z < ν) (hk2 : k + 2 ≤ ν) {p θ : ℝ}
    (hp0 : 0 ≤ p) (hp : (G.card : ℝ) ≤ p * ν.choose (k + 2)) (hθ : 0 < θ)
    (hP : p * z.choose k + 1 / ((ν - z : ℕ) : ℝ) ≤ 1 - 2 * θ)
    (hs : (s:ℝ) ≤ θ * (ν - z : ℕ) / 4)
    (ht : (t:ℝ) ≤ θ / 2 * (ν - z : ℕ) *
      Real.exp (-(8 * (p * z.choose k + 1 / ((ν - z : ℕ) : ℝ)) * s / θ))) :
    ∃ g : (Fin z ⊕ Fin s ⊕ Fin t) ↪ Fin n, (∀ ω, g ω ∉ Z) ∧
      ∀ T : Finset (Fin z), T.card = k → ∀ x y, (edge T x y).map g ∉ G := by
  have hc : Fintype.card {v : Fin n // v ∉ Z} = ν := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hν]
  let e := Function.Embedding.subtype fun v : Fin n => v ∉ Z
  let G' : Finset (Finset {v : Fin n // v ∉ Z}) := univ.filter fun U => U.map e ∈ G
  have hG' : G'.card ≤ G.card := card_le_card_of_injOn (fun U => U.map e)
    (fun U hU => (mem_filter.mp hU).2) (fun U _ U' _ h => map_injective e h)
  subst hc
  obtain ⟨g, hg⟩ := exists_copy (s := s) (t := t) G' (fun U hU => by
      rw [← card_map e]; exact hG _ (mem_filter.mp hU).2) hk hz hk2 hp0
    (le_trans (by exact_mod_cast hG') hp) hθ hP hs ht
  refine ⟨g.trans e, fun ω => (g ω).2, fun T hT x y hmem => hg T hT x y ?_⟩
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [Finset.map_map]; exact hmem

/-! ### Many missing edges: the choice of parameters -/

theorem pow_le_mul_choose {z k : ℕ} (hk : 1 ≤ k) (hz : k ≤ z) :
    (z:ℝ) ^ k ≤ (k:ℝ) ^ k * k.factorial * z.choose k := by
  have h := Nat.pow_le_choose (α := ℝ) k z
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : z ≤ k * (z + 1 - k) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hz
    rw [show k + a + 1 - k = a + 1 by omega]
    nlinarith
  have h2 : (z:ℝ) ≤ k * ((z + 1 - k : ℕ):ℝ) := by exact_mod_cast h1
  calc (z:ℝ) ^ k ≤ (k * ((z + 1 - k : ℕ):ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h2 k
    _ = (k:ℝ) ^ k * ((z + 1 - k : ℕ):ℝ) ^ k := mul_pow _ _ _
    _ ≤ (k:ℝ) ^ k * (z.choose k * k.factorial) := by gcongr
    _ = _ := by ring

/-- Deleting a small proportion of the vertices keeps most `r`-sets. -/
theorem choose_after_deletion {n ν r : ℕ} {β : ℝ} (hβ1 : β ≤ 1 / 2)
    (hν : (1 - β) * n ≤ ν) (hr : (r:ℝ) ≤ β * n) :
    (1 - 2 * r * β) * n.choose r ≤ ν.choose r := by
  have hrν : r ≤ ν := by
    have : (r:ℝ) ≤ ν := by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast this
  have h1 := Nat.pow_le_choose (α := ℝ) r ν
  have h2 := Nat.choose_le_pow_div (α := ℝ) r n
  have h3 : (1 - 2 * β) * n ≤ ((ν + 1 - r : ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have h4 : 1 - 2 * r * β ≤ (1 - 2 * β) ^ r := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -(2 * β) by linarith) r
    calc _ = 1 + (r:ℝ) * -(2 * β) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hb : 0 ≤ 1 - 2 * β := by linarith
  calc _ ≤ (1 - 2 * β) ^ r * n.choose r := by gcongr
    _ ≤ (1 - 2 * β) ^ r * ((n:ℝ) ^ r / r.factorial) := by gcongr
    _ = ((1 - 2 * β) * n) ^ r / r.factorial := by rw [mul_pow]; ring
    _ ≤ ((ν + 1 - r : ℕ):ℝ) ^ r / r.factorial := by gcongr
    _ ≤ _ := h1

/-- The size of the first part of a copy. -/
theorem exists_part {N L k : ℕ} (hL : 0 < L) (hk : 1 ≤ k) :
    ∃ z, k ≤ z ∧ (z = k ∨ L * z ^ (k + 1) ≤ N) ∧ N ≤ L * (2 * z) ^ (k + 1) := by
  have hex : ∃ y, N < L * (y + 1) ^ (k + 1) := ⟨N, by
    calc N < N + 1 := N.lt_succ_self
      _ ≤ (N + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ hL⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.find hex := ⟨_, rfl⟩
  have h1 : N < L * (y + 1) ^ (k + 1) := hy ▸ Nat.find_spec hex
  have h2 : L * y ^ (k + 1) ≤ N := by
    rcases Nat.eq_zero_or_pos y with h | h
    · simp [h]
    · have := Nat.find_min hex (m := y - 1) (by omega)
      rw [Nat.sub_add_cancel h] at this
      exact not_lt.mp this
  refine ⟨max k y, le_max_left _ _, ?_, h1.le.trans ?_⟩
  · rcases le_total k y with h | h
    · right; rwa [max_eq_right h]
    · left; exact max_eq_left h
  · have : y + 1 ≤ 2 * max k y := by omega
    gcongr

/-- The relative density of the missing edges after a slight loss of vertices, and its products
with the numbers attached to the first part. -/
theorem density {k N m z : ℕ} {δ θ Λ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hθ : θ = δ ^ 2 / 4) (hΛ : Λ = (k:ℝ) ^ (k + 1) + 1) (hN0 : (0:ℝ) < N)
    (hmN : (m:ℝ) ≤ (1 - δ) * N) (hkz : k ≤ z)
    (hzc : z = k ∨ m * ((k + 2) * (k + 2)) * z ^ (k + 1) ≤ N) :
    ∃ p : ℝ, 0 ≤ p ∧ p * N = (1 + δ) * m ∧ p * z.choose k ≤ 1 - 4 * θ ∧
      p * z.choose k * z ≤ Λ := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hzR : (1:ℝ) ≤ z := by exact_mod_cast hk.trans hkz
  have hθ1 : θ ≤ 1 / 16 := by rw [hθ]; nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (1 + δ) * m / N := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hpδ : p ≤ 1 - 4 * θ := by
    rw [hp, div_le_iff₀ hN0]
    calc (1 + δ) * m ≤ (1 + δ) * ((1 - δ) * N) := by gcongr
      _ = _ := by rw [hθ]; ring
  have hCz : (z.choose k : ℝ) ≤ (z:ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow z k
  have hsmallp : z = k ∨ p * (z:ℝ) ^ (k + 1) ≤ 1 / 2 := by
    rcases hzc with h | h
    · exact .inl h
    · right
      have h1 : ((m:ℝ) * ((k + 2) * (k + 2))) * (z:ℝ) ^ (k + 1) ≤ N := by exact_mod_cast h
      have h2 : (m:ℝ) * (z:ℝ) ^ (k + 1) * 3 ≤ N := by
        refine le_trans ?_ h1
        have h3 : (3:ℝ) ≤ (k + 2) * (k + 2) := by nlinarith
        have h4 : 0 ≤ (m:ℝ) * (z:ℝ) ^ (k + 1) := by positivity
        nlinarith
      calc p * (z:ℝ) ^ (k + 1) = (1 + δ) * (m * (z:ℝ) ^ (k + 1)) / N := by rw [hp]; ring
        _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hN0]
          have h4 : 0 ≤ (m:ℝ) * (z:ℝ) ^ (k + 1) := by positivity
          nlinarith
  have hpC : p * z.choose k ≤ 1 - 4 * θ := by
    rcases hsmallp with h | h
    · rw [h, Nat.choose_self]; simpa using hpδ
    · calc p * z.choose k ≤ p * (z:ℝ) ^ (k + 1) := by
            gcongr
            exact hCz.trans (pow_le_pow_right₀ hzR (Nat.le_succ k))
        _ ≤ _ := by linarith
  have hpz : p * z.choose k * z ≤ Λ := by
    calc p * z.choose k * z ≤ p * (z:ℝ) ^ k * z := by gcongr
      _ = p * (z:ℝ) ^ (k + 1) := by ring
      _ ≤ Λ := by
        rcases hsmallp with h | h
        · rw [h, hΛ]
          have h5 : 0 ≤ (k:ℝ) ^ (k + 1) := by positivity
          have h6 : p ≤ 1 := by rw [hθ] at hpδ; nlinarith
          nlinarith
        · have h5 : 0 ≤ (k:ℝ) ^ (k + 1) := by positivity
          rw [hΛ]; linarith
  exact ⟨p, hp0, by rw [hp]; field_simp, hpC, hpz⟩

/-- For the chosen sizes, a copy exists outside any set of at most `β * n` vertices. -/
theorem step_outside {k n m z s t : ℕ} {δ θ β γ Λ c₁ w p : ℝ} (hkR : (1:ℝ) ≤ k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 16) (hγ : 0 < γ) (hβ0 : 0 < β)
    (hβk : 4 * ((k:ℝ) + 2) * β = δ) (hβ1 : β ≤ 1 / 24) (hc0 : 0 < c₁) (hcΛ : 32 * Λ * c₁ = γ * θ)
    (hw : Real.exp (-(γ * Real.log n)) = w⁻¹) (hl : 16 / (θ * γ) ≤ Real.log n)
    (hlpos : 0 < Real.log n) (hw1 : 1 ≤ w) (hw4 : w ≤ w ^ 4) (hwn1 : w ^ 4 ≤ n)
    (hθw : 8 ≤ θ * w) (hβw : 6 ≤ β * w) (hn : ((k:ℝ) + 2) ≤ β * n)
    (hN0 : (0:ℝ) < n.choose (k + 2)) (hkz : k ≤ z) (hzw : (z:ℝ) * w ^ 4 ≤ n)
    (hs2 : (s:ℝ) ≤ 2 * c₁ * z * Real.log n) (hsw : (s:ℝ) * w ^ 3 ≤ n)
    (ht2 : (t:ℝ) ≤ 2 * (n / w ^ 2)) (hp0 : 0 ≤ p) (hpN : p * n.choose (k + 2) = (1 + δ) * m)
    (hpC : p * z.choose k ≤ 1 - 4 * θ) (hpz : p * z.choose k * z ≤ Λ)
    (G : Finset (Finset (Fin n))) (hG : ∀ U ∈ G, U.card = k + 2) (hGc : G.card = m)
    (Z : Finset (Fin n)) (hZR : (Z.card : ℝ) ≤ β * n) :
    ∃ g : (Fin z ⊕ Fin s ⊕ Fin t) ↪ Fin n, (∀ ω, g ω ∉ Z) ∧
      ∀ T : Finset (Fin z), T.card = k → ∀ x y, (edge T x y).map g ∉ G := by
  have hwpos : 0 < w := by linarith
  have hnR : (0:ℝ) < n := by linarith
  set N := n.choose (k + 2) with hNd
  have hZn : Z.card ≤ n := by simpa using card_le_univ Z
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n - Z.card := ⟨_, rfl⟩
  have hνR : (1 - β) * n ≤ ν := by rw [hν, Nat.cast_sub hZn]; linarith
  have hzβ : (z:ℝ) ≤ β * n := by
    refine le_of_mul_le_mul_right ?_ hwpos
    calc (z:ℝ) * w ≤ z * w ^ 4 := by gcongr
      _ ≤ 1 * n := by linarith
      _ ≤ (β * w) * n := by gcongr; linarith
      _ = _ := by ring
  have hβn : β * n ≤ 1 / 24 * n := by gcongr
  have hzν : z < ν := by
    have : (z:ℝ) < ν := by linarith
    exact_mod_cast this
  have hkν : k + 2 ≤ ν := by
    have : ((k + 2 : ℕ):ℝ) ≤ ν := by push_cast; linarith
    exact_mod_cast this
  have hv : (n:ℝ) / 2 ≤ ((ν - z : ℕ):ℝ) := by rw [Nat.cast_sub hzν.le]; linarith
  have hv0 : (0:ℝ) < ((ν - z : ℕ):ℝ) := by linarith
  have hchoose : (N:ℝ) ≤ (1 + δ) * ν.choose (k + 2) := by
    have h1 := choose_after_deletion (r := k + 2) (by linarith) hνR
      (by push_cast; exact hn)
    have h2 : 2 * ((k + 2 : ℕ):ℝ) * β = δ / 2 := by push_cast; linarith
    rw [h2] at h1
    calc (N:ℝ) ≤ ((1 + δ) * (1 - δ / 2)) * N := by
          have : 1 ≤ (1 + δ) * (1 - δ / 2) := by
            have := mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)
            linarith
          exact le_mul_of_one_le_left hN0.le this
      _ = (1 + δ) * ((1 - δ / 2) * N) := by ring
      _ ≤ _ := by gcongr
  have hsv : (s:ℝ) ≤ θ * (ν - z : ℕ) / 4 := by
    have h1 : (s:ℝ) ≤ θ * n / 8 := by
      refine le_of_mul_le_mul_right ?_ hwpos
      calc (s:ℝ) * w ≤ s * w ^ 3 := by
            gcongr; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ 8 * n / 8 := by linarith
        _ ≤ (θ * w) * n / 8 := by gcongr
        _ = _ := by ring
    have h2 : θ * (n / 2) ≤ θ * ((ν - z : ℕ):ℝ) := by gcongr
    linarith
  refine copy_outside G hG Z hν hkz hzν hkν (θ := θ) hp0 ?_ hθ0 ?_ hsv ?_
  · rw [hGc]
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 + δ by linarith)
    calc (1 + δ) * (m:ℝ) = p * N := hpN.symm
      _ ≤ p * ((1 + δ) * ν.choose (k + 2)) := by gcongr
      _ = _ := by ring
  · have h1 : 1 / ((ν - z : ℕ):ℝ) ≤ 2 * θ := by
      rw [div_le_iff₀ hv0]
      have h2 : 8 ≤ θ * n := hθw.trans (by gcongr; linarith)
      have h3 : θ * (n / 2) ≤ θ * ((ν - z : ℕ):ℝ) := by gcongr
      linarith
    linarith
  · have hexp : 8 * (p * z.choose k + 1 / ((ν - z : ℕ) : ℝ)) * s / θ ≤ γ * Real.log n := by
      rw [div_le_iff₀ hθ0]
      have h1 : p * z.choose k * s ≤ 2 * c₁ * Λ * Real.log n := by
        calc _ ≤ p * z.choose k * (2 * c₁ * z * Real.log n) := by gcongr
          _ = 2 * c₁ * (p * z.choose k * z) * Real.log n := by ring
          _ ≤ _ := by gcongr
      have h2 : 1 / ((ν - z : ℕ) : ℝ) * s ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hv0]
        have := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith) hv0.le
        linarith
      have h3 : 16 ≤ θ * γ * Real.log n := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hl
      have h4 : 2 * c₁ * Λ * Real.log n = γ * θ / 16 * Real.log n := by rw [← hcΛ]; ring
      calc _ = 8 * (p * z.choose k * s) + 8 * (1 / ((ν - z : ℕ) : ℝ) * s) := by ring
        _ ≤ _ := by linarith
    have h1 : w⁻¹ ≤ Real.exp (-(8 * (p * z.choose k + 1 / ((ν - z : ℕ) : ℝ)) * s / θ)) := by
      rw [← hw]; apply Real.exp_le_exp.mpr; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    calc (t:ℝ) ≤ 2 * (n / w ^ 2) := ht2
      _ = 8 * (n / (4 * w ^ 2)) := by ring
      _ ≤ (θ * w) * (n / (4 * w ^ 2)) := by gcongr
      _ = θ / 2 * (n / 2) * w⁻¹ := by field_simp; ring
      _ ≤ _ := by gcongr

/-- The construction with explicit constants, for all `n` that satisfy the listed inequalities.
Here `w` stands for `n ^ γ`. -/
theorem many_step {k n e : ℕ} {δ θ β γ Λ c₁ w : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hθ : θ = δ ^ 2 / 4) (hβ : β = δ / (4 * (k + 2))) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : Λ = (k:ℝ) ^ (k + 1) + 1) (hc₁ : c₁ = γ * θ / (32 * Λ))
    (hw : Real.exp (-(γ * Real.log n)) = w⁻¹) (hlw : Real.log n ≤ w)
    (hl : 16 / (θ * γ) ≤ Real.log n) (hl' : 1 ≤ c₁ * Real.log n)
    (hw1 : 1 ≤ w) (hwθ : 8 / θ ≤ w) (hwβ : 6 / β ≤ w)
    (hwn : k * w ^ 4 ≤ n) (hn : ((k:ℝ) + 2) ≤ β * n)
    (he : e ≤ n.choose (k + 2)) (heδ : δ * n.choose (k + 2) ≤ e)
    (hm : (n:ℝ) * w ^ (4 * (k + 1)) ≤ (((n.choose (k + 2) - e) * ((k + 2) * (k + 2)) : ℕ) : ℝ)) :
    ∃ P : Family n, unavoidable (k + 2) e P ∧
      β * c₁ * ((n:ℝ) ^ (k + 3) * Real.log n / (n.choose (k + 2) - e : ℕ)) ≤
        6 * ((k:ℝ) ^ k * k.factorial) * UnavoidableEstimates.Q (k + 2) *
          ((k + 2) * (k + 2)) * 2 ^ (k + 1) * P.card := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hwpos : 0 < w := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hδ.le hδ1 2
    rw [hθ]; linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβk : 4 * ((k:ℝ) + 2) * β = δ := by rw [hβ]; field_simp
  have hβ1 : β ≤ 1 / 24 := by
    have := mul_le_mul_of_nonneg_right hkR hβ0.le
    linarith
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]; have : (0:ℝ) ≤ (k:ℝ) ^ (k + 1) := by positivity
    linarith
  have hc0 : 0 < c₁ := by rw [hc₁]; positivity
  have hcΛ : 32 * Λ * c₁ = γ * θ := by rw [hc₁]; field_simp
  have hc1 : 2 * c₁ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hΛ1 hc0.le
    have h2 := mul_le_mul_of_nonneg_right hγ1 hθ0.le
    linarith
  have hlpos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hl
  have hw4 : w ≤ w ^ 4 := le_self_pow₀ hw1 (by norm_num)
  have hwn1 : w ^ 4 ≤ n := by
    have := mul_le_mul_of_nonneg_right hkR (show 0 ≤ w ^ 4 by positivity)
    linarith
  have hnR : (0:ℝ) < n := by linarith
  have hθw : 8 ≤ θ * w := by rwa [div_le_iff₀ hθ0, mul_comm] at hwθ
  have hβw : 6 ≤ β * w := by rwa [div_le_iff₀ hβ0, mul_comm] at hwβ
  set N := n.choose (k + 2) with hNd
  obtain ⟨m, hmd⟩ : ∃ m, m = N - e := ⟨_, rfl⟩
  rw [← hmd] at hm ⊢
  have hmR : (m:ℝ) = N - e := by rw [hmd, Nat.cast_sub he]
  have hm0 : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hm
    have : 0 < (n:ℝ) * w ^ (4 * (k + 1)) := by positivity
    simp at hm; linarith
  have hmR0 : (0:ℝ) < m := by exact_mod_cast hm0
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmN : (m:ℝ) ≤ (1 - δ) * N := by linarith
  -- the first part
  obtain ⟨z, hkz, hzc, hzN⟩ := exists_part (N := N) (L := m * ((k + 2) * (k + 2)))
    (by positivity) hk
  have hz1 : 1 ≤ z := hk.trans hkz
  have hzR : (1:ℝ) ≤ z := by exact_mod_cast hz1
  have hzw : (z:ℝ) * w ^ 4 ≤ n := by
    rcases hzc with h | h
    · rw [h]; exact hwn
    · refine (pow_le_pow_iff_left₀ (by positivity) hnR.le (show k + 1 ≠ 0 by omega)).mp ?_
      have h1 : ((m * ((k + 2) * (k + 2)) : ℕ):ℝ) * (z:ℝ) ^ (k + 1) ≤ (n:ℝ) ^ (k + 2) := by
        exact_mod_cast h.trans (Nat.choose_le_pow n (k + 2))
      refine le_of_mul_le_mul_left ?_ hnR
      calc _ = ((n:ℝ) * w ^ (4 * (k + 1))) * (z:ℝ) ^ (k + 1) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
        _ ≤ _ := h1
        _ = _ := by ring
  -- the second part
  obtain ⟨s, hsd⟩ : ∃ s, s = ⌈c₁ * z * Real.log n⌉₊ := ⟨_, rfl⟩
  have hs1 : c₁ * z * Real.log n ≤ s := hsd ▸ Nat.le_ceil _
  have hs2 : (s:ℝ) ≤ 2 * c₁ * z * Real.log n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ c₁ * z * Real.log n by positivity)
    rw [← hsd] at this
    have h1 := mul_le_mul hzR hl' zero_le_one (by positivity)
    linarith
  have hsw : (s:ℝ) * w ^ 3 ≤ n := by
    calc _ ≤ (2 * c₁ * z * Real.log n) * w ^ 3 := by gcongr
      _ ≤ (1 * z * w) * w ^ 3 := by gcongr
      _ = z * w ^ 4 := by ring
      _ ≤ _ := hzw
  -- the third part
  obtain ⟨t, htd⟩ : ∃ t, t = ⌈(n:ℝ) / w ^ 2⌉₊ := ⟨_, rfl⟩
  have hw24 : w ^ 2 ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw23 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
  have ht1 : (n:ℝ) / w ^ 2 ≤ t := htd ▸ Nat.le_ceil _
  have hnw : 1 ≤ (n:ℝ) / w ^ 2 := (one_le_div (by positivity)).mpr (hw24.trans hwn1)
  have ht2 : (t:ℝ) ≤ 2 * (n / w ^ 2) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ) / w ^ 2 by positivity)
    rw [htd]; linarith
  have htR : (0:ℝ) < t := by linarith
  have ht0 : 0 < t := by exact_mod_cast htR
  have hzt : z ≤ t := by
    have : (z:ℝ) ≤ t := le_trans (by
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (by gcongr) hzw) ht1
    exact_mod_cast this
  have hst : s ≤ t := by
    have : (s:ℝ) ≤ t := le_trans (by
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (by gcongr) hsw) ht1
    exact_mod_cast this
  -- the number of copies
  obtain ⟨q, hqd⟩ : ∃ q, q = ⌊β * n / (3 * t)⌋₊ := ⟨_, rfl⟩
  have hq1 : (q:ℝ) * (3 * t) ≤ β * n := by
    rw [← le_div_iff₀ (by positivity), hqd]; exact Nat.floor_le (by positivity)
  have hq2 : β * n ≤ q * (6 * t) := by
    have h1 : 1 ≤ β * n / (3 * t) := by
      rw [one_le_div (by positivity)]
      calc 3 * (t:ℝ) ≤ 6 * (n / w ^ 2) := by linarith
        _ ≤ (β * w ^ 2) * (n / w ^ 2) := by
          gcongr
          exact hβw.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hw1 (by norm_num)) hβ0.le)
        _ = _ := by field_simp
    have h2 := Nat.lt_floor_add_one (β * n / (3 * t))
    have h3 : (1:ℝ) ≤ (⌊β * n / (3 * t)⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr h1
    rw [← hqd] at h2 h3
    have h4 : β * n / (3 * t) ≤ 2 * q := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    linarith
  have hused : ((q * (z + s + t) : ℕ):ℝ) ≤ β * n := by
    refine le_trans ?_ hq1
    exact_mod_cast Nat.mul_le_mul_left q (show z + s + t ≤ 3 * t by omega)
  -- the density of the missing edges
  obtain ⟨p, hp0, hpN, hpC, hpz⟩ := density hk hδ hδ1 hθ hΛ hN0 hmN hkz hzc
  obtain ⟨P, hP, hPc⟩ := packed_pattern (n := n) (k := k) (z := z) (s := s) (t := t) (q := q)
    (e := e) (by
      have : ((q * (z + s + t) : ℕ):ℝ) ≤ n := hused.trans
        (mul_le_of_le_one_left hnR.le (by linarith))
      exact_mod_cast this) (by
    intro G hG hGc Z hZ
    exact step_outside hkR hδ hδ1 hθ0 hθ1 hγ hβ0 hβk hβ1 hc0 hcΛ hw hl hlpos hw1 hw4 hwn1 hθw hβw
      hn hN0 hkz hzw hs2 hsw ht2 hp0 hpN hpC hpz G hG (hGc.trans hmd.symm) Z
      (le_trans (by exact_mod_cast hZ) hused))
  refine ⟨P, hP, ?_⟩
  have hPR : (P.card : ℝ) = q * (z.choose k * (s * t)) := by exact_mod_cast hPc
  set K₀ : ℝ := (k:ℝ) ^ k * k.factorial with hK₀
  have hK0 : 0 < K₀ := by positivity
  have hQ := UnavoidableEstimates.Q_pos (k + 2)
  set Q₀ := UnavoidableEstimates.Q (k + 2)
  have hcount : β * c₁ * (n * Real.log n) * (z:ℝ) ^ (k + 1) ≤ 6 * K₀ * P.card := by
    calc _ = (β * n) * ((z:ℝ) ^ k * (c₁ * z * Real.log n)) := by ring
      _ ≤ (q * (6 * t)) * ((K₀ * z.choose k) * s) := by
        gcongr
        exact pow_le_mul_choose hk hkz
      _ = _ := by rw [hPR]; ring
  have hNn : (n:ℝ) ^ (k + 2) ≤ Q₀ * N := by
    refine UnavoidableEstimates.choose_lower ?_
    have : ((2 * (k + 2) : ℕ):ℝ) ≤ n := by
      have := mul_le_mul_of_nonneg_right hβ1 hnR.le
      push_cast; linarith
    exact_mod_cast this
  have hNz : (N:ℝ) ≤ (m * ((k + 2) * (k + 2))) * (2 ^ (k + 1) * (z:ℝ) ^ (k + 1)) := by
    rw [← mul_pow]; exact_mod_cast hzN
  rw [mul_div_assoc', div_le_iff₀ hmR0]
  calc β * c₁ * ((n:ℝ) ^ (k + 3) * Real.log n) =
        β * c₁ * (n * Real.log n) * (n:ℝ) ^ (k + 2) := by ring
    _ ≤ β * c₁ * (n * Real.log n) *
        (Q₀ * ((m * ((k + 2) * (k + 2))) * (2 ^ (k + 1) * (z:ℝ) ^ (k + 1)))) := by
        gcongr; exact hNn.trans (by gcongr)
    _ = (Q₀ * (m * ((k + 2) * (k + 2))) * 2 ^ (k + 1)) *
        (β * c₁ * (n * Real.log n) * (z:ℝ) ^ (k + 1)) := by ring
    _ ≤ (Q₀ * (m * ((k + 2) * (k + 2))) * 2 ^ (k + 1)) * (6 * K₀ * P.card) := by gcongr
    _ = _ := by ring

/-- The lower estimate when `(k+2)^2` times the number of missing edges is at least
`n^(9/8)`. -/
theorem many_missing (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ e ≤ n.choose (k + 2),
    δ * n.choose (k + 2) ≤ e →
    (n:ℝ) ^ (9 / 8 : ℝ) ≤ (((n.choose (k + 2) - e) * ((k + 2) * (k + 2)) : ℕ) : ℝ) →
    ∃ P : Family n, unavoidable (k + 2) e P ∧
      c * estimate n (k + 2) (n.choose (k + 2) - e) ≤ P.card := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = δ / (4 * (k + 2)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / (32 * (k + 1)) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (k:ℝ) ^ (k + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = γ * θ / (32 * Λ) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 := by
    rw [hγ, div_le_one (by positivity)]; linarith
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hc0 : 0 < c₁ := by rw [hc₁]; positivity
  have hQ := UnavoidableEstimates.Q_pos (k + 2)
  let C : ℝ := 6 * ((k:ℝ) ^ k * k.factorial) * UnavoidableEstimates.Q (k + 2) *
          ((k + 2) * (k + 2)) * 2 ^ (k + 1)
  have hC : 0 < C := by positivity
  refine ⟨β * c₁ / C, by positivity, ?_⟩
  have hγ4 : γ * 4 ≤ 1 / 16 := by
    rw [hγ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  filter_upwards [log_le_pow hγ0, log_ge (16 / (θ * γ)), log_ge (1 / c₁),
    (tendsto_pow_atTop hγ0).eventually (eventually_ge_atTop 1),
    (tendsto_pow_atTop hγ0).eventually (eventually_ge_atTop (8 / θ)),
    (tendsto_pow_atTop hγ0).eventually (eventually_ge_atTop (6 / β)),
    (tendsto_pow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).eventually (eventually_ge_atTop (k:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((k:ℝ) + 2) / β)),
    eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 e he heδ hm
  have hnR : (0:ℝ) < n := by exact_mod_cast h9
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h9
  obtain ⟨P, hP, hPc⟩ := many_step (n := n) (e := e) (w := (n:ℝ) ^ γ) hk hδ hδ1 hθ hβ hγ0 hγ1
    hΛ hc₁ (by rw [Real.exp_neg, Real.rpow_def_of_pos hnR, mul_comm]) h1 h2
    (by rw [div_le_iff₀ hc0] at h3; linarith) h4 h5 h6 (by
      calc (k:ℝ) * ((n:ℝ) ^ γ) ^ 4 ≤ (n:ℝ) ^ (1 / 2 : ℝ) * (n:ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
            refine mul_le_mul h7 ?_ (by positivity) (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
        _ = n := by rw [← Real.rpow_add hnR]; norm_num)
    (by rw [div_le_iff₀ hβ0] at h8; linarith) he heδ (by
      refine le_trans (le_of_eq ?_) hm
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      nth_rewrite 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hnR]
      congr 1
      rw [hγ]; push_cast; field_simp; norm_num)
  refine ⟨P, hP, ?_⟩
  have hm0 : n.choose (k + 2) - e ≠ 0 := by
    intro h
    rw [h] at hm
    have : 0 < (n:ℝ) ^ (9 / 8 : ℝ) := by positivity
    simp at hm; linarith
  have h10 : estimate n (k + 2) (n.choose (k + 2) - e) ≤
      (n:ℝ) ^ (k + 3) * Real.log n / (n.choose (k + 2) - e : ℕ) := by
    unfold estimate; rw [ite_eq_right hm0]; exact min_le_right _ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  calc _ ≤ β * c₁ * ((n:ℝ) ^ (k + 3) * Real.log n / (n.choose (k + 2) - e : ℕ)) := by gcongr
    _ ≤ _ := hPc
    _ = _ := by simp only [C]; ring

/-! ### The main theorem -/

/-- **The order of the largest unavoidable pattern near complete density.** Fix `r ≥ 3` and
`0 < δ < 1`. For all large `n` and all `e` between `δ * n.choose r` and `n.choose r`, some
pattern with at least `c * estimate n r (n.choose r - e)` edges occurs in every `r`-graph with
`n` vertices and `e` edges, and no such pattern has more than `C` times this estimate. -/
theorem order_of_magnitude (r : ℕ) (hr : 3 ≤ r) (δ : ℝ) (hδ : 0 < δ) (_h1 : δ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ e ≤ n.choose r,
      δ * (n.choose r : ℝ) ≤ e →
      (∃ P : Family n, unavoidable r e P ∧
        c * estimate n r (n.choose r - e) ≤ P.card) ∧
      ∀ P : Family n, unavoidable r e P →
        (P.card : ℝ) ≤ C * estimate n r (n.choose r - e) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  obtain ⟨c₁, hc₁, H₁⟩ := few_missing k
  obtain ⟨c₂, hc₂, H₂⟩ := many_missing k (by omega) (δ := min δ (1 / 2)) (by positivity)
    (min_le_right _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (H₁.and (H₂.and (eventually_ge_atTop (k + 2))))
  refine ⟨min c₁ c₂, 1, by positivity, one_pos, N, fun n hn e he heδ => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hN n hn
  have hest : 0 ≤ estimate n (k + 2) (n.choose (k + 2) - e) := by
    unfold estimate
    have := Real.log_natCast_nonneg n
    split_ifs <;> positivity
  constructor
  · rcases le_total (((n.choose (k + 2) - e) * ((k + 2) * (k + 2)) : ℕ) : ℝ)
      ((n:ℝ) ^ (9 / 8 : ℝ)) with h | h
    · obtain ⟨P, hP, hc⟩ := h2 e he h
      exact ⟨P, hP, (mul_le_mul_of_nonneg_right (min_le_left _ _) hest).trans hc⟩
    · obtain ⟨P, hP, hc⟩ := h3 e he ((mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Nat.cast_nonneg _)).trans heδ) h
      exact ⟨P, hP, (mul_le_mul_of_nonneg_right (min_le_right _ _) hest).trans hc⟩
  · intro P hP
    rw [one_mul]
    refine upper_bound (by omega) he ?_ P hP
    have : (0:ℝ) < e := lt_of_lt_of_le
      (mul_pos hδ (by exact_mod_cast Nat.choose_pos h4)) heδ
    exact_mod_cast this

/-- The number of edges of a largest `r`-graph on `n` vertices contained in every `r`-graph with
`n` vertices and `e` edges. -/
noncomputable def largestUnavoidable (r n e : ℕ) : ℕ :=
  ((univ : Finset (Family n)).filter (unavoidable r e)).sup card

/-- The main theorem for the largest size itself, uniformly in `e`. -/
theorem largest_unavoidable_order (r : ℕ) (hr : 3 ≤ r) (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ e ≤ n.choose r,
      δ * (n.choose r : ℝ) ≤ e →
      c * estimate n r (n.choose r - e) ≤ largestUnavoidable r n e ∧
      (largestUnavoidable r n e : ℝ) ≤ C * estimate n r (n.choose r - e) := by
  obtain ⟨c, C, hc, hC, N, h⟩ := order_of_magnitude r hr δ hδ h1
  refine ⟨c, C, hc, hC, N, fun n hn e he heδ => ?_⟩
  obtain ⟨⟨P, hP, hcP⟩, hup⟩ := h n hn e he heδ
  have hmem : P ∈ (univ : Finset (Family n)).filter (unavoidable r e) :=
    mem_filter.mpr ⟨mem_univ _, hP⟩
  constructor
  · exact hcP.trans (by exact_mod_cast le_sup (f := card) hmem)
  · obtain ⟨P', hP', heq⟩ := exists_mem_eq_sup _ ⟨P, hmem⟩ card
    rw [largestUnavoidable, heq]
    exact hup P' (mem_filter.mp hP').2

end UnavoidableNearComplete
