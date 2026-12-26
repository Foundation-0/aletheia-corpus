import Conjectures.RandomCayleyIndependence.Rectangle
import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Group.Basic

/-!
# Bounded local colour degree and independence numbers

The rectangle theorem for colourings of bounded local degree, the independence number of the
graph formed by whole colour classes, and the corollaries for random Cayley graphs and random
Cayley sum graphs.
-/

namespace RandomCayleyIndependence

open Finset

set_option linter.unusedSectionVars false

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- Every colour has degree at most `Δ` at every vertex. -/
structure DegreeLE (col : α → β → Option γ) (Δ : ℕ) : Prop where
  left : ∀ x c, (univ.filter fun y => col x y = some c).card ≤ Δ
  right : ∀ y c, (univ.filter fun x => col x y = some c).card ≤ Δ

/-- Greedy splitting of bounded degree colour classes into matchings. -/
lemma exists_layers {col : α → β → Option γ} {Δ : ℕ} (hΔ : 0 < Δ) (h : DegreeLE col Δ) :
    ∃ lay : α × β → Fin (2 * Δ - 1), ∀ q q' : α × β, q ≠ q' → ∀ c, col q.1 q.2 = some c →
      col q'.1 q'.2 = some c → q.1 = q'.1 ∨ q.2 = q'.2 → lay q ≠ lay q' := by
  have key : ∀ S : Finset (α × β), ∃ lay : α × β → Fin (2 * Δ - 1), ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' →
      ∀ c, col q.1 q.2 = some c → col q'.1 q'.2 = some c → q.1 = q'.1 ∨ q.2 = q'.2 →
        lay q ≠ lay q' := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | insert a S ha ih =>
      obtain ⟨lay, hlay⟩ := ih
      set N : Finset (α × β) := S.filter fun q => col q.1 q.2 = col a.1 a.2 ∧
        (col a.1 a.2).isSome ∧ (q.1 = a.1 ∨ q.2 = a.2) with hN
      have hcard : N.card < 2 * Δ - 1 := by
        cases hc : col a.1 a.2 with
        | none =>
          have : N = ∅ := by
            refine filter_eq_empty_iff.2 fun q _ => ?_
            simp [hc]
          rw [this, card_empty]; omega
        | some c =>
          have sub : N ⊆
              (((univ.filter fun y => col a.1 y = some c).erase a.2).image fun y => (a.1, y))
              ∪ (((univ.filter fun x => col x a.2 = some c).erase a.1).image
                fun x => (x, a.2)) := by
            intro q hq
            rw [hN, mem_filter] at hq
            obtain ⟨hqS, hqc, -, hv⟩ := hq
            have hqa : q ≠ a := ne_of_mem_of_not_mem hqS ha
            rw [hc] at hqc
            rw [mem_union, mem_image, mem_image]
            rcases hv with hv | hv
            · refine Or.inl ⟨q.2, mem_erase.2 ⟨fun e => hqa (Prod.ext hv e), ?_⟩, by
                rw [← hv]⟩
              rw [mem_filter]
              exact ⟨mem_univ _, hv ▸ hqc⟩
            · refine Or.inr ⟨q.1, mem_erase.2 ⟨fun e => hqa (Prod.ext e hv), ?_⟩, by
                rw [← hv]⟩
              rw [mem_filter]
              exact ⟨mem_univ _, hv ▸ hqc⟩
          have m1 : a.2 ∈ univ.filter fun y => col a.1 y = some c := by simp [hc]
          have m2 : a.1 ∈ univ.filter fun x => col x a.2 = some c := by simp [hc]
          have b1 := h.left a.1 c
          have b2 := h.right a.2 c
          refine lt_of_le_of_lt (card_le_card sub) (lt_of_le_of_lt (card_union_le _ _) ?_)
          refine lt_of_le_of_lt (add_le_add card_image_le card_image_le) ?_
          rw [card_erase_of_mem m1, card_erase_of_mem m2]
          have := card_pos.2 ⟨_, m1⟩
          have := card_pos.2 ⟨_, m2⟩
          omega
      obtain ⟨k, hk⟩ : ∃ k : Fin (2 * Δ - 1), k ∉ N.image lay := by
        by_contra hcon
        push Not at hcon
        have := card_le_card (fun k (_ : k ∈ univ) => hcon k)
        rw [card_univ, Fintype.card_fin] at this
        exact absurd (this.trans card_image_le) (not_le.2 hcard)
      refine ⟨Function.update lay a k, fun q hq q' hq' hne c h1 h2 hv => ?_⟩
      have new : ∀ q ∈ S, col q.1 q.2 = some c → col a.1 a.2 = some c →
          (q.1 = a.1 ∨ q.2 = a.2) → lay q ≠ k := by
        intro q hq h1 h2 hv e
        refine hk (mem_image.2 ⟨q, ?_, e⟩)
        rw [hN, mem_filter]
        exact ⟨hq, h1.trans h2.symm, by rw [h2]; rfl, hv⟩
      rcases mem_insert.1 hq with rfl | hqS <;> rcases mem_insert.1 hq' with rfl | hq'S
      · exact (hne rfl).elim
      · rw [Function.update_self, Function.update_of_ne hne.symm]
        exact (new q' hq'S h2 h1 (hv.imp Eq.symm Eq.symm)).symm
      · rw [Function.update_self, Function.update_of_ne hne]
        exact new q hqS h1 h2 hv
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hqS ha),
          Function.update_of_ne (ne_of_mem_of_not_mem hq'S ha)]
        exact hlay q hqS q' hq'S hne c h1 h2 hv
  obtain ⟨lay, hlay⟩ := key univ
  exact ⟨lay, fun q q' hne c h1 h2 hv => hlay q (mem_univ _) q' (mem_univ _) hne c h1 h2 hv⟩

/-- The error term of the rectangle estimate. -/
noncomputable def errorTerm (α β : Type*) [Fintype α] [Fintype β] (η : ℝ) (a b : ℕ) : ℝ :=
  1000000 * (η ^ (-(5:ℝ) / 3) * ((a:ℝ) * b) ^ ((2:ℝ) / 3) * logN α β ^ ((4:ℝ) / 3)
    + η⁻¹ * ((a:ℝ) + b) * logN α β)

lemma errorTerm_nonneg {η : ℝ} (hη : 0 ≤ η) (hN : 1 ≤ Fintype.card α + Fintype.card β)
    (a b : ℕ) : 0 ≤ errorTerm α β η a b := by
  have hL : 0 ≤ logN α β := by
    refine Real.log_nonneg ?_
    have : (1:ℝ) ≤ (Fintype.card α : ℝ) + Fintype.card β := by exact_mod_cast hN
    linarith
  have h1 := Real.rpow_nonneg hη (-(5:ℝ) / 3)
  have h2 := Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (a:ℝ) * b) ((2:ℝ) / 3)
  have h3 := Real.rpow_nonneg hL ((4:ℝ) / 3)
  unfold errorTerm
  positivity

open Classical in
/-- **The rectangle theorem for bounded local colour degree.** -/
theorem rectangle_estimate_degree (col : α → β → Option γ) {Δ : ℕ} (hΔ : 0 < Δ)
    (hdeg : DegreeLE col Δ) {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : 2 ≤ Fintype.card α + Fintype.card β) :
    1 - (((Fintype.card α : ℝ) + Fintype.card β) ^ 8)⁻¹
      ≤ Pr p fun ξ : γ → Bool => ∀ (A : Finset α) (B : Finset β),
        |(selectedCount col ξ A B : ℝ) - p * edgeCount col A B|
          ≤ η * p * edgeCount col A B + 2 * Δ * errorTerm α β η A.card B.card := by
  set N := Fintype.card α + Fintype.card β with hNdef
  set D := min Δ N with hD
  have hD0 : 0 < D := lt_min hΔ (by omega)
  have hDdeg : DegreeLE col D := by
    refine ⟨fun x c => le_min (hdeg.left x c) ?_, fun y c => le_min (hdeg.right y c) ?_⟩
    · exact (card_le_univ _).trans (by omega)
    · exact (card_le_univ _).trans (by omega)
  obtain ⟨lay, hlay⟩ := exists_layers hD0 hDdeg
  let layer : Fin (2 * D - 1) → α → β → Option γ :=
    fun k x y => if lay (x, y) = k then col x y else none
  have some_iff : ∀ k x y c, layer k x y = some c → lay (x, y) = k ∧ col x y = some c := by
    intro k x y c h
    by_cases hk : lay (x, y) = k
    · exact ⟨hk, by simpa [layer, hk] using h⟩
    · simp [layer, hk] at h
  have proper : ∀ k, IsProper (layer k) := by
    intro k
    refine ⟨fun x y y' c h1 h2 => ?_, fun x x' y c h1 h2 => ?_⟩
    · obtain ⟨a1, b1⟩ := some_iff _ _ _ _ h1
      obtain ⟨a2, b2⟩ := some_iff _ _ _ _ h2
      by_contra hne
      exact hlay (x, y) (x, y') (fun e => hne (Prod.ext_iff.1 e).2) c b1 b2 (Or.inl rfl)
        (a1.trans a2.symm)
    · obtain ⟨a1, b1⟩ := some_iff _ _ _ _ h1
      obtain ⟨a2, b2⟩ := some_iff _ _ _ _ h2
      by_contra hne
      exact hlay (x, y) (x', y) (fun e => hne (Prod.ext_iff.1 e).1) c b1 b2 (Or.inr rfl)
        (a1.trans a2.symm)
  have split : ∀ (P : α × β → Prop) [DecidablePred P] (Q : Fin (2 * D - 1) → α × β → Prop)
      [∀ k, DecidablePred (Q k)], (∀ k q, Q k q ↔ lay q = k ∧ P q) →
      ∀ S : Finset (α × β), ((S.filter P).card : ℝ) = ∑ k, ((S.filter (Q k)).card : ℝ) := by
    intro P _ Q _ hPQ S
    rw [card_eq_sum_card_fiberwise (f := lay) (s := S.filter P) (t := univ) (fun _ _ => mem_univ _),
      Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    congr 2
    ext q
    simp only [mem_filter, hPQ]
    tauto
  have sel : ∀ (ξ : γ → Bool) A B, (selectedCount col ξ A B : ℝ)
      = ∑ k, (selectedCount (layer k) ξ A B : ℝ) := by
    intro ξ A B
    refine split _ _ (fun k q => ?_) _
    by_cases hk : lay (q.1, q.2) = k
    · simp [layer, hk]
    · simp [layer, hk]
  have edg : ∀ A B, (edgeCount col A B : ℝ) = ∑ k, (edgeCount (layer k) A B : ℝ) := by
    intro A B
    refine split _ _ (fun k q => ?_) _
    by_cases hk : lay (q.1, q.2) = k
    · simp [layer, hk]
    · simp [layer, hk]
  set E : Fin (2 * D - 1) → (γ → Bool) → Prop := fun k ξ => ∀ (A : Finset α) (B : Finset β),
      |(selectedCount (layer k) ξ A B : ℝ) - p * edgeCount (layer k) A B|
        ≤ η * p * edgeCount (layer k) A B + errorTerm α β η A.card B.card with hE
  have each : ∀ k, Pr p (fun ξ => ¬ E k ξ) ≤ ((N:ℝ) ^ 10)⁻¹ := by
    intro k
    have h := rectangle_estimate (layer k) (proper k) hp0 hp1 hη0 hη1 hN
    have c := Pr_compl p (E k)
    have h' : 1 - ((N:ℝ) ^ 10)⁻¹ ≤ Pr p (E k) := by
      rw [hNdef, Nat.cast_add]
      exact h
    linarith
  have good : ∀ ξ : γ → Bool, (¬ ∃ k ∈ (univ : Finset (Fin (2 * D - 1))), ¬ E k ξ) →
      ∀ (A : Finset α) (B : Finset β),
        |(selectedCount col ξ A B : ℝ) - p * edgeCount col A B|
          ≤ η * p * edgeCount col A B + 2 * Δ * errorTerm α β η A.card B.card := by
    intro ξ h A B
    push Not at h
    rw [sel, edg, mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun k _ => h k (mem_univ _) A B).trans ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
      (errorTerm_nonneg hη0.le (by omega) _ _))
    have : 2 * D - 1 ≤ 2 * Δ := by
      have := min_le_left Δ N
      omega
    exact_mod_cast this
  have union := Pr_exists_le (ι := γ) hp0 hp1 (univ : Finset (Fin (2 * D - 1)))
    (fun k ξ => ¬ E k ξ)
  have tot : ∑ k : Fin (2 * D - 1), Pr p (fun ξ => ¬ E k ξ) ≤ ((N:ℝ) ^ 8)⁻¹ := by
    refine (sum_le_sum fun k _ => each k).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hc : ((2 * D - 1 : ℕ) : ℝ) ≤ (N:ℝ) ^ 2 := by
      have h1 : 2 * D - 1 ≤ 2 * N := by
        have := min_le_right Δ N
        omega
      have h2 : ((2 * D - 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast h1
      nlinarith
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    have : (N:ℝ) ≠ 0 := by positivity
    field_simp
  have mono := Pr_mono (ι := γ) hp0 hp1 good
  have compl := Pr_compl p (fun ξ : γ → Bool =>
    ¬ ∃ k ∈ (univ : Finset (Fin (2 * D - 1))), ¬ E k ξ)
  simp only [not_not] at compl
  have e : ((Fintype.card α : ℝ) + Fintype.card β) = (N:ℝ) := by rw [hNdef, Nat.cast_add]
  rw [e]
  linarith

/-! ### Independence numbers -/

section Independence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `I` contains no pair of distinct vertices whose colour is selected. -/
def IsIndep (f : Sym2 V → γ) (ξ : γ → Bool) (I : Finset V) : Prop :=
  ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ξ (f s(v, w)) = false

/-- Every colour of the complete graph has degree at most `Δ` at every vertex. -/
def LocalDegreeLE (f : Sym2 V → γ) (Δ : ℕ) : Prop :=
  ∀ v c, (univ.filter fun w => w ≠ v ∧ f s(v, w) = c).card ≤ Δ

lemma logN_double (V : Type*) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) :
    1 ≤ logN V V ∧ logN V V ≤ 2 * Real.log (2 * Fintype.card V) := by
  have h1 : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  refine ⟨two_le_logN (α := V) (β := V) (by omega), ?_⟩
  have e : 2 * Real.log (2 * (Fintype.card V : ℝ))
      = Real.log ((2 * (Fintype.card V : ℝ)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [e]
  refine Real.log_le_log (by positivity) ?_
  nlinarith

/-- The arithmetic behind the independence bound. -/
lemma solve_bound {h m p L Δ : ℝ} (hh : 2 ≤ h) (hp : 0 < p) (hp1 : p ≤ 1) (hL : 1 ≤ L)
    (hΔ : 1 ≤ Δ) (hm1 : h ^ 2 / 8 ≤ m) (hm2 : m ≤ h ^ 2)
    (main : p * m ≤ 4000000 * Δ * (4 * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3) + 2 * h * L)) :
    h ≤ (1024000000 * Δ / p) ^ ((3:ℝ) / 2) * L ^ 2 := by
  have h0 : 0 < h := by linarith
  have L0 : 0 < L := by linarith
  set y : ℝ := h ^ ((1:ℝ) / 3) with hy
  set l : ℝ := L ^ ((1:ℝ) / 3) with hl
  have rp : ∀ (z : ℝ), 0 ≤ z → ∀ (e : ℝ) (n : ℕ), (z ^ e) ^ n = z ^ (e * n) := by
    intro z hz e n
    rw [Real.rpow_mul hz, Real.rpow_natCast]
  have hy3 : y ^ 3 = h := by rw [hy, rp h h0.le]; norm_num
  have hl3 : l ^ 3 = L := by rw [hl, rp L L0.le]; norm_num
  have hy0 : 0 < y := Real.rpow_pos_of_pos h0 _
  have hl1 : 1 ≤ l := Real.one_le_rpow hL (by norm_num)
  have l43 : L ^ ((4:ℝ) / 3) = l ^ 4 := by rw [hl, rp L L0.le]; norm_num
  have m23 : m ^ ((2:ℝ) / 3) ≤ y ^ 4 := by
    have m0 : 0 ≤ m := le_trans (by positivity) hm1
    refine (Real.rpow_le_rpow m0 hm2 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast h 2, ← Real.rpow_mul h0.le, hy, rp h h0.le]
    norm_num
  set K : ℝ := 1024000000 * Δ / p with hK
  have hK1 : 1 ≤ K := by
    rw [hK, le_div_iff₀ hp]; linarith
  have K32 : K ^ ((3:ℝ) / 2) = K * K ^ ((1:ℝ) / 2) := by
    conv_rhs => arg 1; rw [← Real.rpow_one K]
    rw [← Real.rpow_add (by linarith)]; norm_num
  have key : p * (h ^ 2 / 8) ≤ 4000000 * Δ * (4 * y ^ 4 * l ^ 4 + 2 * h * L) := by
    refine (mul_le_mul_of_nonneg_left hm1 hp.le).trans (main.trans ?_)
    rw [l43]
    gcongr
  have pK : p * K = 1024000000 * Δ := by rw [hK]; field_simp
  rcases le_total (2 * h * L) (4 * y ^ 4 * l ^ 4) with c | c
  · have h1 : p * (h ^ 2 / 8) ≤ 32000000 * Δ * (y ^ 4 * l ^ 4) := by
      refine key.trans ?_
      have := mul_le_mul_of_nonneg_left c (show 0 ≤ 4000000 * Δ by positivity)
      nlinarith
    have h2 : y ^ 2 ≤ K * l ^ 4 := by
      have e : h ^ 2 = y ^ 4 * y ^ 2 := by rw [← hy3]; ring
      rw [e] at h1
      have h3 : y ^ 4 * (p * y ^ 2) ≤ y ^ 4 * (p * (K / 4 * l ^ 4)) := by
        have : p * (K / 4 * l ^ 4) = 256000000 * Δ * l ^ 4 := by
          rw [show p * (K / 4 * l ^ 4) = p * K / 4 * l ^ 4 by ring, pK]; ring
        rw [this]
        nlinarith
      have h4 := le_of_mul_le_mul_left (le_of_mul_le_mul_left h3 (by positivity)) hp
      have : 0 ≤ K * l ^ 4 := by positivity
      linarith
    have h3 : y ≤ K ^ ((1:ℝ) / 2) * l ^ 2 := by
      have hs : 0 ≤ K ^ ((1:ℝ) / 2) := Real.rpow_nonneg (by linarith) _
      refine (pow_le_pow_iff_left₀ hy0.le (by positivity) two_ne_zero).1 ?_
      have : (K ^ ((1:ℝ) / 2) * l ^ 2) ^ 2 = K * l ^ 4 := by
        rw [mul_pow, rp K (by linarith), ← pow_mul]
        norm_num
      rw [this]; exact h2
    have : h ≤ (K ^ ((1:ℝ) / 2) * l ^ 2) ^ 3 := hy3 ▸ pow_le_pow_left₀ hy0.le h3 3
    refine this.trans_eq ?_
    have e1 : (K ^ ((1:ℝ) / 2)) ^ 3 = K ^ ((3:ℝ) / 2) := by
      rw [rp K (by linarith)]; norm_num
    rw [mul_pow, e1, ← hl3]; ring
  · have h1 : p * h * h ≤ (p * K) * L / 8 * h := by
      rw [pK]
      have := mul_le_mul_of_nonneg_left c (show 0 ≤ 4000000 * Δ by positivity)
      nlinarith
    have h2 := le_of_mul_le_mul_right h1 h0
    have h3 : h ≤ K * L / 8 := by
      have : p * h ≤ p * (K * L / 8) := by
        refine h2.trans_eq (by ring)
      exact le_of_mul_le_mul_left this hp
    refine h3.trans ?_
    have s1 : 1 ≤ K ^ ((1:ℝ) / 2) := Real.one_le_rpow hK1 (by norm_num)
    have a : K ≤ K ^ ((3:ℝ) / 2) := by
      rw [K32]; exact le_mul_of_one_le_right (by linarith) s1
    have b : L ≤ L ^ 2 := le_self_pow₀ hL two_ne_zero
    have : K * L ≤ K ^ ((3:ℝ) / 2) * L ^ 2 := mul_le_mul a b L0.le (by positivity)
    have : 0 ≤ K * L := by positivity
    linarith

set_option maxHeartbeats 2000000 in
-- the final estimate carries many local abbreviations
open Classical in
/-- **Independence numbers of random colour graphs.** For any colouring of the complete graph with
local degree at most `Δ`, with probability at least `1 - (2n)⁻⁸` every independent set of the
graph of selected colours has size `O_Δ(p^{-3/2} log² (2n))`. -/
theorem independence_bound (f : Sym2 V → γ) {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - ((2 * (Fintype.card V : ℝ)) ^ 8)⁻¹
      ≤ Pr p fun ξ : γ → Bool => ∀ I : Finset V, IsIndep f ξ I →
        (I.card : ℝ) ≤ 200000000000000 * ((Δ:ℝ) / p) ^ ((3:ℝ) / 2)
          * Real.log (2 * Fintype.card V) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hn
    have all : ∀ ξ : γ → Bool, ∀ I : Finset V, IsIndep f ξ I →
        (I.card : ℝ) ≤ 200000000000000 * ((Δ:ℝ) / p) ^ ((3:ℝ) / 2)
          * Real.log (2 * Fintype.card V) ^ 2 := by
      intro ξ I _
      rw [eq_empty_of_isEmpty I, card_empty, Nat.cast_zero]
      have := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg Δ) hp0.le) ((3:ℝ) / 2)
      positivity
    have h1 : Pr p (fun _ : γ → Bool => True) = 1 := by
      unfold Pr
      simp [Ex_const]
    have := Pr_mono (ι := γ) hp0.le hp1 (E := fun _ => True)
      (F := fun ξ => ∀ I : Finset V, IsIndep f ξ I →
        (I.card : ℝ) ≤ 200000000000000 * ((Δ:ℝ) / p) ^ ((3:ℝ) / 2)
          * Real.log (2 * Fintype.card V) ^ 2) (fun ξ _ => all ξ)
    rw [hn]
    rw [hn] at this
    norm_num at this h1 ⊢
    linarith
  set col : V → V → Option γ := fun x y => if x ≠ y then some (f s(x, y)) else none with hcol
  have col_some : ∀ x y c, col x y = some c ↔ x ≠ y ∧ f s(x, y) = c := by
    intro x y c
    by_cases h : x = y <;> simp [hcol, h]
  have deg : DegreeLE col Δ := by
    refine ⟨fun x c => ?_, fun y c => ?_⟩
    · refine le_trans (card_le_card fun y hy => ?_) (hf x c)
      rw [mem_filter, col_some] at hy
      rw [mem_filter]
      exact ⟨mem_univ _, hy.2.1.symm, hy.2.2⟩
    · refine le_trans (card_le_card fun x hx => ?_) (hf y c)
      rw [mem_filter, col_some] at hx
      rw [mem_filter, Sym2.eq_swap]
      exact ⟨mem_univ _, hx.2.1, hx.2.2⟩
  have main := rectangle_estimate_degree col hΔ deg hp0.le hp1 (η := 1 / 2) (by norm_num)
    (by norm_num) (by omega)
  have e2 : ((Fintype.card V : ℝ) + Fintype.card V) = 2 * Fintype.card V := by ring
  rw [e2] at main
  refine main.trans (Pr_mono hp0.le hp1 fun ξ hξ I hI => ?_)
  obtain ⟨hL1, hL2⟩ := logN_double V hn
  set L := logN V V with hL
  set l2 := Real.log (2 * Fintype.card V) with hl2
  have hl2pos : 1 / 2 ≤ l2 := by
    have : (2:ℝ) ≤ 2 * Fintype.card V := by
      have : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    have := Real.log_le_log two_pos this
    rw [← hl2] at this
    linarith [Real.log_two_gt_d9]
  have hΔ1 : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hDp : 1 ≤ (Δ:ℝ) / p := by rw [le_div_iff₀ hp0]; linarith
  have hpow : 1 ≤ ((Δ:ℝ) / p) ^ ((3:ℝ) / 2) := Real.one_le_rpow hDp (by norm_num)
  rcases le_or_gt I.card 1 with h1 | h2
  · have c1 : (I.card : ℝ) ≤ 1 := by exact_mod_cast h1
    have s : 1 / 4 ≤ l2 ^ 2 := by nlinarith
    have : 1 / 4 ≤ ((Δ:ℝ) / p) ^ ((3:ℝ) / 2) * l2 ^ 2 :=
      s.trans (le_mul_of_one_le_left (sq_nonneg _) hpow)
    linarith
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := I) (n := I.card / 2) (by omega)
  set B := I \ A with hB
  have hBc : B.card = I.card - I.card / 2 := by rw [hB, card_sdiff_of_subset hA, hAc]
  have distinct : ∀ q ∈ A ×ˢ B, q.1 ≠ q.2 ∧ ξ (f s(q.1, q.2)) = false := by
    intro q hq
    rw [mem_product, hB, mem_sdiff] at hq
    have ne : q.1 ≠ q.2 := fun e => hq.2.2 (e ▸ hq.1)
    exact ⟨ne, hI _ (hA hq.1) _ hq.2.1 ne⟩
  have ec : edgeCount col A B = A.card * B.card := by
    rw [edgeCount, filter_true_of_mem, card_product]
    intro q hq
    simp [hcol, (distinct q hq).1]
  have sc : selectedCount col ξ A B = 0 := by
    rw [selectedCount, card_eq_zero, filter_eq_empty_iff]
    intro q hq
    simp [hcol, (distinct q hq).1, (distinct q hq).2]
  have H := hξ A B
  rw [sc, ec, Nat.cast_zero, zero_sub, abs_neg] at H
  set h : ℝ := (I.card : ℝ) with hh
  set m : ℝ := ((A.card * B.card : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have sumAB : (A.card : ℝ) + B.card = h := by
    rw [hh, ← Nat.cast_add, hAc, hBc]; congr 1; omega
  have prodAB : (A.card : ℝ) * B.card = m := by rw [hm, Nat.cast_mul]
  have h2' : (2:ℝ) ≤ h := by rw [hh]; exact_mod_cast h2
  have hm1 : h ^ 2 / 8 ≤ m := by
    have a1 : h - 1 ≤ 2 * A.card := by
      have : I.card ≤ 2 * A.card + 1 := by omega
      have : h ≤ 2 * A.card + 1 := by rw [hh]; exact_mod_cast this
      linarith
    have a2 : 2 * (A.card:ℝ) ≤ h := by
      have : 2 * A.card ≤ I.card := by omega
      rw [hh]; exact_mod_cast this
    have eB : (B.card : ℝ) = h - A.card := by linarith
    rw [← prodAB, eB]
    nlinarith
  have hm2 : m ≤ h ^ 2 := by
    rw [← prodAB, ← sumAB]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card]
  have half : (1 / 2 : ℝ) ^ (-(5:ℝ) / 3) ≤ 4 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show -(-(5:ℝ) / 3) ≤ ((2:ℕ):ℝ) by norm_num)).trans_eq ?_
    rw [Real.rpow_natCast]; norm_num
  have err : errorTerm V V (1 / 2) A.card B.card
      ≤ 1000000 * (4 * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3) + 2 * h * L) := by
    unfold errorTerm
    rw [prodAB, sumAB, ← hL]
    have h2n := Real.rpow_nonneg hm0 ((2:ℝ) / 3)
    have h3n := Real.rpow_nonneg (le_trans zero_le_one hL1) ((4:ℝ) / 3)
    have e : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [e]
    gcongr
  have bound : p * m ≤ 4000000 * (Δ:ℝ)
      * (4 * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3) + 2 * h * L) := by
    rw [abs_of_nonneg (mul_nonneg hp0.le hm0)] at H
    have := mul_le_mul_of_nonneg_left err (show (0:ℝ) ≤ 2 * Δ by positivity)
    nlinarith
  have res := solve_bound h2' hp0 hp1 hL1 hΔ1 hm1 hm2 bound
  refine res.trans ?_
  have e1 : 1024000000 * (Δ:ℝ) / p = 1024000000 * ((Δ:ℝ) / p) := by ring
  have c32 : (1024000000:ℝ) ^ ((3:ℝ) / 2) = 32768000000000 := by
    rw [show (1024000000:ℝ) = 32000 ^ (2:ℕ) by norm_num, ← Real.rpow_natCast (32000:ℝ) 2,
      ← Real.rpow_mul (by norm_num),
      show ((2:ℕ):ℝ) * (3 / 2) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [e1, Real.mul_rpow (by norm_num) (by positivity), c32]
  have L4 : L ^ 2 ≤ 4 * l2 ^ 2 := by
    have := pow_le_pow_left₀ (le_trans zero_le_one hL1) hL2 2
    nlinarith
  have := mul_le_mul_of_nonneg_left L4
    (show 0 ≤ 32768000000000 * ((Δ:ℝ) / p) ^ ((3:ℝ) / 2) by positivity)
  refine this.trans ?_
  have : 0 ≤ ((Δ:ℝ) / p) ^ ((3:ℝ) / 2) * l2 ^ 2 := by positivity
  nlinarith

end Independence

/-! ### Cayley graphs -/

section Cayley

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The inverse pair of the quotient of the two ends of an edge. -/
def quotientColour : Sym2 G → Sym2 G :=
  Sym2.lift ⟨fun v w => s(v * w⁻¹, w * v⁻¹), fun _ _ => Sym2.eq_swap⟩

/-- The random Cayley graph: `ξ` selects inverse pairs `{g, g⁻¹}`. -/
def cayleyGraph (ξ : Sym2 G → Bool) : SimpleGraph G where
  Adj v w := v ≠ w ∧ ξ s(v * w⁻¹, (v * w⁻¹)⁻¹) = true
  symm := ⟨fun v w h => by
    refine ⟨h.1.symm, ?_⟩
    rw [mul_inv_rev, inv_inv, Sym2.eq_swap]
    have := h.2
    rwa [mul_inv_rev, inv_inv] at this⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma localDegree_quotient : LocalDegreeLE (quotientColour (G := G)) 2 := by
  intro v c
  rcases (univ.filter fun w => w ≠ v ∧ quotientColour s(v, w) = c).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  obtain ⟨w₀, hw₀⟩ := h
  rw [mem_filter] at hw₀
  refine le_trans (card_le_card (t := {w₀, v * w₀⁻¹ * v}) fun w hw => ?_) card_le_two
  rw [mem_filter] at hw
  have e : s(v * w⁻¹, w * v⁻¹) = s(v * w₀⁻¹, w₀ * v⁻¹) := hw.2.2.trans hw₀.2.2.symm
  rw [mem_insert, mem_singleton]
  rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl (inv_injective (mul_left_cancel h1))
  · right
    have h2 := congrArg Inv.inv h1
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv] at h2
    have := congrArg (· * v) h2
    simpa [mul_assoc] using this

open Classical in
/-- **Random Cayley graphs on arbitrary finite groups.** Selecting every inverse pair
independently with probability `p`, the independence number is at most
`C p^{-3/2} log² (2n)` with probability at least `1 - (2n)⁻⁸`. -/
theorem cayley_independence {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - ((2 * (Fintype.card G : ℝ)) ^ 8)⁻¹
      ≤ Pr p fun ξ : Sym2 G → Bool => ∀ I : Finset G, (cayleyGraph ξ).IsIndepSet I →
        (I.card : ℝ) ≤ 600000000000000 * p ^ (-(3:ℝ) / 2)
          * Real.log (2 * Fintype.card G) ^ 2 := by
  refine (independence_bound (quotientColour (G := G)) two_pos localDegree_quotient hp0 hp1).trans
    (Pr_mono hp0.le hp1 fun ξ h I hI => ?_)
  have ind : IsIndep quotientColour ξ I := by
    intro v hv w hw hne
    have := hI (mem_coe.2 hv) (mem_coe.2 hw) hne
    simp only [cayleyGraph, not_and, Bool.not_eq_true] at this
    have := this hne
    rw [mul_inv_rev, inv_inv] at this
    exact this
  refine (h I ind).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have e : (((2:ℕ):ℝ) / p) ^ ((3:ℝ) / 2) = (2:ℝ) ^ ((3:ℝ) / 2) * p ^ (-(3:ℝ) / 2) := by
    rw [Nat.cast_two, Real.div_rpow (by norm_num) hp0.le, neg_div, Real.rpow_neg hp0.le,
      div_eq_mul_inv]
  have two : (2:ℝ) ^ ((3:ℝ) / 2) ≤ 3 := by
    have h2 : ((2:ℝ) ^ ((3:ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (3:ℝ) / 2 * ((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) ((3:ℝ) / 2)]
  rw [e]
  have := mul_le_mul_of_nonneg_right two (Real.rpow_nonneg hp0.le (-(3:ℝ) / 2))
  linarith

end Cayley

section Sum

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The random Cayley sum graph: `x ≠ y` are joined when `x + y` is selected. -/
def sumGraph (ξ : G → Bool) : SimpleGraph G where
  Adj v w := v ≠ w ∧ ξ (v + w) = true
  symm := ⟨fun v w h => ⟨h.1.symm, add_comm v w ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- **Random Cayley sum graphs.** -/
theorem sum_graph_independence {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - ((2 * (Fintype.card G : ℝ)) ^ 8)⁻¹
      ≤ Pr p fun ξ : G → Bool => ∀ I : Finset G, (sumGraph ξ).IsIndepSet I →
        (I.card : ℝ) ≤ 200000000000000 * p ^ (-(3:ℝ) / 2)
          * Real.log (2 * Fintype.card G) ^ 2 := by
  let f : Sym2 G → G := Sym2.lift ⟨fun v w => v + w, add_comm⟩
  have hf : LocalDegreeLE f 1 := by
    intro v c
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    exact add_left_cancel (show v + a = v + b from ha.2.2.trans hb.2.2.symm)
  refine (independence_bound f one_pos hf hp0 hp1).trans
    (Pr_mono hp0.le hp1 fun ξ h I hI => ?_)
  have ind : IsIndep f ξ I := by
    intro v hv w hw hne
    have := hI (mem_coe.2 hv) (mem_coe.2 hw) hne
    simp only [sumGraph, not_and, Bool.not_eq_true] at this
    exact this hne
  refine (h I ind).trans_eq ?_
  rw [Nat.cast_one, one_div, Real.inv_rpow hp0.le, neg_div, Real.rpow_neg hp0.le]

end Sum

/-! ### Empty rectangles in complete bipartite graphs -/

open Classical in
/-- In a properly edge-coloured complete bipartite graph (for instance the graph of a Latin
square), with high probability every rectangle containing no selected edge has a short side of
order `log / p` or area of order `p⁻³ log⁴`. -/
theorem empty_rectangle (col : α → β → Option γ) (hcol : IsProper col)
    (hfull : ∀ x y, (col x y).isSome) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hN : 2 ≤ Fintype.card α + Fintype.card β) :
    1 - (((Fintype.card α : ℝ) + Fintype.card β) ^ 10)⁻¹
      ≤ Pr p fun ξ : γ → Bool => ∀ (A : Finset α) (B : Finset β), selectedCount col ξ A B = 0 →
        (min A.card B.card : ℝ) ≤ 100000000 * logN α β / p ∨
        (A.card : ℝ) * B.card ≤ 10 ^ 24 * logN α β ^ 4 / p ^ 3 := by
  refine (rectangle_estimate col hcol hp0.le hp1 (η := 1 / 2) (by norm_num) (by norm_num)
    hN).trans (Pr_mono hp0.le hp1 fun ξ hξ A B h0 => ?_)
  have hL1 : 1 ≤ logN α β := two_le_logN hN
  set L := logN α β with hL
  have H := hξ A B
  have ec : edgeCount col A B = A.card * B.card := by
    rw [edgeCount, filter_true_of_mem (fun q _ => hfull q.1 q.2), card_product]
  rw [h0, ec, Nat.cast_zero, zero_sub, abs_neg, Nat.cast_mul] at H
  set a : ℝ := (A.card : ℝ) with ha
  set b : ℝ := (B.card : ℝ) with hb
  have a0 : 0 ≤ a := Nat.cast_nonneg _
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  set m := a * b with hm
  have m0 : 0 ≤ m := mul_nonneg a0 b0
  rw [abs_of_nonneg (mul_nonneg hp0.le m0)] at H
  have half : (1 / 2 : ℝ) ^ (-(5:ℝ) / 3) ≤ 4 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show -(-(5:ℝ) / 3) ≤ ((2:ℕ):ℝ) by norm_num)).trans_eq ?_
    rw [Real.rpow_natCast]; norm_num
  have h2n := Real.rpow_nonneg m0 ((2:ℝ) / 3)
  have h3n := Real.rpow_nonneg (le_trans zero_le_one hL1) ((4:ℝ) / 3)
  have bound : p * m ≤ 8000000 * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3)
      + 4000000 * (a + b) * L := by
    have e : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [e] at H
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right half h2n) h3n
    nlinarith
  rcases le_total (4000000 * (a + b) * L) (8000000 * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3))
    with c | c
  · right
    rcases m0.eq_or_lt with mz | mpos
    · rw [← mz]; positivity
    set y : ℝ := m ^ ((1:ℝ) / 3) with hy
    set l : ℝ := L ^ ((1:ℝ) / 3) with hl
    have rp : ∀ (z : ℝ), 0 ≤ z → ∀ (e : ℝ) (n : ℕ), (z ^ e) ^ n = z ^ (e * n) := by
      intro z hz e n
      rw [Real.rpow_mul hz, Real.rpow_natCast]
    have hy3 : y ^ 3 = m := by rw [hy, rp m m0]; norm_num
    have hy0 : 0 < y := Real.rpow_pos_of_pos mpos _
    have m23 : m ^ ((2:ℝ) / 3) = y ^ 2 := by rw [hy, rp m m0]; norm_num
    have l43 : L ^ ((4:ℝ) / 3) = l ^ 4 := by rw [hl, rp L (by linarith)]; norm_num
    have l12 : l ^ 12 = L ^ 4 := by
      rw [hl, rp L (by linarith), ← Real.rpow_natCast L 4]; norm_num
    have h1 : y ^ 2 * (p * y) ≤ y ^ 2 * (16000000 * l ^ 4) := by
      have e : y ^ 2 * (p * y) = p * m := by rw [← hy3]; ring
      rw [e]
      rw [m23, l43] at bound c
      nlinarith
    have h2 : p * y ≤ 16000000 * l ^ 4 := le_of_mul_le_mul_left h1 (by positivity)
    have h3 := pow_le_pow_left₀ (by positivity) h2 3
    have h4 : m * p ^ 3 ≤ 16000000 ^ 3 * L ^ 4 := by
      rw [← l12, ← hy3]
      refine le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
    rw [le_div_iff₀ (by positivity)]
    refine h4.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · left
    have h1 : p * (a * b) ≤ 8000000 * (a + b) * L := by rw [← hm]; linarith
    rcases le_total a b with h | h
    · rw [min_eq_left h, le_div_iff₀ hp0]
      rcases b0.eq_or_lt with bz | bpos
      · have : a = 0 := le_antisymm (bz ▸ h) a0
        rw [this, zero_mul]; positivity
      have : (a * p) * b ≤ (100000000 * L) * b := by
        have := mul_le_mul_of_nonneg_right (show a + b ≤ 2 * b by linarith)
          (show 0 ≤ 8000000 * L by positivity)
        nlinarith [mul_nonneg (le_trans zero_le_one hL1) bpos.le]
      exact le_of_mul_le_mul_right this bpos
    · rw [min_eq_right h, le_div_iff₀ hp0]
      rcases a0.eq_or_lt with az | apos
      · have : b = 0 := le_antisymm (az ▸ h) b0
        rw [this, zero_mul]; positivity
      have : (b * p) * a ≤ (100000000 * L) * a := by
        have := mul_le_mul_of_nonneg_right (show a + b ≤ 2 * a by linarith)
          (show 0 ≤ 8000000 * L by positivity)
        nlinarith [mul_nonneg (le_trans zero_le_one hL1) apos.le]
      exact le_of_mul_le_mul_right this apos

end RandomCayleyIndependence
