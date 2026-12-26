import Conjectures.Erdos349Completeness.Criterion
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Thinning and the alternating partition below the plastic constant

A strictly increasing positive sequence with ratios at most `r`, where `r ^ 3 < r + 1`, and
trivial spectrum is complete.
-/

open Filter Topology

namespace Erdos349

lemma exists_L {r : ℝ} (hr : 1 < r) (hr3 : r ^ 3 < r + 1) :
    ∃ L : ℕ, 1 < ∑ k ∈ Finset.range L, (r⁻¹) ^ (2 * (k + 1) + 1) := by
  have hr0 : 0 < r := by linarith
  have hx0 : (0 : ℝ) ≤ (r⁻¹) ^ 2 := by positivity
  have hx1 : (r⁻¹) ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hr) two_ne_zero
  have h1 : HasSum (fun k => (r⁻¹) ^ (2 * (k + 1) + 1))
      ((r⁻¹) ^ 3 * (1 - (r⁻¹) ^ 2)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hx0 hx1).mul_left ((r⁻¹) ^ 3)).congr_fun fun k => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have h2 : 1 < (r⁻¹) ^ 3 * (1 - (r⁻¹) ^ 2)⁻¹ := by
    have h3 : 0 < r ^ 3 - r := by
      have : 0 < r * ((r - 1) * (r + 1)) := by
        have : 0 < r - 1 := by linarith
        positivity
      nlinarith
    have h4 : (r⁻¹) ^ 3 * (1 - (r⁻¹) ^ 2)⁻¹ = (r ^ 3 - r)⁻¹ := by
      have h5 : r ^ 2 - 1 ≠ 0 := by
        have : 1 < r ^ 2 := one_lt_pow₀ hr two_ne_zero
        linarith
      have h6 : (1 - (r⁻¹) ^ 2) = (r ^ 2 - 1) / r ^ 2 := by
        field_simp
      have h7 : r ^ 3 - r = r * (r ^ 2 - 1) := by ring
      rw [h6, h7, inv_div]
      field_simp
    rw [h4]
    exact (one_lt_inv₀ h3).2 (by linarith)
  exact (h1.tendsto_sum_nat.eventually_const_lt h2).exists

lemma ratio_iterate {a : ℕ → ℕ} {r : ℝ} (hr : 0 ≤ r) (ha : ∀ n, (a (n + 1) : ℝ) ≤ r * a n)
    (n d : ℕ) : (a (n + d) : ℝ) ≤ r ^ d * a n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ']
    refine (ha (n + d)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hr

open Classical in
/-- If `C` is sparse, its complement splits into two alternating sets with bounded gaps in
their subset sums. -/
lemma syndetic_alternate {a : ℕ → ℕ} {r : ℝ} (hr : 1 < r)
    (ha : ∀ n, (a (n + 1) : ℝ) ≤ r * a n) (hpos : ∀ n, 0 < a n) {L : ℕ}
    (hL : 1 < ∑ k ∈ Finset.range L, (r⁻¹) ^ (2 * (k + 1) + 1))
    {C : Set ℕ} (hsep : ∀ n ∈ C, ∀ m ∈ C, n < m → n + (2 * L + 2) ≤ m) {i : ℕ} (hi : i < 2) :
    Syndetic' (FS a {n | n ∉ C ∧ Nat.count (· ∉ C) n % 2 = i}) := by
  classical
  have hr0 : 0 < r := by linarith
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      norm_num at hL
    · exact h
  set R : ℕ → Prop := (· ∉ C) with hR
  have hRinf : (Set.ofPred R).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    by_cases h : N + 1 ∈ C
    · refine ⟨N + 2, fun h' => ?_, by omega⟩
      have := hsep _ h _ h' (by omega)
      omega
    · exact ⟨N + 1, h, by omega⟩
  set B : Set ℕ := {n | n ∉ C ∧ Nat.count R n % 2 = i} with hB
  have hBinf : B.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    set c := Nat.count R (N + 1) with hc
    set c' := 2 * c + i with hc'
    refine ⟨Nat.nth R c', ⟨Nat.nth_mem_of_infinite hRinf _, ?_⟩, ?_⟩
    · rw [Nat.count_nth_of_infinite hRinf]
      omega
    · have h1 : Nat.nth R c ≤ Nat.nth R c' := (Nat.nth_le_nth hRinf).2 (by omega)
      have h2 : N + 1 ≤ Nat.nth R c := Nat.le_nth_count hRinf (N + 1)
      omega
  set N₀ := Nat.nth R (2 * L) with hN₀
  refine syndetic_of_delta (B := B) (Δ := ∑ m ∈ Finset.range (N₀ + 1), a m) (fun n hn => ?_)
    hBinf fun n _ => hpos n
  by_cases hsmall : Nat.count R n < 2 * L
  · have : n < N₀ := by
      by_contra h
      have h1 := Nat.count_monotone R (not_lt.1 h)
      rw [hN₀, Nat.count_nth_of_infinite hRinf] at h1
      omega
    have h2 : a n ≤ ∑ m ∈ Finset.range (N₀ + 1), a m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  refine le_trans ?_ (Nat.le_add_right _ _)
  set c := Nat.count R n with hc
  set p : ℕ → ℕ := fun k => Nat.nth R (c - 2 * (k + 1)) with hp
  have hpc : ∀ k ∈ Finset.range L, Nat.count R (p k) = c - 2 * (k + 1) := fun k _ =>
    Nat.count_nth_of_infinite hRinf _
  have hpB : ∀ k ∈ Finset.range L, p k ∈ (Finset.range n).filter (· ∈ B) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.nth_lt_of_lt_count (by omega), Nat.nth_mem_of_infinite hRinf _, ?_⟩
    rw [hpc k hk]
    have := hn.2
    omega
  have hclose : ∀ k ∈ Finset.range L, n ≤ p k + (2 * (k + 1) + 1) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    by_contra h
    set m := n - (2 * (k + 1) + 1) with hm
    have hpm : p k < m := by omega
    have h1 : Nat.count R m ≤ c - 2 * (k + 1) := by
      have h2 : n = m + (2 * (k + 1) + 1) := by omega
      have h3 := Nat.count_add R m (2 * (k + 1) + 1)
      rw [← h2, ← hc] at h3
      have h4 : 2 * (k + 1) ≤ Nat.count (fun j => R (m + j)) (2 * (k + 1) + 1) := by
        rw [Nat.count_eq_card_filter_range]
        have h5 : ((Finset.range (2 * (k + 1) + 1)).filter (fun j => ¬ R (m + j))).card ≤ 1 := by
          refine Finset.card_le_one.2 fun x hx y hy => ?_
          simp only [Finset.mem_filter, Finset.mem_range, hR, not_not] at hx hy
          rcases lt_trichotomy x y with h | h | h
          · have := hsep _ hx.2 _ hy.2 (by omega)
            omega
          · exact h
          · have := hsep _ hy.2 _ hx.2 (by omega)
            omega
        have h6 := Finset.card_filter_add_card_filter_not
          (s := Finset.range (2 * (k + 1) + 1)) (fun j => R (m + j))
        rw [Finset.card_range] at h6
        omega
      omega
    have h5 := Nat.count_strict_mono (p := R) (Nat.nth_mem_of_infinite hRinf _) hpm
    change Nat.count R (p k) < Nat.count R m at h5
    rw [hpc k hk] at h5
    omega
  have hinj : Set.InjOn p (Finset.range L) := by
    intro x hx y hy h
    have h1 := hpc x hx
    have h2 := hpc y hy
    have := Finset.mem_range.1 (Finset.mem_coe.1 hx)
    have := Finset.mem_range.1 (Finset.mem_coe.1 hy)
    rw [h] at h1
    omega
  have hbig : a n ≤ ∑ k ∈ Finset.range L, a (p k) := by
    have h1 : ∀ k ∈ Finset.range L, (r⁻¹) ^ (2 * (k + 1) + 1) * a n ≤ (a (p k) : ℝ) := by
      intro k hk
      have h2 : p k < n := by
        have := hpB k hk
        rw [Finset.mem_filter, Finset.mem_range] at this
        exact this.1
      have h3 := ratio_iterate hr0.le ha (p k) (n - p k)
      rw [Nat.add_sub_cancel' h2.le] at h3
      have h4 : r ^ (n - p k) ≤ r ^ (2 * (k + 1) + 1) :=
        pow_le_pow_right₀ hr.le (by have := hclose k hk; omega)
      have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos hr0 _)]
      exact h5
    have h2 : (a n : ℝ) ≤ ∑ k ∈ Finset.range L, (a (p k) : ℝ) := by
      refine le_trans ?_ (Finset.sum_le_sum h1)
      rw [← Finset.sum_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hL.le
    exact_mod_cast h2
  refine hbig.trans ?_
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  have := hpB k hk
  rw [Finset.mem_filter] at this ⊢
  exact this

/-- Fan's thinning: a sparse subsequence with trivial spectrum and countable square
spectrum. -/
lemma exists_sparse {a : ℕ → ℕ} {r : ℝ} (hr : 1 ≤ r) (ha : ∀ n, (a (n + 1) : ℝ) ≤ r * a n)
    (hmono : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hspec : ∀ θ, InSpec 1 a Set.univ θ → θ = 0) {s : ℕ} (hs : 0 < s) :
    ∃ C : Set ℕ, (∀ n ∈ C, ∀ m ∈ C, n < m → n + s ≤ m) ∧ (∀ θ, InSpec 1 a C θ → θ = 0) ∧
      {θ | InSpec 2 a C θ}.Countable := by
  classical
  set w := 3 * s with hw
  have hw0 : 0 < w := by omega
  let blk : ℕ → Finset ℕ := fun k => Finset.Ico (w * k) (w * k + w)
  have hblk : ∀ n k, n ∈ blk k ↔ n / w = k := by
    intro n k
    have h1 := Nat.div_add_mod n w
    have h2 := Nat.mod_lt n hw0
    rw [Finset.mem_Ico]
    constructor
    · rintro ⟨h3, h4⟩
      exact Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rw [mul_comm, mul_add, mul_one]; exact h4)
    · rintro rfl
      omega
  have hmod : ∀ u, (w * u + (s - 1)) % w = s - 1 := fun u => by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv : ∀ u, (w * u + (s - 1)) / w = u := fun u => by
    rw [Nat.mul_add_div hw0, Nat.div_eq_of_lt (by omega), add_zero]
  set D₀ : Set ℕ := {n | n % w = s - 1} with hD₀
  have hD₀win : ∀ n, ∃ m ∈ D₀, n ≤ m ∧ m < n + 2 * w := by
    intro n
    have h1 := Nat.div_add_mod n w
    have h2 := Nat.mod_lt n hw0
    refine ⟨w * (n / w + 1) + (s - 1), hmod _, ?_⟩
    rw [mul_add, mul_one]
    omega
  have hD₀c : {θ | InSpec 1 a D₀ θ}.Countable :=
    countable_inSpec hr ha hmono hpos hD₀win one_ne_zero
  set f : UnitAddCircle → ℕ → ℝ := fun θ n => ‖a n • θ‖ with hf
  have hf0 : ∀ θ n, 0 ≤ f θ n := fun _ _ => norm_nonneg _
  have hInSpec : ∀ (I : Set ℕ) θ, InSpec 1 a I θ ↔ Summable (I.indicator (f θ)) := by
    intro I θ
    simp [InSpec, hf]
  have hblocksum : ∀ θ (g : ℕ → ℝ), (∀ k, g k = ∑ x ∈ Finset.Ico (2 * k) (2 * k + 2),
      ∑ n ∈ blk x, f θ n) → Summable g → Summable (f θ) := by
    intro θ g hg hsum
    have h1 : ∀ N, ∑ k ∈ Finset.range N, g k = ∑ n ∈ Finset.range (w * (2 * N)), f θ n := by
      intro N
      have h2 : ∀ M, ∑ k ∈ Finset.range M, ∑ n ∈ blk k, f θ n
          = ∑ n ∈ Finset.range (w * M), f θ n := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, mul_add, mul_one]
          exact Finset.sum_range_add_sum_Ico _ (by omega)
      rw [← h2]
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, hg, show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
          Finset.Ico_self, Finset.sum_empty, zero_add, add_assoc]
    refine summable_of_sum_range_le (c := ∑' k, g k) (hf0 θ) fun N => ?_
    have hg0 : ∀ k, 0 ≤ g k := fun k => by
      rw [hg]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf0 _ _
    have h3 : N ≤ w * (2 * N) :=
      (Nat.le_mul_of_pos_left N two_pos).trans (Nat.le_mul_of_pos_left _ hw0)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h3)
      fun _ _ _ => hf0 _ _).trans ?_
    rw [← h1]
    exact hsum.sum_le_tsum _ fun k _ => hg0 k
  -- choose one block in each pair
  obtain ⟨E₁, hE₁sub, hE₁card, hE₁div⟩ := exists_selection
    (J := {θ | InSpec 1 a D₀ θ} \ {0}) (hD₀c.mono Set.sdiff_subset)
    (fun k => Finset.Ico (2 * k) (2 * k + 2)) (K := 2) (fun k => by simp)
    (fun θ x => ∑ n ∈ blk x, f θ n) (fun _ _ => Finset.sum_nonneg fun _ _ => hf0 _ _)
    (fun θ hθ hsum => hθ.2 (hspec θ (by
      rw [hInSpec, Set.indicator_univ]
      exact hblocksum θ _ (fun _ => rfl) hsum)))
  have hc : ∀ k, ∃ c, (c = 2 * k ∨ c = 2 * k + 1) ∧ E₁ k ⊆ {c} := by
    intro k
    rcases (E₁ k).eq_empty_or_nonempty with h | ⟨c, hc⟩
    · exact ⟨2 * k, Or.inl rfl, by simp [h]⟩
    · have h1 := Finset.mem_Ico.1 (hE₁sub k hc)
      refine ⟨c, by omega, fun x hx => ?_⟩
      rw [Finset.mem_singleton]
      exact Finset.card_le_one.1 (hE₁card k) x hx c hc
  choose c hc hcE using hc
  have hc2 : ∀ k, c k / 2 = k := fun k => by
    rcases hc k with h | h <;> omega
  set Y : Set ℕ := {n | c (n / w / 2) = n / w} with hY
  set T : Set ℕ := {n | n % w = s - 1 ∧ c (n / w / 2) ≠ n / w} with hT
  have hYdiv : ∀ θ, θ ≠ 0 → InSpec 1 a D₀ θ → ¬ InSpec 1 a Y θ := by
    intro θ hθ0 hθD hθY
    refine hE₁div θ ⟨hθD, hθ0⟩ ?_
    have hg0 : ∀ n, 0 ≤ Y.indicator (f θ) n := fun n =>
      Set.indicator_nonneg (fun _ _ => hf0 _ _) n
    have h1 : Summable fun k => ∑ n ∈ blk (c k), f θ n := by
      refine summable_of_sum_range_le (c := ∑' n, Y.indicator (f θ) n)
        (fun _ => Finset.sum_nonneg fun _ _ => hf0 _ _) fun N => ?_
      have h2 : ∀ k, ∑ n ∈ blk (c k), f θ n = ∑ n ∈ blk (c k), Y.indicator (f θ) n := by
        intro k
        refine Finset.sum_congr rfl fun n hn => (Set.indicator_of_mem ?_ _).symm
        rw [hblk] at hn
        change c (n / w / 2) = n / w
        rw [hn, hc2]
      simp_rw [h2]
      rw [← Finset.sum_biUnion]
      · exact ((hInSpec _ _).1 hθY).sum_le_tsum _ fun n _ => hg0 n
      intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun n hx hy => hxy ?_
      rw [hblk] at hx hy
      rw [← hc2 x, ← hc2 y, ← hx, ← hy]
    refine h1.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hf0 _ _) fun k => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (hcE k)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => hf0 _ _).trans ?_
    rw [Finset.sum_singleton]
  have hTwin : ∀ n, ∃ m ∈ T, n ≤ m ∧ m < n + 4 * w := by
    intro n
    have h1 := Nat.div_add_mod n w
    have h2 := Nat.mod_lt n hw0
    set j := (n / w + 2) / 2 with hj
    have h3 : ∃ u, (u = 2 * j ∨ u = 2 * j + 1) ∧ c j ≠ u := by
      rcases hc j with h | h
      · exact ⟨2 * j + 1, Or.inr rfl, by omega⟩
      · exact ⟨2 * j, Or.inl rfl, by omega⟩
    obtain ⟨u, hu, hcu⟩ := h3
    have hu1 : n / w + 1 ≤ u := by omega
    have hu2 : u ≤ n / w + 3 := by omega
    have huj : u / 2 = j := by omega
    refine ⟨w * u + (s - 1), ⟨hmod u, ?_⟩, ?_, ?_⟩
    · rw [hdiv, huj]
      exact hcu
    · have := Nat.mul_le_mul_left w hu1
      rw [mul_add, mul_one] at this
      omega
    · have := Nat.mul_le_mul_left w hu2
      rw [mul_add] at this
      omega
  have hTc : ∀ q, q ≠ 0 → {θ | InSpec q a T θ}.Countable := fun q hq =>
    countable_inSpec hr ha hmono hpos hTwin hq
  -- choose one element in each run of chosen blocks
  set adj : ℕ → Prop := fun j => c j = 2 * j + 1 ∧ c (j + 1) = 2 * j + 2 with hadj
  set G : ℕ → Finset ℕ := fun j =>
    if 0 < j ∧ adj (j - 1) then ∅ else blk (c j) ∪ (if adj j then blk (c (j + 1)) else ∅)
    with hG
  have hGblk : ∀ j n, n ∈ G j → c (n / w / 2) = n / w ∧
      (if 0 < n / w / 2 ∧ adj (n / w / 2 - 1) then n / w / 2 - 1 else n / w / 2) = j := by
    intro j n hn
    simp only [hG] at hn
    split_ifs at hn with h1 h2
    · simp at hn
    · rw [Finset.mem_union, hblk, hblk] at hn
      rcases hn with hn | hn
      · rw [hn, hc2]
        exact ⟨rfl, ite_eq_right h1⟩
      · have h3 : n / w / 2 = j + 1 := by rw [hn, hc2]
        rw [h3]
        refine ⟨hn.symm, ?_⟩
        rw [ite_eq_left ⟨Nat.succ_pos j, by simpa using h2⟩]
        rfl
    · rw [Finset.union_empty, hblk] at hn
      rw [hn, hc2]
      exact ⟨rfl, ite_eq_right h1⟩
  have hcover : ∀ n ∈ Y, ∃ j, n ∈ G j := by
    intro n hn
    set k := n / w / 2 with hk
    have hn' : c k = n / w := hn
    by_cases h : 0 < k ∧ adj (k - 1)
    · refine ⟨k - 1, ?_⟩
      have h' : ¬ (0 < k - 1 ∧ adj (k - 1 - 1)) := by
        rintro ⟨h1, h2⟩
        have h3 := h2.2
        have h4 := h.2.1
        rw [show k - 1 - 1 + 1 = k - 1 by omega] at h3
        omega
      simp only [hG]
      rw [ite_eq_right h', ite_eq_left h.2, show k - 1 + 1 = k by omega, Finset.mem_union, hblk, hblk]
      exact Or.inr hn'.symm
    · refine ⟨k, ?_⟩
      simp only [hG]
      rw [ite_eq_right h, Finset.mem_union, hblk]
      exact Or.inl hn'.symm
  have hGcard : ∀ j, (G j).card ≤ 2 * w := by
    intro j
    have h1 : ∀ k, (blk k).card = w := fun k => by simp [blk]
    simp only [hG]
    split_ifs
    · simp
    · refine (Finset.card_union_le _ _).trans ?_
      rw [h1, h1]
      omega
    · rw [Finset.union_empty, h1]
      omega
  obtain ⟨E, hEsub, hEcard, hEdiv⟩ := exists_selection
    (J := {θ | InSpec 1 a T θ} \ {0}) ((hTc 1 one_ne_zero).mono Set.sdiff_subset)
    G hGcard f hf0 (by
      intro θ hθ hsum
      have hθY : InSpec 1 a Y θ := by
        rw [hInSpec]
        have hg0 : ∀ n, 0 ≤ Y.indicator (f θ) n := fun n =>
          Set.indicator_nonneg (fun _ _ => hf0 _ _) n
        refine summable_of_sum_le (c := ∑' j, ∑ x ∈ G j, f θ x) hg0 fun F => ?_
        choose J hJ using hcover
        set S := F.filter (· ∈ Y) with hS
        have h1 : ∑ n ∈ F, Y.indicator (f θ) n = ∑ n ∈ S, f θ n := by
          rw [hS, Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ => by rw [Set.indicator_apply]
        set I : Finset ℕ := S.image (fun n => if 0 < n / w / 2 ∧ adj (n / w / 2 - 1)
          then n / w / 2 - 1 else n / w / 2) with hI
        have h2 : S ⊆ I.biUnion G := by
          intro n hn
          have hnY : n ∈ Y := (Finset.mem_filter.1 hn).2
          refine Finset.mem_biUnion.2 ⟨J n hnY, ?_, hJ n hnY⟩
          exact Finset.mem_image.2 ⟨n, hn, (hGblk _ _ (hJ n hnY)).2⟩
        have h3 : (I : Set ℕ).PairwiseDisjoint G := by
          intro x _ y _ hxy
          refine Finset.disjoint_left.2 fun n hx hy => hxy ?_
          rw [← (hGblk _ _ hx).2, ← (hGblk _ _ hy).2]
        rw [h1]
        refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => hf0 _ _).trans ?_
        rw [Finset.sum_biUnion h3]
        exact hsum.sum_le_tsum _ fun j _ => Finset.sum_nonneg fun _ _ => hf0 _ _
      have hθD : InSpec 1 a D₀ θ := by
        rw [hInSpec]
        refine (((hInSpec _ _).1 hθ.1).add ((hInSpec _ _).1 hθY)).of_nonneg_of_le
          (fun n => Set.indicator_nonneg (fun _ _ => hf0 _ _) n) fun n => ?_
        have h0 : ∀ I : Set ℕ, 0 ≤ I.indicator (f θ) n := fun I =>
          Set.indicator_nonneg (fun _ _ => hf0 _ _) n
        by_cases hn : n ∈ D₀
        · rw [Set.indicator_of_mem hn]
          by_cases h : c (n / w / 2) = n / w
          · have : n ∈ Y := h
            rw [Set.indicator_of_mem this]
            linarith [h0 T]
          · have : n ∈ T := ⟨hn, h⟩
            rw [Set.indicator_of_mem this]
            linarith [h0 Y]
        · rw [Set.indicator_of_notMem hn]
          linarith [h0 T, h0 Y]
      exact hYdiv θ hθ.2 hθD hθY)
  set C : Set ℕ := T ∪ {n | ∃ j, n ∈ E j} with hC
  have hEY : ∀ n j, n ∈ E j → c (n / w / 2) = n / w ∧
      (if 0 < n / w / 2 ∧ adj (n / w / 2 - 1) then n / w / 2 - 1 else n / w / 2) = j :=
    fun n j h => hGblk j n (hEsub j h)
  refine ⟨C, ?_, ?_, ?_⟩
  · have hfar : ∀ n m, n / w + 2 ≤ m / w → n + s ≤ m := by
      intro n m h
      have h1 := Nat.div_add_mod n w
      have h2 := Nat.mod_lt n hw0
      have h3 := Nat.div_add_mod m w
      have := Nat.mul_le_mul_left w h
      rw [mul_add] at this
      omega
    have hTE : ∀ n ∈ T, ∀ m j, m ∈ E j → (n < m → n + s ≤ m) ∧ (m < n → m + s ≤ n) := by
      intro n hn m j hm
      have h1 := hn.1
      have h2 := (hEY m j hm).1
      have h3 := hn.2
      have h4 : n / w ≠ m / w := by
        intro h
        rw [h] at h3
        exact h3 h2
      have h5 := Nat.div_add_mod n w
      have h6 := Nat.div_add_mod m w
      have h7 := Nat.mod_lt m hw0
      constructor
      · intro hlt
        have : n / w ≤ m / w := Nat.div_le_div_right hlt.le
        have := Nat.mul_le_mul_left w (show n / w + 1 ≤ m / w by omega)
        rw [mul_add, mul_one] at this
        omega
      · intro hlt
        have : m / w ≤ n / w := Nat.div_le_div_right hlt.le
        have := Nat.mul_le_mul_left w (show m / w + 1 ≤ n / w by omega)
        rw [mul_add, mul_one] at this
        omega
    intro n hn m hm hnm
    rcases hn with hn | ⟨j, hn⟩ <;> rcases hm with hm | ⟨k, hm⟩
    · have h1 := hn.1
      have h2 := hm.1
      have h5 := Nat.div_add_mod n w
      have h6 := Nat.div_add_mod m w
      have : n / w ≤ m / w := Nat.div_le_div_right hnm.le
      have h7 : n / w ≠ m / w := by
        intro h
        rw [h] at h5
        omega
      have := Nat.mul_le_mul_left w (show n / w + 1 ≤ m / w by omega)
      rw [mul_add, mul_one] at this
      omega
    · exact (hTE n hn m k hm).1 hnm
    · exact (hTE m hm n j hn).2 hnm
    · have h1 := hEY n j hn
      have h2 := hEY m k hm
      have h3 : n / w ≤ m / w := Nat.div_le_div_right hnm.le
      by_cases hjk : j = k
      · subst hjk
        have := Finset.card_le_one.1 (hEcard j) n hn m hm
        omega
      refine hfar n m ?_
      by_contra hcon
      apply hjk
      rw [← h1.2, ← h2.2]
      rcases (show m / w = n / w ∨ m / w = n / w + 1 by omega) with h | h
      · rw [h]
      have hx := h1.1
      have hy := h2.1
      rw [h] at hy ⊢
      set b := n / w with hb
      have hbc := hc (b / 2)
      have hbc' := hc ((b + 1) / 2)
      have hodd : b = 2 * (b / 2) + 1 ∧ (b + 1) / 2 = b / 2 + 1 := by
        rcases Nat.even_or_odd' b with ⟨t, ht | ht⟩
        · have h9 : (b + 1) / 2 = b / 2 := by omega
          rw [h9] at hy
          omega
        · omega
      rw [hodd.2] at hy
      have ha' : adj (b / 2) := by
        refine ⟨by omega, ?_⟩
        omega
      have hna : ¬ (0 < b / 2 ∧ adj (b / 2 - 1)) := by
        rintro ⟨h0, h4⟩
        have h5 := h4.2
        rw [show b / 2 - 1 + 1 = b / 2 by omega] at h5
        omega
      rw [ite_eq_right hna, hodd.2, ite_eq_left ⟨Nat.succ_pos _, by simpa using ha'⟩]
      rfl
  · intro θ hθ
    have hθC := (hInSpec _ _).1 hθ
    have hθT : InSpec 1 a T θ := by
      rw [hInSpec]
      refine hθC.of_nonneg_of_le (fun n => Set.indicator_nonneg (fun _ _ => hf0 _ _) n)
        fun n => ?_
      exact Set.indicator_le_indicator_of_subset Set.subset_union_left (fun _ => hf0 _ _) n
    by_contra hθ0
    refine hEdiv θ ⟨hθT, hθ0⟩ ?_
    refine summable_of_sum_range_le (c := ∑' n, C.indicator (f θ) n)
      (fun _ => Finset.sum_nonneg fun _ _ => hf0 _ _) fun N => ?_
    have h1 : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint E := by
      intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun n hx hy => hxy ?_
      rw [← (hEY _ _ hx).2, ← (hEY _ _ hy).2]
    have h2 : ∑ j ∈ Finset.range N, ∑ x ∈ E j, f θ x
        = ∑ x ∈ (Finset.range N).biUnion E, C.indicator (f θ) x := by
      rw [Finset.sum_biUnion h1]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => ?_
      rw [Set.indicator_of_mem (show x ∈ C from Or.inr ⟨j, hx⟩)]
    rw [h2]
    exact hθC.sum_le_tsum _ fun n _ => Set.indicator_nonneg (fun _ _ => hf0 _ _) n
  · refine (hTc 2 two_ne_zero).mono fun θ hθ => ?_
    change InSpec 2 a T θ
    refine Summable.of_nonneg_of_le
      (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) (fun n => ?_) hθ
    exact Set.indicator_le_indicator_of_subset Set.subset_union_left
      (fun _ => by positivity) n

/-- **Completeness below the plastic constant** for sequences with trivial spectrum. -/
theorem complete_of_trivial_spec {a : ℕ → ℕ} {r : ℝ} (hr : 1 < r) (hr3 : r ^ 3 < r + 1)
    (ha : ∀ n, (a (n + 1) : ℝ) ≤ r * a n) (hmono : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hspec : ∀ θ, InSpec 1 a Set.univ θ → θ = 0) : IsComplete' (FS a Set.univ) := by
  classical
  obtain ⟨L, hL⟩ := exists_L hr hr3
  obtain ⟨C, hsep, hC1, hC2⟩ :=
    exists_sparse hr.le ha hmono hpos hspec (s := 2 * L + 2) (by omega)
  have h1 := syndetic_alternate hr ha hpos hL hsep (i := 0) (by omega)
  have h2 := syndetic_alternate hr ha hpos hL hsep (i := 1) (by omega)
  refine (complete_of_three (a := a) ?_ ?_ ?_ h1 h2 hC1 hC2).mono
    fun m hm => FS_mono a (Set.subset_univ _) hm
  · refine Set.disjoint_left.2 fun n h0 h1 => ?_
    have := h0.2.symm.trans h1.2
    omega
  · exact Set.disjoint_left.2 fun n h0 h => h0.1 h
  · exact Set.disjoint_left.2 fun n h0 h => h0.1 h

end Erdos349
