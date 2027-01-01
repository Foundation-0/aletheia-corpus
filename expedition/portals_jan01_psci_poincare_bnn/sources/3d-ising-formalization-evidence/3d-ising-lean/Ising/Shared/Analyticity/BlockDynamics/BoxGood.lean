import Ising.Shared.Analyticity.BlockDynamics.BoxDefs
import Ising.Shared.Analyticity.BlockDynamics.RelaxBound

/-!
# Stage E of the Ott route: good space-time boxes

* `ottBox_good_global_iff` (**E0**): on a good box the global chain coincides on the core with the
  local plus chain during the slab (from the sandwich C3).
* `ottBox_good_local` (**E1**): goodness of the box `(j, k)` depends only on the coins and codes at
  `(t, w)` with `(k - 2) K < t ≤ k K` and `w` within sup-distance `2 L + 3 l + 2` of the centre
  `v_j` (from C6).
* `ottBox_prob_not_good_le` (**E2**): a box with `k ≥ 3` is bad with probability at most
  `ottConst_eps l L K` (union bound over the core and the slab, from D).
* `ottBox_prob_all_not_good_le` (**E3**): all boxes of a finite set `Γ` of boxes with `k ≥ 3` are
  bad with probability at most `ε^{|Γ| / 375}` (greedy independent subset; a box depends on at
  most `375 = 5³ · 3` boxes, itself included, when `L ≥ 3 l + 1`). This replaces the
  Liggett–Schonmann–Stacey domination in Ott's proof.
-/

namespace Ising3D

/-- **E0.** On a good box `(j, k)`, the global chain agrees with the local plus chain on the core
of `j` at every time of the slab `((k - 1) K, k K]`. -/
theorem ottBox_good_global_iff {Λ : Finset Site} {l S L K : ℕ} {ν : OttNoise} (hν : ν.init ⊆ Λ)
    {j : Site} {k : ℕ} (hgood : ottBox_good Λ l S L K ν j k) {t : ℕ}
    (ht : t ∈ Finset.Ioc ((k - 1) * K) (k * K)) {x : Site} (hx : x ∈ ottBox_core Λ L j) :
    x ∈ ottDyn_global Λ l S ν t ↔
      x ∈ ottDyn_plus Λ (ottBox_dom Λ L j) l S ν ((k - 2) * K) t := by
  have ht0 : (k - 2) * K ≤ t :=
    (Nat.mul_le_mul_right K (by omega)).trans (Finset.mem_Ioc.1 ht).1.le
  obtain ⟨h1, h2⟩ := ottDyn_sandwich (ottBox_dom_subset Λ L j) l S hν ht0
  exact ⟨fun h ↦ (hgood.2 t ht x hx).2 (h2 h), fun h ↦ h1 h⟩

/-- **E1 (locality of goodness).** If two noises have the same coins and codes at all `(t, w)`
with `(k - 2) K < t ≤ k K` and `w` within sup-distance `2 L + 3 l + 2` of the centre `v_j`, then
the box `(j, k)` is good for both or for neither. -/
theorem ottBox_good_local (Λ : Finset Site) (l S L K : ℕ) {ν ν' : OttNoise} (j : Site) (k : ℕ)
    (hcoin : ∀ t, (k - 2) * K < t → t ≤ k * K →
      ∀ w ∈ ottBlock_ball (ottBox_centre L j) (2 * L + 3 * l + 2), ν.coin t w = ν'.coin t w)
    (hcode : ∀ t, (k - 2) * K < t → t ≤ k * K →
      ∀ w ∈ ottBlock_ball (ottBox_centre L j) (2 * L + 3 * l + 2),
        ∀ (s : ℕ) (x : Site), ν.code t w s x = ν'.code t w s x) :
    ottBox_good Λ l S L K ν j k ↔ ottBox_good Λ l S L K ν' j k := by
  have hball : ∀ x ∈ ottBox_dom Λ L j, ∀ (r : ℕ), r ≤ 3 * l + 2 → ∀ w ∈ ottBlock_ball x r,
      w ∈ ottBlock_ball (ottBox_centre L j) (2 * L + 3 * l + 2) := fun x hx r hr w hw ↦
    ottBlock_ball_mono _ (by omega) (ottBlock_mem_ball_add (Finset.mem_inter.1 hx).2 hw)
  have key : ∀ (σ₀ : Finset Site) (t : ℕ), t ≤ k * K →
      ottDyn_run Λ (ottBox_dom Λ L j) l S ν ((k - 2) * K) σ₀ (t - (k - 2) * K) =
        ottDyn_run Λ (ottBox_dom Λ L j) l S ν' ((k - 2) * K) σ₀ (t - (k - 2) * K) := by
    intro σ₀ t ht
    have hle : ∀ t', (k - 2) * K < t' → t' ≤ (k - 2) * K + (t - (k - 2) * K) → t' ≤ k * K := by
      intro t' h1 h2
      generalize (k - 2) * K = a at h1 h2
      generalize k * K = b at ht ⊢
      omega
    exact ottDyn_run_local Λ _ l S _ σ₀ _
      (fun t' h1 h2 x hx w hw ↦ hcoin t' h1 (hle t' h1 h2) w (hball x hx _ le_rfl w hw))
      (fun t' h1 h2 x hx w hw ↦ hcode t' h1 (hle t' h1 h2) w (hball x hx _ (by omega) w hw))
  unfold ottBox_good ottDyn_plus ottDyn_minus
  refine and_congr Iff.rfl (forall₂_congr fun t ht ↦ ?_)
  rw [key ∅ t (Finset.mem_Ioc.1 ht).2, key Λ t (Finset.mem_Ioc.1 ht).2]

/-- The core of a block has at most `(3 L + 1)³` sites. -/
theorem ottBox_card_core_le (Λ : Finset Site) (L : ℕ) (j : Site) :
    ((ottBox_core Λ L j).card : ℝ) ≤ (3 * (L : ℝ) + 1) ^ 3 := by
  have h1 : (ottBox_core Λ L j).card ≤ (2 * (3 * L / 2) + 1) ^ 3 := by
    rw [← ottBlock_card_ball (ottBox_centre L j)]
    exact Finset.card_le_card Finset.inter_subset_right
  have h2 : (2 * (3 * L / 2) + 1) ^ 3 ≤ (3 * L + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  exact_mod_cast h1.trans h2

/-- Every site of `Λ` within sup-distance `⌊L / 2⌋` of a site of the core of the block `j` lies in
the domain `R_j`. -/
theorem ottBox_mem_dom_of_core {Λ : Finset Site} {L : ℕ} {j x y : Site}
    (hx : x ∈ ottBox_core Λ L j) (hy : y ∈ Λ) (hyx : y ∈ ottBlock_ball x (L / 2)) :
    y ∈ ottBox_dom Λ L j :=
  Finset.mem_inter.2 ⟨hy, ottBlock_ball_mono _ (by omega)
    (ottBlock_mem_ball_add (Finset.mem_inter.1 hx).2 hyx)⟩

/-- At a site of the core of the block `j` and a time of the slab `((k - 1) K, k K]`, `k ≥ 3`, the
local chains on `R_j` started at time `(k - 2) K` disagree with probability at most
`λ^K + 4 λ^{⌊L/2⌋ / (2 l + 2) - 2}` (from D with `d = ⌊L / 2⌋`). -/
theorem ottBox_rho_core_le {β : ℝ} {l S : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (Λ : Finset Site) (L K T : ℕ) (j : Site) {k : ℕ} (hk : 3 ≤ k)
    (hkT : k * K ≤ T) {t : ℕ} (ht : t ∈ Finset.Ioc ((k - 1) * K) (k * K)) {x : Site}
    (hx : x ∈ ottBox_core Λ L j) :
    ottRelax_rho β Λ (ottBox_dom Λ L j) l S T ((k - 2) * K) t x ≤
      ottConst_lam l ^ K + 4 * ottConst_lam l ^ (L / 2 / (2 * l + 2) - 2) := by
  obtain ⟨ht1, ht2⟩ := Finset.mem_Ioc.1 ht
  have hkk : (k - 1) * K = (k - 2) * K + K := by
    have h : k - 1 = k - 2 + 1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul]
  rw [hkk] at ht1
  generalize (k - 2) * K = a at ht1 ⊢
  refine (ottRelax_rho_le hB hS (ottBox_dom_subset Λ L j) (by omega) (ht2.trans hkT)
    (ottBox_core_subset_dom Λ L j hx) (L / 2)
    fun y hy hyx ↦ ottBox_mem_dom_of_core hx hy hyx).trans ?_
  have hpow : ottConst_lam l ^ (t - a) ≤ ottConst_lam l ^ K :=
    pow_le_pow_of_le_one (ottConst_lam_pos l).le (ottConst_lam_lt_one l).le (by omega)
  linarith

/-- **E2.** If `ottConst_blockOK β l` and `ottConst_sweepOK β l S` hold, a space-time box
`(j, k)` with `k ≥ 3` and `k K ≤ T` is bad with probability at most `ottConst_eps l L K`. -/
theorem ottBox_prob_not_good_le {β : ℝ} {l S : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (Λ : Finset Site) (L K T : ℕ) (j : Site) {k : ℕ} (hk : 3 ≤ k)
    (hkT : k * K ≤ T) :
    ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) j k) ≤
      ottConst_eps l L K := by
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hlam : 0 ≤ ottConst_lam l := (ottConst_lam_pos l).le
  have hc0 : 0 ≤ ottConst_lam l ^ K + 4 * ottConst_lam l ^ (L / 2 / (2 * l + 2) - 2) :=
    add_nonneg (pow_nonneg hlam _) (mul_nonneg (by norm_num) (pow_nonneg hlam _))
  have hmono : ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) j k) ≤
      ottProb_prob β (ottConst_q l) Λ l S T (fun ω ↦ ∃ t ∈ Finset.Ioc ((k - 1) * K) (k * K),
        ∃ x ∈ ottBox_core Λ L j,
          ¬(x ∈ ottDyn_plus Λ (ottBox_dom Λ L j) l S (ottProb_noise Λ l S T ω) ((k - 2) * K) t ↔
            x ∈ ottDyn_minus Λ (ottBox_dom Λ L j) l S (ottProb_noise Λ l S T ω)
              ((k - 2) * K) t)) := by
    refine ottProb_prob_mono hβ hq hq1 fun ω hω ↦ ?_
    by_contra hcon
    refine hω ⟨hk, fun t ht x hx ↦ ?_⟩
    by_contra hne
    exact hcon ⟨t, ht, x, hx, hne⟩
  have hterm : ∀ t ∈ Finset.Ioc ((k - 1) * K) (k * K),
      ottProb_prob β (ottConst_q l) Λ l S T (fun ω ↦ ∃ x ∈ ottBox_core Λ L j,
          ¬(x ∈ ottDyn_plus Λ (ottBox_dom Λ L j) l S (ottProb_noise Λ l S T ω) ((k - 2) * K) t ↔
            x ∈ ottDyn_minus Λ (ottBox_dom Λ L j) l S (ottProb_noise Λ l S T ω)
              ((k - 2) * K) t)) ≤
        (3 * (L : ℝ) + 1) ^ 3 *
          (ottConst_lam l ^ K + 4 * ottConst_lam l ^ (L / 2 / (2 * l + 2) - 2)) := by
    intro t ht
    refine (ottProb_prob_exists_le_sum hβ hq hq1 _ _).trans ?_
    refine (Finset.sum_le_sum fun x hx ↦ ottBox_rho_core_le hB hS Λ L K T j hk hkT ht hx).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ottBox_card_core_le Λ L j) hc0
  have h1 : (k - 1) * K = k * K - K := by rw [Nat.sub_mul, Nat.one_mul]
  have h2 : K ≤ k * K := Nat.le_mul_of_pos_left K (by omega)
  have hcard : k * K - (k - 1) * K = K := by
    rw [h1]
    omega
  refine hmono.trans ((ottProb_prob_exists_le_sum hβ hq hq1 _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Ioc, hcard, nsmul_eq_mul, ottConst_eps]
  ring

/-- **Greedy extraction.** Let `r` be a reflexive and symmetric relation such that, for every
`b ∈ Γ`, the elements of `Γ` related to `b` lie in a set of at most `m` elements. Then `Γ`
contains a subset `Γ'` of pairwise unrelated elements with `|Γ| ≤ m |Γ'|`. -/
theorem ottBox_exists_sparse_subset {α : Type*} (r : α → α → Prop) (hrefl : ∀ a, r a a)
    (hsymm : ∀ a b, r a b → r b a) (m : ℕ) (Γ : Finset α)
    (hm : ∀ b ∈ Γ, ∃ s : Finset α, s.card ≤ m ∧ ∀ a ∈ Γ, r b a → a ∈ s) :
    ∃ Γ' ⊆ Γ, (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → ¬r a b) ∧ Γ.card ≤ m * Γ'.card := by
  classical
  induction Γ using Finset.strongInduction with
  | H Γ ih =>
    rcases Γ.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    obtain ⟨s, hs, hbs⟩ := hm b hb
    have hsub : Γ.filter (fun a ↦ ¬r b a) ⊂ Γ :=
      Finset.filter_ssubset.2 ⟨b, hb, not_not.2 (hrefl b)⟩
    obtain ⟨Γ', hΓ', hfar, hcard⟩ := ih _ hsub fun a ha ↦ by
      obtain ⟨s', hs', has'⟩ := hm a (Finset.mem_of_mem_filter a ha)
      exact ⟨s', hs', fun c hc hac ↦ has' c (Finset.mem_of_mem_filter c hc) hac⟩
    have hbΓ' : b ∉ Γ' := fun h ↦ (Finset.mem_filter.1 (hΓ' h)).2 (hrefl b)
    refine ⟨insert b Γ', Finset.insert_subset hb (hΓ'.trans (Finset.filter_subset _ _)), ?_, ?_⟩
    · intro a ha c hc hac
      rcases Finset.mem_insert.1 ha with ha' | ha'
      · rcases Finset.mem_insert.1 hc with hc' | hc'
        · exact absurd (ha'.trans hc'.symm) hac
        · rw [ha']
          exact (Finset.mem_filter.1 (hΓ' hc')).2
      · rcases Finset.mem_insert.1 hc with hc' | hc'
        · rw [hc']
          exact fun h ↦ (Finset.mem_filter.1 (hΓ' ha')).2 (hsymm _ _ h)
        · exact hfar a ha' c hc' hac
    · have h1 : (Γ.filter (fun a ↦ r b a)).card ≤ m :=
        (Finset.card_le_card fun a ha ↦
          hbs a (Finset.mem_of_mem_filter a ha) (Finset.mem_filter.1 ha).2).trans hs
      have h2 := Finset.card_filter_add_card_filter_not (s := Γ) (fun a ↦ r b a)
      rw [Finset.card_insert_of_notMem hbΓ', Nat.mul_succ]
      omega

/-- The step and the block centre `(t, w)` of a coin or code coordinate of the sample space (the
coordinate `(i, w, …)`, `i : Fin T`, belongs to the step `t = i + 1`); `none` for the initial
configuration. -/
def ottBox_slotOf (Λ : Finset Site) (l S T : ℕ) : ottProb_idx Λ l S T → Option (ℕ × Site)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl c) => some (c.1.1 + 1, c.2.1)
  | Sum.inr (Sum.inr c) => some (c.1.1 + 1, c.2.1.1)

open Classical in
/-- The coordinates on which the goodness of the space-time box `b = (j, k)` depends (E1): the
coins and codes of the steps `t` with `(k - 2) K < t ≤ k K` at the centres `w` within
sup-distance `2 L + 3 l + 2` of `v_j`. -/
noncomputable def ottBox_coords (Λ : Finset Site) (l S T L K : ℕ) (b : Site × ℕ) :
    Finset (ottProb_idx Λ l S T) :=
  Finset.univ.filter fun i ↦ ∃ t w, ottBox_slotOf Λ l S T i = some (t, w) ∧
    (b.2 - 2) * K < t ∧ t ≤ b.2 * K ∧ w ∈ ottBlock_ball (ottBox_centre L b.1) (2 * L + 3 * l + 2)

/-- Membership in the set of coordinates of a space-time box. -/
theorem ottBox_mem_coords {Λ : Finset Site} {l S T L K : ℕ} {b : Site × ℕ}
    {i : ottProb_idx Λ l S T} :
    i ∈ ottBox_coords Λ l S T L K b ↔ ∃ t w, ottBox_slotOf Λ l S T i = some (t, w) ∧
      (b.2 - 2) * K < t ∧ t ≤ b.2 * K ∧
        w ∈ ottBlock_ball (ottBox_centre L b.1) (2 * L + 3 * l + 2) := by
  simp only [ottBox_coords, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Locality on the sample space.** Two samples that agree on the coordinates of the box `b`
make `b` good for both noises or for neither (from E1). -/
theorem ottBox_good_congr_coords {Λ : Finset Site} {l S T L K : ℕ} (b : Site × ℕ)
    {ω ω' : ottProb_space Λ l S T} (h : ∀ i ∈ ottBox_coords Λ l S T L K b, ω i = ω' i) :
    ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2 ↔
      ottBox_good Λ l S L K (ottProb_noise Λ l S T ω') b.1 b.2 := by
  refine ottBox_good_local Λ l S L K b.1 b.2 (fun t h1 h2 w hw ↦ ?_)
    (fun t h1 h2 w hw s x ↦ ?_)
  · by_cases hc : (1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l
    · rw [ottProb_noise_coin Λ l S T ω hc, ottProb_noise_coin Λ l S T ω' hc]
      refine h _ (ottBox_mem_coords.2 ⟨t, w, ?_, h1, h2, hw⟩)
      simp only [ottBox_slotOf, Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    · rw [ottProb_noise_coin_of_not Λ l S T ω hc, ottProb_noise_coin_of_not Λ l S T ω' hc]
  · by_cases hc : ((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l) ∧ s < S ∧ x ∈ Λ
    · rw [ottProb_noise_code Λ l S T ω hc, ottProb_noise_code Λ l S T ω' hc]
      refine h _ (ottBox_mem_coords.2 ⟨t, w, ?_, h1, h2, hw⟩)
      simp only [ottBox_slotOf, Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    · rw [ottProb_noise_code_of_not Λ l S T ω hc, ottProb_noise_code_of_not Λ l S T ω' hc]

/-- If `L ≥ 3 l + 1`, two space-time boxes `b`, `b'` that are not close (block indices at
sup-distance at least `3`, or slab indices differing by at least `2`) depend on disjoint sets of
coordinates. -/
theorem ottBox_coords_disjoint {Λ : Finset Site} {l S T L K : ℕ} (hL : 3 * l + 1 ≤ L)
    {b b' : Site × ℕ} (h : ¬(b'.1 ∈ ottBlock_ball b.1 2 ∧ b.2 ≤ b'.2 + 1 ∧ b'.2 ≤ b.2 + 1)) :
    Disjoint (ottBox_coords Λ l S T L K b) (ottBox_coords Λ l S T L K b') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨t, w, hs, h1, h2, hw⟩ := ottBox_mem_coords.1 hi
  obtain ⟨t', w', hs', h1', h2', hw'⟩ := ottBox_mem_coords.1 hi'
  rw [hs, Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  refine h ⟨ottBlock_mem_ball.2 fun c ↦ ?_, ?_, ?_⟩
  · have e1 := abs_le.1 (ottBlock_mem_ball.1 hw c)
    have e2 := abs_le.1 (ottBlock_mem_ball.1 hw' c)
    have hL' : (3 * l + 1 : ℤ) ≤ L := by exact_mod_cast hL
    have hl0 : (0 : ℤ) ≤ l := by positivity
    simp only [ottBox_centre] at e1 e2
    push_cast at e1 e2 ⊢
    rw [abs_le]
    constructor <;> by_contra hc <;> push Not at hc <;> nlinarith
  · by_contra hc
    have : b'.2 * K ≤ (b.2 - 2) * K := Nat.mul_le_mul_right K (by omega)
    omega
  · by_contra hc
    have : b.2 * K ≤ (b'.2 - 2) * K := Nat.mul_le_mul_right K (by omega)
    omega

/-- **E3 (Peierls input).** If `ottConst_blockOK β l`, `ottConst_sweepOK β l S` and
`L ≥ 3 l + 1` hold, then for every finite set `Γ` of space-time boxes with `k ≥ 3` and `k K ≤ T`,
all the boxes of `Γ` are bad with probability at most `ε^{|Γ| / 375}`, `ε = ottConst_eps l L K`
(real exponent). -/
theorem ottBox_prob_all_not_good_le {β : ℝ} {l S : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (Λ : Finset Site) {L : ℕ} (hL : 3 * l + 1 ≤ L) (K T : ℕ)
    (Γ : Finset (Site × ℕ)) (hΓ : ∀ b ∈ Γ, 3 ≤ b.2 ∧ b.2 * K ≤ T) :
    ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ∀ b ∈ Γ, ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2) ≤
      ottConst_eps l L K ^ ((Γ.card : ℝ) / 375) := by
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hlam : 0 ≤ ottConst_lam l := (ottConst_lam_pos l).le
  have heps : 0 ≤ ottConst_eps l L K := by
    unfold ottConst_eps
    positivity
  rcases le_or_gt (ottConst_eps l L K) 1 with heps1 | heps1
  swap
  · exact (ottProb_prob_le_one hβ hq hq1 _).trans (Real.one_le_rpow heps1.le (by positivity))
  have hm : ∀ b ∈ Γ, ∃ s : Finset (Site × ℕ), s.card ≤ 375 ∧ ∀ a ∈ Γ,
      (a.1 ∈ ottBlock_ball b.1 2 ∧ b.2 ≤ a.2 + 1 ∧ a.2 ≤ b.2 + 1) → a ∈ s := by
    intro b _
    refine ⟨ottBlock_ball b.1 2 ×ˢ Finset.Icc (b.2 - 1) (b.2 + 1), ?_, fun a _ ha ↦ ?_⟩
    · rw [Finset.card_product, ottBlock_card_ball, Nat.card_Icc]
      have : b.2 + 1 + 1 - (b.2 - 1) ≤ 3 := by omega
      calc (2 * 2 + 1) ^ 3 * (b.2 + 1 + 1 - (b.2 - 1)) ≤ (2 * 2 + 1) ^ 3 * 3 :=
            Nat.mul_le_mul_left _ this
        _ = 375 := by norm_num
    · rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨ha.1, by omega, by omega⟩
  obtain ⟨Γ', hsub, hfar, hcard⟩ := ottBox_exists_sparse_subset
    (fun b a : Site × ℕ ↦ a.1 ∈ ottBlock_ball b.1 2 ∧ b.2 ≤ a.2 + 1 ∧ a.2 ≤ b.2 + 1)
    (fun a ↦ ⟨ottBlock_self_mem_ball a.1 2, by omega, by omega⟩)
    (fun a b h ↦ ⟨ottBlock_mem_ball_comm.1 h.1, h.2.2, h.2.1⟩) 375 Γ hm
  have hfact : ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ∀ b ∈ Γ', ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2) =
      ∏ b ∈ Γ', ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2) := by
    simp only [ottProb_prob_eq_mean]
    unfold ottProb_mean
    rw [← ottPolymer_expect_prod _ (ottProb_sum_weight β (ottConst_q l) Λ l S T) Γ'
      (ottBox_coords Λ l S T L K)
      (fun b hb b' hb' hne ↦ ottBox_coords_disjoint hL (hfar b hb b' hb' hne))
      (fun b ω ↦ if ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2 then 1 else 0)
      fun b _ ω ω' hω ↦ by simp only [ottBox_good_congr_coords b hω]]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.prod_boole]
  have hle : ∏ b ∈ Γ', ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2) ≤
      ottConst_eps l L K ^ Γ'.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun b _ ↦ ottProb_prob_nonneg hβ hq hq1 _) fun b hb ↦
      ottBox_prob_not_good_le hB hS Λ L K T b.1 (hΓ b (hsub hb)).1 (hΓ b (hsub hb)).2
  have hexp : (Γ.card : ℝ) / 375 ≤ Γ'.card := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : Γ.card ≤ Γ'.card * 375)
  calc ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ∀ b ∈ Γ, ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2) ≤
      ottProb_prob β (ottConst_q l) Λ l S T
        (fun ω ↦ ∀ b ∈ Γ', ¬ottBox_good Λ l S L K (ottProb_noise Λ l S T ω) b.1 b.2) :=
        ottProb_prob_mono hβ hq hq1 fun ω h b hb ↦ h b (hsub hb)
    _ ≤ ottConst_eps l L K ^ Γ'.card := hfact ▸ hle
    _ = ottConst_eps l L K ^ (Γ'.card : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ottConst_eps l L K ^ ((Γ.card : ℝ) / 375) :=
        Real.rpow_le_rpow_of_exponent_ge' heps heps1 (by positivity) hexp

end Ising3D
