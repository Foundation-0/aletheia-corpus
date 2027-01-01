import Ising.Shared.Strips.LeadingCoefficients.Box
import Ising.Shared.Strips.LeadingCoefficients.Shift

/-!
# From histories anchored at the far faces to histories with a canonical seed

The histories of `hopLead_boxHistories N r n` (site set inside `[0, N]²` meeting both far
lines) and the histories whose initial state is a canonical seed (`hopLead_seeds r`) are two
sets of representatives of the translation classes of the histories with non-zero weight, as
soon as `N ≥ 2r - 1 + 2n`:

* a state with an all-odd spanning tree has extent `< 2r` (`hopLead_extent_of_mem_trees`), so
  its translate with least coordinates `0` is a seed;
* every site of a history with `n` moves is within distance `n` of the initial state
  (`hopLead_visited_near`), so a history with a seed as initial state has a translate inside
  `[0, N]²` meeting both far lines.

The path weight is translation invariant, hence (`hopLead_sum_boxHistories`, step B3) the two
sums of the path weights agree.
-/

open Finset

namespace Ising3D

/-- Two sets of representatives carry the same sum of an invariant weight: if `rel` is
symmetric and transitive, `w` is constant on related elements, every element of `X₁` with
non-zero weight is related to an element of `X₂` and conversely, and related elements of `X₁`
(resp. of `X₂`) are equal, then `Σ_{X₁} w = Σ_{X₂} w`. -/
theorem hopLead_sum_eq_of_transversals {α M : Type*} [AddCommMonoid M] (rel : α → α → Prop)
    (hsymm : ∀ x y, rel x y → rel y x) (htrans : ∀ x y z, rel x y → rel y z → rel x z)
    (w : α → M) (hw : ∀ x y, rel x y → w x = w y) (X₁ X₂ : Finset α)
    (h₁ : ∀ x ∈ X₁, w x ≠ 0 → ∃ y ∈ X₂, rel x y)
    (h₂ : ∀ y ∈ X₂, w y ≠ 0 → ∃ x ∈ X₁, rel y x)
    (u₁ : ∀ x ∈ X₁, ∀ x' ∈ X₁, rel x x' → x = x')
    (u₂ : ∀ y ∈ X₂, ∀ y' ∈ X₂, rel y y' → y = y') :
    ∑ x ∈ X₁, w x = ∑ y ∈ X₂, w y := by
  refine Finset.sum_bij_ne_zero (fun x hx hne ↦ (h₁ x hx hne).choose)
    (fun x hx hne ↦ (h₁ x hx hne).choose_spec.1) ?_ ?_
    (fun x hx hne ↦ hw _ _ (h₁ x hx hne).choose_spec.2)
  · intro a ha hane b hb hbne hab
    have h1 := (h₁ a ha hane).choose_spec.2
    have h2 := (h₁ b hb hbne).choose_spec.2
    rw [hab] at h1
    exact u₁ a ha b hb (htrans _ _ _ h1 (hsymm _ _ h2))
  · intro y hy hyne
    obtain ⟨x, hx, hyx⟩ := h₂ y hy hyne
    have hxne : w x ≠ 0 := by
      rw [← hw _ _ hyx]
      exact hyne
    have h1 := (h₁ x hx hxne).choose_spec
    exact ⟨x, hx, hxne, u₂ _ h1.1 _ hy (hsymm _ _ (htrans _ _ _ hyx h1.2))⟩

/-! ### Extents -/

/-- The coordinates of a hop vector lie in `[-1, 1]`. -/
theorem hopLead_dirVec_bound (d : HopDir) :
    -1 ≤ (hopDirVec d).1 ∧ (hopDirVec d).1 ≤ 1 ∧ -1 ≤ (hopDirVec d).2 ∧ (hopDirVec d).2 ≤ 1 := by
  cases d <;> simp [hopDirVec]

/-- Every site of a hard-core path is within distance `length` (in both coordinates) of a site
of the initial state. -/
theorem hopLead_visited_near {A : Finset (ℤ × ℤ)} {ms : List ((ℤ × ℤ) × HopDir)}
    (h : hopHardOK A ms) :
    ∀ p ∈ hopLead_visited A ms, ∃ q ∈ A, q.1 - ms.length ≤ p.1 ∧ p.1 ≤ q.1 + ms.length ∧
      q.2 - ms.length ≤ p.2 ∧ p.2 ≤ q.2 + ms.length := by
  induction ms generalizing A with
  | nil =>
    intro p hp
    exact ⟨p, hp, by simp⟩
  | cons m ms ih =>
    obtain ⟨h1, h2, h3⟩ := h
    intro p hp
    simp only [List.length_cons]
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ⟨p, hp, by omega⟩
    · obtain ⟨q, hq, hb⟩ := ih h3 p hp
      rcases Finset.mem_insert.mp hq with rfl | hq
      · have hv := hopLead_dirVec_bound m.2
        simp only [Prod.fst_add, Prod.snd_add] at hb
        exact ⟨m.1, h1, by omega⟩
      · exact ⟨q, Finset.mem_of_mem_erase hq, by omega⟩

/-- A state with an all-odd spanning tree has extent less than its number of sites, in both
directions. -/
theorem hopLead_extent_of_mem_trees {A : Finset (ℤ × ℤ)} {J : Finset Bond}
    (hJ : J ∈ hopLead_trees A) {p q : ℤ × ℤ} (hp : p ∈ A) (hq : q ∈ A) :
    q.1 - p.1 + 1 ≤ (A.card : ℤ) ∧ q.2 - p.2 + 1 ≤ (A.card : ℤ) := by
  rw [hopLead_mem_trees] at hJ
  have hr := hJ.1 _ (Finset.mem_map_of_mem hopLead_lift hp) _
    (Finset.mem_map_of_mem hopLead_lift hq)
  have h1 := sub_le_card_of_reachable hr 1
  have h2 := sub_le_card_of_reachable hr 2
  have hc := hJ.2.1
  rw [Finset.card_map] at hc
  rw [hopLead_lift_one, hopLead_lift_one] at h1
  rw [hopLead_lift_two, hopLead_lift_two] at h2
  omega

/-- A `2r`-state with an all-odd spanning tree has a translate that is a canonical seed: the
translate whose least coordinates are `0`. -/
theorem hopLead_exists_shift_mem_seeds {r : ℕ} (hr : 0 < r) {A : Finset (ℤ × ℤ)}
    (hc : A.card = 2 * r) {J : Finset Bond} (hJ : J ∈ hopLead_trees A) :
    ∃ p₁ ∈ A, ∃ p₂ ∈ A, hopLead_shiftSet (-p₁.1, -p₂.2) A ∈ hopLead_seeds r := by
  have hne' : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁, hmin₁⟩ := Finset.exists_min_image A (fun p : ℤ × ℤ ↦ p.1) hne'
  obtain ⟨p₂, hp₂, hmin₂⟩ := Finset.exists_min_image A (fun p : ℤ × ℤ ↦ p.2) hne'
  refine ⟨p₁, hp₁, p₂, hp₂, hopLead_mem_seeds.mpr
    ⟨?_, (hopLead_card_shiftSet _ _).trans hc, ?_, ?_⟩⟩
  · intro q hq
    have hq' : q - (-p₁.1, -p₂.2) ∈ A := hopLead_mem_shiftSet.mp hq
    have e1 := (hopLead_extent_of_mem_trees hJ hp₁ hq').1
    have e2 := (hopLead_extent_of_mem_trees hJ hp₂ hq').2
    have m1 := hmin₁ _ hq'
    have m2 := hmin₂ _ hq'
    rw [hopLead_mem_rect]
    simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2 m1 m2
    omega
  · exact ⟨p₁ + (-p₁.1, -p₂.2), hopLead_add_mem_shiftSet.mpr hp₁, add_neg_cancel _⟩
  · exact ⟨p₂ + (-p₁.1, -p₂.2), hopLead_add_mem_shiftSet.mpr hp₂, add_neg_cancel _⟩

/-- Two canonical seeds that are translates of each other are equal: the translation is `0`. -/
theorem hopLead_shift_eq_zero_of_mem_seeds {r : ℕ} {A : Finset (ℤ × ℤ)} {t : ℤ × ℤ}
    (hA : A ∈ hopLead_seeds r) (hA' : hopLead_shiftSet t A ∈ hopLead_seeds r) : t = 0 := by
  obtain ⟨hAr, -, ⟨a, ha, ha1⟩, ⟨b, hb, hb2⟩⟩ := hopLead_mem_seeds.mp hA
  obtain ⟨hAr', -, ⟨a', ha', ha1'⟩, ⟨b', hb', hb2'⟩⟩ := hopLead_mem_seeds.mp hA'
  have h1 := hopLead_mem_rect.mp (hAr' (hopLead_add_mem_shiftSet.mpr ha))
  have h2 := hopLead_mem_rect.mp (hAr' (hopLead_add_mem_shiftSet.mpr hb))
  have h3 := hopLead_mem_rect.mp (hAr (hopLead_mem_shiftSet.mp ha'))
  have h4 := hopLead_mem_rect.mp (hAr (hopLead_mem_shiftSet.mp hb'))
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
  exact Prod.ext (by show t.1 = 0; omega) (by show t.2 = 0; omega)

/-! ### Translates of histories -/

/-- The translate of a history `(A, ms)`. -/
def hopLead_shiftHist (t : ℤ × ℤ) (x : (_ : Finset (ℤ × ℤ)) × List ((ℤ × ℤ) × HopDir)) :
    (_ : Finset (ℤ × ℤ)) × List ((ℤ × ℤ) × HopDir) :=
  ⟨hopLead_shiftSet t x.1, hopLead_shiftPath t x.2⟩

/-- Translating a history by `0` does nothing. -/
theorem hopLead_shiftHist_zero (x : (_ : Finset (ℤ × ℤ)) × List ((ℤ × ℤ) × HopDir)) :
    hopLead_shiftHist 0 x = x := by
  rw [hopLead_shiftHist, hopLead_shiftSet_zero, hopLead_shiftPath_zero]

/-- Translating a history twice is translating by the sum. -/
theorem hopLead_shiftHist_shiftHist (t t' : ℤ × ℤ)
    (x : (_ : Finset (ℤ × ℤ)) × List ((ℤ × ℤ) × HopDir)) :
    hopLead_shiftHist t' (hopLead_shiftHist t x) = hopLead_shiftHist (t + t') x := by
  simp only [hopLead_shiftHist, hopLead_shiftSet_shiftSet, hopLead_shiftPath_shiftPath]

/-- **Step B3: canonical seeds.** For `N ≥ 2r - 1 + 2n`, the sum of the path weights over the
histories of the square `[0, N]²` whose site set meets both far lines is the sum over the
canonical seeds `A` and the hard-core paths of length `n` from `A`: both index sets contain
exactly one translate of every history with non-zero weight. -/
theorem hopLead_sum_boxHistories (r : ℕ) (z : ℂ) (n K : ℕ) {N : ℕ} (hr : 0 < r)
    (hN : 2 * r + 2 * n ≤ N + 1) :
    ∑ x ∈ hopLead_boxHistories N r n, (hopLead_pathPoly z x.1 x.2).coeff K =
      ∑ A ∈ hopLead_seeds r, ∑ ms ∈ hopHardPaths n A, (hopLead_pathPoly z A ms).coeff K := by
  rw [Finset.sum_sigma']
  refine hopLead_sum_eq_of_transversals (fun x y ↦ ∃ t, y = hopLead_shiftHist t x) ?_ ?_
    (fun x ↦ (hopLead_pathPoly z x.1 x.2).coeff K) ?_ _ _ ?_ ?_ ?_ ?_
  · -- symmetry
    rintro x y ⟨t, rfl⟩
    exact ⟨-t, by rw [hopLead_shiftHist_shiftHist, add_neg_cancel, hopLead_shiftHist_zero]⟩
  · -- transitivity
    rintro x y w ⟨t, rfl⟩ ⟨t', rfl⟩
    exact ⟨t + t', hopLead_shiftHist_shiftHist t t' x⟩
  · -- invariance of the weight
    rintro x y ⟨t, rfl⟩
    show _ = (hopLead_pathPoly z (hopLead_shiftSet t x.1) (hopLead_shiftPath t x.2)).coeff K
    rw [hopLead_pathPoly_shift]
  · -- a box history with non-zero weight has a translate with a canonical seed
    intro x hx hne
    obtain ⟨hc, hms, -, -, -⟩ := hopLead_mem_boxHistories.mp hx
    have htree : (hopLead_trees x.1).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hne
      rw [hopLead_pathPoly, hopLead_treePoly, h, Finset.sum_empty, zero_mul, zero_mul,
        Polynomial.coeff_zero]
    obtain ⟨J, hJ⟩ := htree
    obtain ⟨p₁, -, p₂, -, hseed⟩ := hopLead_exists_shift_mem_seeds hr hc hJ
    exact ⟨hopLead_shiftHist (-p₁.1, -p₂.2) x,
      Finset.mem_sigma.mpr ⟨hseed, hopLead_mem_paths_shift _ hms⟩, _, rfl⟩
  · -- a history with a canonical seed has a translate anchored at the far lines
    intro y hy _
    obtain ⟨hA, hms⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hAr, hc, -, -⟩ := hopLead_mem_seeds.mp hA
    obtain ⟨hlen, hok⟩ := hopLead_mem_paths.mp hms
    have hne' : y.1.Nonempty := Finset.card_pos.mp (by omega)
    have hVne : (hopLead_visited y.1 y.2).Nonempty := hne'.mono (hopLead_subset_visited _ _)
    obtain ⟨q₁, hq₁, hmax₁⟩ :=
      Finset.exists_max_image (hopLead_visited y.1 y.2) (fun p : ℤ × ℤ ↦ p.1) hVne
    obtain ⟨q₂, hq₂, hmax₂⟩ :=
      Finset.exists_max_image (hopLead_visited y.1 y.2) (fun p : ℤ × ℤ ↦ p.2) hVne
    have hbd : ∀ p ∈ hopLead_visited y.1 y.2, -(n : ℤ) ≤ p.1 ∧ p.1 + 1 ≤ 2 * r + n ∧
        -(n : ℤ) ≤ p.2 ∧ p.2 + 1 ≤ 2 * r + n := by
      intro p hp
      obtain ⟨a, ha, hb⟩ := hopLead_visited_near hok p hp
      have := hopLead_mem_rect.mp (hAr ha)
      rw [hlen] at hb
      omega
    refine ⟨hopLead_shiftHist (N - q₁.1, N - q₂.2) y, hopLead_mem_boxHistories.mpr
      ⟨(hopLead_card_shiftSet _ _).trans hc, hopLead_mem_paths_shift _ hms, ?_, ?_, ?_⟩, _, rfl⟩
    · show hopLead_visited (hopLead_shiftSet _ y.1) (hopLead_shiftPath _ y.2) ⊆ _
      rw [hopLead_visited_shift]
      intro p hp
      have hp' := hopLead_mem_shiftSet.mp hp
      have b1 := hbd _ hp'
      have b2 := hbd _ hq₁
      have b3 := hbd _ hq₂
      have m1 := hmax₁ _ hp'
      have m2 := hmax₂ _ hp'
      rw [hopLead_mem_rect]
      simp only [Prod.fst_sub, Prod.snd_sub] at b1 m1 m2
      omega
    · refine ⟨q₁ + (N - q₁.1, N - q₂.2), ?_, add_sub_cancel _ _⟩
      show _ ∈ hopLead_visited (hopLead_shiftSet _ y.1) (hopLead_shiftPath _ y.2)
      rw [hopLead_visited_shift]
      exact hopLead_add_mem_shiftSet.mpr hq₁
    · refine ⟨q₂ + (N - q₁.1, N - q₂.2), ?_, add_sub_cancel _ _⟩
      show _ ∈ hopLead_visited (hopLead_shiftSet _ y.1) (hopLead_shiftPath _ y.2)
      rw [hopLead_visited_shift]
      exact hopLead_add_mem_shiftSet.mpr hq₂
  · -- two box histories that are translates of each other are equal
    rintro x hx _ hx' ⟨t, rfl⟩
    obtain ⟨-, -, hV, ⟨a, ha, ha1⟩, ⟨b, hb, hb2⟩⟩ := hopLead_mem_boxHistories.mp hx
    obtain ⟨-, -, hV', ⟨a', ha', ha1'⟩, ⟨b', hb', hb2'⟩⟩ := hopLead_mem_boxHistories.mp hx'
    simp only [hopLead_shiftHist, hopLead_visited_shift] at hV' ha' hb'
    have h1 := hopLead_mem_rect.mp (hV' (hopLead_add_mem_shiftSet.mpr ha))
    have h2 := hopLead_mem_rect.mp (hV' (hopLead_add_mem_shiftSet.mpr hb))
    have h3 := hopLead_mem_rect.mp (hV (hopLead_mem_shiftSet.mp ha'))
    have h4 := hopLead_mem_rect.mp (hV (hopLead_mem_shiftSet.mp hb'))
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
    have ht : t = 0 := Prod.ext (by show t.1 = 0; omega) (by show t.2 = 0; omega)
    rw [ht, hopLead_shiftHist_zero]
  · -- two histories with canonical seeds that are translates of each other are equal
    rintro y hy _ hy' ⟨t, rfl⟩
    have ht : t = 0 := hopLead_shift_eq_zero_of_mem_seeds (Finset.mem_sigma.mp hy).1
      (Finset.mem_sigma.mp hy').1
    rw [ht, hopLead_shiftHist_zero]

end Ising3D
