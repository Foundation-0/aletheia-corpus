import Ising.Shared.Analyticity.Polymers.EncCluster
import Ising.Shared.Analyticity.BlockDynamics.BoxGood
import Ising.Shared.Analyticity.Polymers.PolymerAnimal
import Ising.Shared.Analyticity.Polymers.EncPeierlsRooted

/-!
# Stage F of the Ott route: Peierls estimates for bad space-time clusters

With `p = ottConst_p l L K = ε^{1/375}` (so that a set of `n` boxes with slab index `k ≥ 3` is
entirely bad with probability at most `pⁿ`, stage E3) and the lattice-animal bound of
`OttPolymerAnimal` in the space-time lattice (`80` neighbours, at most `6400^{n-1}` ∗-connected
sets of `n` boxes through a given box):

* `ottEnc_prob_exists_animal_le`: a given box lies in a ∗-connected set of `n` bad boxes with
  `k ≥ 3` with probability at most `6400^{n-1} pⁿ`;
* `ottEnc_prob_giant_le`: the giant event has probability at most `54 |Δ| (6400 p)^{M-3}` (a bad
  path from one of the `54 |Δ|` boxes around the seeds must cross the slabs `M - 1, …, 3`);
* `ottEnc_prob_card_badOf_ge_le`: if `12800 p ≤ 1/2`, then
  `P(not giant, |Bad(Δ)| ≥ m) ≤ 2^{54 |Δ| + 1} (12800 p)^{m - |Δ|}` (volume tails).

The dynamics is the one on the cube `Λ_N` up to time `M K`; `ottConst_blockOK`,
`ottConst_sweepOK` and `L ≥ 3 l + 1` are assumed.
-/

namespace Ising3D

/-- Every space-time box has at most `80` ∗-neighbours in any finite set of boxes. -/
theorem ottBox_stGraph_degree_le (B : Finset (Site × ℕ)) (b : Site × ℕ) :
    (B.filter (ottBox_stGraph.Adj b)).card ≤ 80 := by
  have hsub : B.filter (ottBox_stGraph.Adj b) ⊆
      (ottBlock_ball b.1 1 ×ˢ Finset.Icc (b.2 - 1) (b.2 + 1)).erase b := by
    intro a ha
    obtain ⟨-, hne, hsp, h1, h2⟩ := Finset.mem_filter.1 ha
    refine Finset.mem_erase.2 ⟨hne.symm, Finset.mem_product.2
      ⟨ottBlock_mem_ball.2 fun i ↦ ?_, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩⟩
    rw [abs_sub_comm]
    exact_mod_cast hsp i
  have hb : b ∈ ottBlock_ball b.1 1 ×ˢ Finset.Icc (b.2 - 1) (b.2 + 1) :=
    Finset.mem_product.2 ⟨ottBlock_self_mem_ball _ _, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have hI : (Finset.Icc (b.2 - 1) (b.2 + 1)).card ≤ 3 := by
    rw [Nat.card_Icc]
    omega
  calc (B.filter (ottBox_stGraph.Adj b)).card
      ≤ ((ottBlock_ball b.1 1 ×ˢ Finset.Icc (b.2 - 1) (b.2 + 1)).erase b).card :=
        Finset.card_le_card hsub
    _ = (ottBlock_ball b.1 1).card * (Finset.Icc (b.2 - 1) (b.2 + 1)).card - 1 := by
        rw [Finset.card_erase_of_mem hb, Finset.card_product]
    _ ≤ 27 * 3 - 1 := by
        rw [ottBlock_card_ball]
        exact Nat.sub_le_sub_right (Nat.mul_le_mul (by norm_num) hI) 1
    _ = 80 := by norm_num

/-- The bound `ε = ottConst_eps l L K` on the probability of a bad box is nonnegative. -/
theorem ottEnc_constEps_nonneg (l L K : ℕ) : 0 ≤ ottConst_eps l L K := by
  have hlam := (ottConst_lam_pos l).le
  unfold ottConst_eps
  positivity

/-- The Peierls weight `p = ε^{1/375}` is nonnegative (the same fact is re-proved downstream in
`OttEncTail`, which cannot be imported here). -/
theorem ottEnc_peierlsP_nonneg (l L K : ℕ) : 0 ≤ ottConst_p l L K :=
  Real.rpow_nonneg (ottEnc_constEps_nonneg l L K) _

/-- `pⁿ = ε^{n/375}`: the bound of stage E3 for `n` boxes, in terms of the Peierls weight. -/
theorem ottEnc_peierlsP_pow (l L K n : ℕ) :
    ottConst_p l L K ^ n = ottConst_eps l L K ^ ((n : ℝ) / 375) := by
  unfold ottConst_p
  rw [← Real.rpow_natCast, ← Real.rpow_mul (ottEnc_constEps_nonneg l L K)]
  congr 1
  ring

/-- **Union bound over shapes.** For a finite family `A` of sets of boxes with slab indices in
`[3, M]`, the probability that some `Γ ∈ A` consists of non-good boxes is at most
`Σ_{Γ ∈ A} p^{|Γ|}` (stage E3 for each `Γ`). -/
theorem ottEnc_prob_exists_subset_notGood_le {β : ℝ} {l S L : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L) (K N M : ℕ)
    (A : Finset (Finset (Site × ℕ))) (hA : ∀ Γ ∈ A, ∀ b ∈ Γ, 3 ≤ b.2 ∧ b.2 ≤ M) :
    ottProb_prob β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∃ Γ ∈ A, Γ ⊆ ottEnc_notGood l S L K N M
          (ottProb_noise (ottBox_region L N) l S (M * K) ω)) ≤
      ∑ Γ ∈ A, ottConst_p l L K ^ Γ.card := by
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  refine (ottProb_prob_exists_le_sum hβ hq hq1 A _).trans (Finset.sum_le_sum fun Γ hΓ ↦ ?_)
  rw [ottEnc_peierlsP_pow]
  refine (ottProb_prob_mono hβ hq hq1 fun ω hω b hb ↦ ?_).trans
    (ottBox_prob_all_not_good_le hB hS (ottBox_region L N) hL K (M * K) Γ fun b hb ↦
      ⟨(hA Γ hΓ b hb).1, Nat.mul_le_mul_right K (hA Γ hΓ b hb).2⟩)
  exact (Finset.mem_filter.1 (hω hb)).2

/-- Membership in the seeds `Δ × {M}`. -/
theorem ottEnc_mem_seeds {M : ℕ} {Δ : Finset Site} {b : Site × ℕ} :
    b ∈ ottEnc_seeds M Δ ↔ b.1 ∈ Δ ∧ b.2 = M := by
  simp only [ottEnc_seeds, Finset.mem_product, Finset.mem_singleton]

/-- The potential roots of `Bad(Δ)`: the space-time boxes equal or ∗-adjacent to a seed. -/
def ottEnc_rootsOf (N M : ℕ) (Δ : Finset Site) : Finset (Site × ℕ) :=
  (ottBox_boxes N M).filter fun b ↦ ∃ s ∈ ottEnc_seeds M Δ, s = b ∨ ottBox_stGraph.Adj s b

/-- There are at most `54 |Δ|` potential roots (`27` blocks, slabs `M - 1` and `M`). -/
theorem ottEnc_card_rootsOf_le (N M : ℕ) (Δ : Finset Site) :
    (ottEnc_rootsOf N M Δ).card ≤ 54 * Δ.card := by
  have hsub : ottEnc_rootsOf N M Δ ⊆
      Δ.biUnion fun x ↦ ottBlock_ball x 1 ×ˢ Finset.Icc (M - 1) M := by
    intro b hb
    obtain ⟨hbox, s, hs, hsb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hs1, hs2⟩ := ottEnc_mem_seeds.1 hs
    have hbM : b.2 ≤ M := (Finset.mem_Icc.1 (Finset.mem_product.1 hbox).2).2
    refine Finset.mem_biUnion.2 ⟨s.1, hs1, Finset.mem_product.2 ⟨?_, Finset.mem_Icc.2 ⟨?_, hbM⟩⟩⟩
    · rcases hsb with h | h
      · rw [← h]
        exact ottBlock_self_mem_ball _ _
      · refine ottBlock_mem_ball.2 fun i ↦ ?_
        rw [abs_sub_comm]
        exact_mod_cast h.2.1 i
    · rcases hsb with h | h
      · rw [← h, hs2]
        omega
      · have h1 : s.2 ≤ b.2 + 1 := h.2.2.1
        omega
  calc (ottEnc_rootsOf N M Δ).card
      ≤ (Δ.biUnion fun x ↦ ottBlock_ball x 1 ×ˢ Finset.Icc (M - 1) M).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ Δ, (ottBlock_ball x 1 ×ˢ Finset.Icc (M - 1) M).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Δ, 54 := Finset.sum_le_sum fun x _ ↦ by
        rw [Finset.card_product, ottBlock_card_ball, Nat.card_Icc]
        omega
    _ = 54 * Δ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **A giant cluster contains a long animal.** If `bad` consists of space-time boxes, `M ≥ 4`
and `Bad(Δ)` reaches the slabs `k ≤ 2`, then some potential root lies in a ∗-connected set of
exactly `M - 3` boxes of `bad`, all with slab index `k ≥ 3` (the bad path from the root to the
slabs `k ≤ 2` crosses the slabs `M - 1, …, 3`). -/
theorem ottEnc_exists_animal_of_giantOf {N M : ℕ} {bad : Finset (Site × ℕ)}
    (hbad : bad ⊆ ottBox_boxes N M) (hM : 4 ≤ M) {Δ : Finset Site}
    (hg : ottEnc_giantOf M bad Δ) :
    ∃ b₀ ∈ ottEnc_rootsOf N M Δ, ∃ Γ : Finset (Site × ℕ), Γ ⊆ bad ∧ b₀ ∈ Γ ∧
      Γ.card = M - 3 ∧ (∀ b ∈ Γ, 3 ≤ b.2) ∧
      (ottBox_stGraph.induce (Γ : Set (Site × ℕ))).Connected := by
  obtain ⟨b, hb, hb2⟩ := hg
  rcases ottEnc_mem_badOf.1 hb with hs | ⟨b₀, hb₀, ⟨s, hs, hsb⟩, hr⟩
  · have h := (ottEnc_mem_seeds.1 hs).2
    omega
  have hs2 : s.2 = M := (ottEnc_mem_seeds.1 hs).2
  have hb₀M : M - 1 ≤ b₀.2 := by
    rcases hsb with h | h
    · rw [← h, hs2]
      omega
    · have h1 : s.2 ≤ b₀.2 + 1 := h.2.2.1
      omega
  have hroot : b₀ ∈ ottEnc_rootsOf N M Δ := Finset.mem_filter.2 ⟨hbad hb₀, s, hs, hsb⟩
  have hb₀3 : b₀ ∈ bad.filter fun c ↦ 3 ≤ c.2 := Finset.mem_filter.2 ⟨hb₀, by omega⟩
  have hb₀Γ : b₀ ∈ ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀ :=
    ottEnc_mem_comp.2 ⟨hb₀3, Relation.ReflTransGen.refl⟩
  -- along the bad path, every slab between the current one and that of the root has been met
  have hinv : ∀ c, Relation.ReflTransGen (fun a a' ↦ ottBox_stGraph.Adj a a' ∧ a' ∈ bad) b₀ c →
      (∀ j, 3 ≤ j → j ≤ b₀.2 →
        ∃ c' ∈ ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀, c'.2 = j) ∨
      (c ∈ ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀ ∧
        ∀ j, c.2 ≤ j → j ≤ b₀.2 →
          ∃ c' ∈ ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀, c'.2 = j) := by
    intro c hc
    induction hc with
    | refl => exact Or.inr ⟨hb₀Γ, fun j h1 h2 ↦ ⟨b₀, hb₀Γ, by omega⟩⟩
    | @tail c c' _ hst ih =>
      rcases ih with h | ⟨hcΓ, h⟩
      · exact Or.inl h
      · have h1 : c.2 ≤ c'.2 + 1 := hst.1.2.2.1
        by_cases h3 : 3 ≤ c'.2
        · have hc'3 : c' ∈ bad.filter fun c ↦ 3 ≤ c.2 := Finset.mem_filter.2 ⟨hst.2, h3⟩
          have hc'Γ : c' ∈ ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀ :=
            ottEnc_mem_comp.2 ⟨hc'3, (ottEnc_mem_comp.1 hcΓ).2.tail ⟨hst.1, hc'3⟩⟩
          refine Or.inr ⟨hc'Γ, fun j hj1 hj2 ↦ ?_⟩
          by_cases hj : c.2 ≤ j
          · exact h j hj hj2
          · exact ⟨c', hc'Γ, by omega⟩
        · exact Or.inl fun j hj1 hj2 ↦ h j (by omega) hj2
  have hall : ∀ j, 3 ≤ j → j ≤ b₀.2 →
      ∃ c' ∈ ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀, c'.2 = j := by
    rcases hinv b hr with h | ⟨-, h⟩
    · exact h
    · exact fun j hj1 hj2 ↦ h j (by omega) hj2
  have hcard : M - 3 ≤ (ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀).card := by
    have hsub : Finset.Icc 3 (M - 1) ⊆
        (ottEnc_comp ottBox_stGraph (bad.filter fun c ↦ 3 ≤ c.2) b₀).image Prod.snd := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨c', hc', rfl⟩ := hall j hj1 (by omega)
      exact Finset.mem_image_of_mem _ hc'
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Icc] at h
    omega
  obtain ⟨Γ, hΓsub, hbΓ, hΓcard, hΓconn⟩ := ottEnc_exists_connected_card ottBox_stGraph
    (ottEnc_comp_connected ottBox_stGraph hb₀3) hb₀Γ (M - 4) (by omega)
  refine ⟨b₀, hroot, Γ, fun c hc ↦ ?_, hbΓ, by omega, fun c hc ↦ ?_, hΓconn⟩
  · exact (Finset.mem_filter.1 (ottEnc_mem_comp.1 (hΓsub hc)).1).1
  · exact (Finset.mem_filter.1 (ottEnc_mem_comp.1 (hΓsub hc)).1).2

/-- **The shape of a non-giant `Bad(Δ)`.** If `bad` consists of space-time boxes and the giant
event fails, then `Bad(Δ)` minus the seeds is contained in a set `U ⊆ bad` of boxes with slab
index `k ≥ 3` that is rooted in the list of the potential roots (`U` is the union of the
components of `bad` containing a root), so that `|Bad(Δ)| ≤ |Δ| + |U|`. -/
theorem ottEnc_exists_rooted_of_not_giantOf {N M : ℕ} {bad : Finset (Site × ℕ)}
    (hbad : bad ⊆ ottBox_boxes N M) {Δ : Finset Site} (hg : ¬ottEnc_giantOf M bad Δ) :
    ∃ U : Finset (Site × ℕ), U ⊆ bad ∧ U ⊆ (ottBox_boxes N M).filter (fun b ↦ 3 ≤ b.2) ∧
      ottEnc_rooted ottBox_stGraph ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2)
        (ottEnc_rootsOf N M Δ).toList U ∧
      (ottEnc_badOf M bad Δ).card ≤ Δ.card + U.card := by
  have hmemU : ∀ c, c ∈ (ottEnc_badOf M bad Δ).filter (· ∈ bad) ↔ c ∈ bad ∧
      ∃ b₀ ∈ bad, (∃ s ∈ ottEnc_seeds M Δ, s = b₀ ∨ ottBox_stGraph.Adj s b₀) ∧
        Relation.ReflTransGen (fun a a' ↦ ottBox_stGraph.Adj a a' ∧ a' ∈ bad) b₀ c := by
    intro c
    rw [Finset.mem_filter, ottEnc_mem_badOf]
    constructor
    · rintro ⟨hs | h, hc⟩
      · exact ⟨hc, c, hc, ⟨c, hs, Or.inl rfl⟩, Relation.ReflTransGen.refl⟩
      · exact ⟨hc, h⟩
    · rintro ⟨hc, h⟩
      exact ⟨Or.inr h, hc⟩
  have hUbad : (ottEnc_badOf M bad Δ).filter (· ∈ bad) ⊆ bad := fun c hc ↦
    (Finset.mem_filter.1 hc).2
  have hUΛ : (ottEnc_badOf M bad Δ).filter (· ∈ bad) ⊆
      (ottBox_boxes N M).filter (fun b ↦ 3 ≤ b.2) := fun c hc ↦ by
    refine Finset.mem_filter.2 ⟨hbad (hUbad hc), ?_⟩
    by_contra h3
    exact hg ⟨c, (Finset.mem_filter.1 hc).1, by omega⟩
  refine ⟨(ottEnc_badOf M bad Δ).filter (· ∈ bad), hUbad, hUΛ, ?_, ?_⟩
  · refine ottEnc_rooted_of_closed ottBox_stGraph (bad := bad) _ _ hUΛ hUbad ?_ ?_
    · intro c hc c' hc' hadj
      obtain ⟨-, b₀, hb₀, hs, hr⟩ := (hmemU c).1 hc
      exact (hmemU c').2 ⟨hc', b₀, hb₀, hs, hr.tail ⟨hadj, hc'⟩⟩
    · intro c hc
      obtain ⟨-, b₀, hb₀, hs, hr⟩ := (hmemU c).1 hc
      exact ⟨b₀, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hbad hb₀, hs⟩),
        (hmemU b₀).2 ⟨hb₀, b₀, hb₀, hs, Relation.ReflTransGen.refl⟩, hr⟩
  · have hsub : ottEnc_badOf M bad Δ ⊆
        ottEnc_seeds M Δ ∪ (ottEnc_badOf M bad Δ).filter (· ∈ bad) := by
      intro c hc
      by_cases hcb : c ∈ bad
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, hcb⟩)
      · refine Finset.mem_union_left _ ?_
        rcases ottEnc_mem_badOf.1 hc with hs | ⟨b₀, hb₀, -, hr⟩
        · exact hs
        · refine absurd ?_ hcb
          rcases hr.cases_tail with h | ⟨c', -, hc'⟩
          · rw [h]
            exact hb₀
          · exact hc'.2
    have hseeds : (ottEnc_seeds M Δ).card = Δ.card := by
      rw [ottEnc_seeds, Finset.card_product, Finset.card_singleton, mul_one]
    calc (ottEnc_badOf M bad Δ).card
        ≤ (ottEnc_seeds M Δ ∪ (ottEnc_badOf M bad Δ).filter (· ∈ bad)).card :=
          Finset.card_le_card hsub
      _ ≤ (ottEnc_seeds M Δ).card + ((ottEnc_badOf M bad Δ).filter (· ∈ bad)).card :=
          Finset.card_union_le _ _
      _ = Δ.card + ((ottEnc_badOf M bad Δ).filter (· ∈ bad)).card := by rw [hseeds]

/-- **Animals of bad boxes.** The probability that the box `b₀` belongs to a ∗-connected set of
`n` non-good boxes, all with slab index `k ≥ 3`, is at most `6400^{n-1} pⁿ`. -/
theorem ottEnc_prob_exists_animal_le {β : ℝ} {l S L : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L) (K N M : ℕ) (b₀ : Site × ℕ) (n : ℕ) :
    ottProb_prob β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∃ Γ : Finset (Site × ℕ),
          Γ ⊆ ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω) ∧
          b₀ ∈ Γ ∧ Γ.card = n ∧ (∀ b ∈ Γ, 3 ≤ b.2) ∧
          (ottBox_stGraph.induce (Γ : Set (Site × ℕ))).Connected) ≤
      (6400 : ℝ) ^ (n - 1) * ottConst_p l L K ^ n := by
  classical
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hA : ∀ Γ ∈ (ottBox_boxes N M).powerset.filter (fun Γ : Finset (Site × ℕ) ↦
      b₀ ∈ Γ ∧ Γ.card = n ∧ (∀ b ∈ Γ, 3 ≤ b.2) ∧
        (ottBox_stGraph.induce (Γ : Set (Site × ℕ))).Connected),
      Γ ⊆ ottBox_boxes N M ∧ b₀ ∈ Γ ∧ Γ.card = n ∧ (∀ b ∈ Γ, 3 ≤ b.2) ∧
        (ottBox_stGraph.induce (Γ : Set (Site × ℕ))).Connected := fun Γ hΓ ↦
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hΓ).1, (Finset.mem_filter.1 hΓ).2⟩
  refine (ottProb_prob_mono hβ hq hq1 (E' := fun ω ↦
    ∃ Γ ∈ (ottBox_boxes N M).powerset.filter (fun Γ : Finset (Site × ℕ) ↦
      b₀ ∈ Γ ∧ Γ.card = n ∧ (∀ b ∈ Γ, 3 ≤ b.2) ∧
        (ottBox_stGraph.induce (Γ : Set (Site × ℕ))).Connected),
      Γ ⊆ ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω))
    fun ω hω ↦ ?_).trans ?_
  · obtain ⟨Γ, hsub, h⟩ := hω
    exact ⟨Γ, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (hsub.trans (ottEnc_notGood_subset l S L K N M _)), h⟩, hsub⟩
  refine (ottEnc_prob_exists_subset_notGood_le hB hS hL K N M _ fun Γ hΓ b hb ↦
    ⟨(hA Γ hΓ).2.2.2.1 b hb,
      (Finset.mem_Icc.1 (Finset.mem_product.1 ((hA Γ hΓ).1 hb)).2).2⟩).trans ?_
  have hcard := ottPolymer_card_animals_le ottBox_stGraph (Λ := ottBox_boxes N M) (Δ := 80)
    (fun v _ ↦ ottBox_stGraph_degree_le _ v) b₀ n _
    fun Γ hΓ ↦ ⟨(hA Γ hΓ).1, (hA Γ hΓ).2.1, (hA Γ hΓ).2.2.1, (hA Γ hΓ).2.2.2.2⟩
  have h80 : (80 : ℕ) ^ (2 * (n - 1)) = 6400 ^ (n - 1) := by
    rw [pow_mul]
    norm_num
  rw [h80] at hcard
  rw [Finset.sum_congr rfl fun Γ hΓ ↦ by rw [(hA Γ hΓ).2.2.1], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (pow_nonneg (ottEnc_peierlsP_nonneg l L K) _)

/-- **The giant event is unlikely.** For `Δ ⊆ LL`, the probability that `Bad(Δ)` reaches the slabs
`k ≤ 2` is at most `54 |Δ| (6400 p)^{M - 3}`. -/
theorem ottEnc_prob_giant_le {β : ℝ} {l S L : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L) (K : ℕ) {N : ℕ} (M : ℕ)
    {Δ : Finset Site} (hΔ : Δ ⊆ ottBox_coarse N) :
    ottProb_prob β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ottEnc_giantOf M
          (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ) ≤
      54 * Δ.card * (6400 * ottConst_p l L K) ^ (M - 3) := by
  -- the hypothesis `Δ ⊆ LL` is not needed (boxes outside the coarse lattice are never bad);
  -- it is mentioned here only to keep the locked signature free of linter warnings
  have _ := hΔ
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hp0 : 0 ≤ ottConst_p l L K := ottEnc_peierlsP_nonneg l L K
  have hd0 : (0 : ℝ) ≤ Δ.card := Nat.cast_nonneg _
  rcases Nat.lt_or_ge M 4 with hM | hM
  · -- `M ≤ 3`: the bound is `54 |Δ|`, and the giant event needs `Δ ≠ ∅`
    have h3 : M - 3 = 0 := by omega
    rw [h3, pow_zero, mul_one]
    refine (ottProb_prob_mono hβ hq hq1 (E' := fun _ ↦ ∃ x ∈ Δ, True) fun ω hω ↦ ?_).trans ?_
    · obtain ⟨x, hx, -⟩ := ottEnc_giantOf_iff_exists.1 hω
      exact ⟨x, hx, trivial⟩
    · refine (ottProb_prob_exists_le_sum hβ hq hq1 Δ fun _ _ ↦ True).trans ?_
      refine (Finset.sum_le_sum fun x _ ↦ ottProb_prob_le_one hβ hq hq1 _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
  · -- `M ≥ 4`: a root lies in an animal of `M - 3` bad boxes
    refine (ottProb_prob_mono hβ hq hq1 (E' := fun ω ↦ ∃ b₀ ∈ ottEnc_rootsOf N M Δ,
      ∃ Γ : Finset (Site × ℕ),
        Γ ⊆ ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω) ∧
        b₀ ∈ Γ ∧ Γ.card = M - 3 ∧ (∀ b ∈ Γ, 3 ≤ b.2) ∧
        (ottBox_stGraph.induce (Γ : Set (Site × ℕ))).Connected) fun ω hω ↦
      ottEnc_exists_animal_of_giantOf (ottEnc_notGood_subset l S L K N M _) hM hω).trans ?_
    refine (ottProb_prob_exists_le_sum hβ hq hq1 _ _).trans ?_
    refine (Finset.sum_le_sum fun b₀ _ ↦
      ottEnc_prob_exists_animal_le hB hS hL K N M b₀ (M - 3)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((ottEnc_rootsOf N M Δ).card : ℝ) ≤ 54 * Δ.card := by
      exact_mod_cast ottEnc_card_rootsOf_le N M Δ
    have h1 : (6400 : ℝ) ^ (M - 3 - 1) * ottConst_p l L K ^ (M - 3) ≤
        (6400 * ottConst_p l L K) ^ (M - 3) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (pow_nonneg hp0 _)
    calc ((ottEnc_rootsOf N M Δ).card : ℝ) *
          ((6400 : ℝ) ^ (M - 3 - 1) * ottConst_p l L K ^ (M - 3))
        ≤ 54 * Δ.card * ((6400 : ℝ) ^ (M - 3 - 1) * ottConst_p l L K ^ (M - 3)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 54 * Δ.card * (6400 * ottConst_p l L K) ^ (M - 3) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Volume tails of `Bad(Δ)`.** If `12800 p ≤ 1/2`, then for `Δ ⊆ LL` and every `m`, the
probability that the giant event fails and `Bad(Δ)` has at least `m` boxes is at most
`2^{54 |Δ| + 1} (12800 p)^{m - |Δ|}` (natural-number subtraction in the exponent). -/
theorem ottEnc_prob_card_badOf_ge_le {β : ℝ} {l S L : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L) {K : ℕ}
    (hp : 12800 * ottConst_p l L K ≤ 1 / 2) {N : ℕ} (M : ℕ) {Δ : Finset Site}
    (hΔ : Δ ⊆ ottBox_coarse N) (m : ℕ) :
    ottProb_prob β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ¬ottEnc_giantOf M
          (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ ∧
        m ≤ (ottEnc_badOf M
          (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ).card) ≤
      2 ^ (54 * Δ.card + 1) * (12800 * ottConst_p l L K) ^ (m - Δ.card) := by
  classical
  -- the hypothesis `Δ ⊆ LL` is not needed (boxes outside the coarse lattice are never bad);
  -- it is mentioned here only to keep the locked signature free of linter warnings
  have _ := hΔ
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hp0 : 0 ≤ ottConst_p l L K := ottEnc_peierlsP_nonneg l L K
  have hx0 : 0 ≤ 12800 * ottConst_p l L K := by positivity
  have hx1 : 12800 * ottConst_p l L K ≤ 1 := hp.trans (by norm_num)
  -- the family of shapes: rooted sets of at least `m - |Δ|` boxes with slab index `≥ 3`
  have hF : ∀ U ∈ ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2).powerset.filter
      (fun U : Finset (Site × ℕ) ↦
        ottEnc_rooted ottBox_stGraph ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2)
          (ottEnc_rootsOf N M Δ).toList U ∧ m - Δ.card ≤ U.card),
      U ⊆ (ottBox_boxes N M).filter (fun b ↦ 3 ≤ b.2) ∧
        ottEnc_rooted ottBox_stGraph ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2)
          (ottEnc_rootsOf N M Δ).toList U ∧ m - Δ.card ≤ U.card := fun U hU ↦
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1, (Finset.mem_filter.1 hU).2⟩
  refine (ottProb_prob_mono hβ hq hq1 (E' := fun ω ↦
    ∃ U ∈ ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2).powerset.filter
      (fun U : Finset (Site × ℕ) ↦
        ottEnc_rooted ottBox_stGraph ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2)
          (ottEnc_rootsOf N M Δ).toList U ∧ m - Δ.card ≤ U.card),
      U ⊆ ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω))
    fun ω hω ↦ ?_).trans ?_
  · obtain ⟨hg, hm⟩ := hω
    obtain ⟨U, hUbad, hUΛ, hUroot, hcard⟩ :=
      ottEnc_exists_rooted_of_not_giantOf (ottEnc_notGood_subset l S L K N M _) hg
    exact ⟨U, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hUΛ, hUroot, by omega⟩, hUbad⟩
  refine (ottEnc_prob_exists_subset_notGood_le hB hS hL K N M _ fun U hU b hb ↦ ?_).trans ?_
  · obtain ⟨hbox, h3⟩ := Finset.mem_filter.1 ((hF U hU).1 hb)
    exact ⟨h3, (Finset.mem_Icc.1 (Finset.mem_product.1 hbox).2).2⟩
  -- each shape `U` weighs `p^{|U|} ≤ (12800 p)^{m - |Δ|} (1/12800)^{|U|}`
  have hterm : ∀ U ∈ ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2).powerset.filter
      (fun U : Finset (Site × ℕ) ↦
        ottEnc_rooted ottBox_stGraph ((ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2)
          (ottEnc_rootsOf N M Δ).toList U ∧ m - Δ.card ≤ U.card),
      ottConst_p l L K ^ U.card ≤
        (12800 * ottConst_p l L K) ^ (m - Δ.card) * (1 / 12800 : ℝ) ^ U.card := by
    intro U hU
    have h1 : ottConst_p l L K ^ U.card =
        (12800 * ottConst_p l L K) ^ U.card * (1 / 12800 : ℝ) ^ U.card := by
      rw [← mul_pow]
      congr 1
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 (hF U hU).2.2)
      (by positivity)
  have hsum := ottEnc_sum_rooted_le ottBox_stGraph
    (Λ := (ottBox_boxes N M).filter fun b ↦ 3 ≤ b.2) (Δ := 80)
    (fun v _ ↦ ottBox_stGraph_degree_le _ v) (b := 1 / 12800) (by norm_num) (by norm_num)
    (ottEnc_rootsOf N M Δ).toList _ fun U hU ↦ (hF U hU).2.1
  have hpow : (1 + 2 * (1 / 12800) : ℝ) ^ (ottEnc_rootsOf N M Δ).toList.length ≤
      2 ^ (54 * Δ.card + 1) := by
    have hlen : (ottEnc_rootsOf N M Δ).toList.length ≤ 54 * Δ.card + 1 := by
      rw [Finset.length_toList]
      exact (ottEnc_card_rootsOf_le N M Δ).trans (Nat.le_succ _)
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num) hlen)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (hsum.trans hpow) (pow_nonneg hx0 _)

end Ising3D
