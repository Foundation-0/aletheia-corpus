import Ising.Shared.Analyticity.Polymers.EncLocalGeom
import Ising.Shared.Analyticity.BlockDynamics.BoxGood

/-!
# Stage F of the Ott route: screening of the global chain by good boxes (towards F1)

Helper lemmas for `OttEncLocal` about the dynamics on `Λ_N`.

* `ottEnc_agreeAt l L ν ν' j`: the noises `ν`, `ν'` have the same coins and codes at every
  centre within sup-distance `2 L + 3 l + 2` of the centre of the block `j`, at all times. Then
  the boxes of the block `j` are good for both noises or for neither
  (`ottEnc_good_iff_of_agreeAt`, from E1) and the local plus chains on `R_j` coincide
  (`ottEnc_plus_eq_of_agreeAt`, from C6).
* `ottEnc_agreeAt_of_cluster_eq`: if `C_Δ(ν) = D ≠ LL` and the noises agree on the coordinates
  owned by `D`, they agree near every block of `LL` within sup-distance `1` of the block of a box
  of `Bad(Δ)` (owner lemma).
* `ottEnc_badOf_eq_of_agree`: under the same hypotheses `Bad(Δ)` is the same set for both noises.
* `ottEnc_global_iff_of_near`: **the locality induction.** Let `B` be a set of boxes with slab
  indices `≥ 3` that absorbs its non-good ∗-neighbours, and let the noises agree near the blocks
  within sup-distance `1` of the blocks of `B`. Then the two global chains agree, at every time
  of the slab `k`, on the block of every box `(j, k)` equal or ∗-adjacent to a box of `B`:
  a box outside `B` is good, so the global chain is the local plus chain there (E0), which only
  reads the noise near `j`; on a box of `B` the step at time `t` (C5) reads the noise near `j` and
  the configuration at time `t - 1` on blocks of boxes equal or ∗-adjacent to it (same slab, or
  the previous one when `t - 1` is the last time of that slab), to which the induction applies.
  The initial configurations are never read.
-/

namespace Ising3D

/-- The noises `ν` and `ν'` have the same coins and the same codes, at all times, at every centre
within sup-distance `2 L + 3 l + 2` of the centre of the coarse block `j`. -/
def ottEnc_agreeAt (l L : ℕ) (ν ν' : OttNoise) (j : Site) : Prop :=
  ∀ (t : ℕ), ∀ w ∈ ottBlock_ball (ottBox_centre L j) (2 * L + 3 * l + 2),
    ν.coin t w = ν'.coin t w ∧ ∀ (s : ℕ) (x : Site), ν.code t w s x = ν'.code t w s x

/-- Agreement on the coordinates owned by `D` is symmetric in the two noises. -/
theorem ottEnc_agree_symm {L N : ℕ} {D : Finset Site} {ν ν' : OttNoise}
    (h : ottEnc_agree L N D ν ν') : ottEnc_agree L N D ν' ν := fun t w hw ↦
  ⟨(h t w hw).1.symm, fun s x ↦ ((h t w hw).2 s x).symm⟩

/-- The boxes of the block `j` are good for two noises that agree near `j`, or for neither
(from E1). -/
theorem ottEnc_good_iff_of_agreeAt (Λ : Finset Site) (S K : ℕ) {l L : ℕ} {ν ν' : OttNoise}
    {j : Site} (h : ottEnc_agreeAt l L ν ν' j) (k : ℕ) :
    ottBox_good Λ l S L K ν j k ↔ ottBox_good Λ l S L K ν' j k :=
  ottBox_good_local Λ l S L K j k (fun t _ _ w hw ↦ (h t w hw).1)
    fun t _ _ w hw s x ↦ (h t w hw).2 s x

/-- The local plus chains on the domain `R_j` of the block `j` coincide for two noises that agree
near `j` (from C6). -/
theorem ottEnc_plus_eq_of_agreeAt (Λ : Finset Site) (S : ℕ) {l L : ℕ} {ν ν' : OttNoise}
    {j : Site} (h : ottEnc_agreeAt l L ν ν' j) (t₀ t : ℕ) :
    ottDyn_plus Λ (ottBox_dom Λ L j) l S ν t₀ t =
      ottDyn_plus Λ (ottBox_dom Λ L j) l S ν' t₀ t := by
  have hball : ∀ x ∈ ottBox_dom Λ L j, ∀ (r : ℕ), r ≤ 3 * l + 2 → ∀ w ∈ ottBlock_ball x r,
      w ∈ ottBlock_ball (ottBox_centre L j) (2 * L + 3 * l + 2) := fun x hx r hr w hw ↦
    ottBlock_ball_mono _ (by omega) (ottBlock_mem_ball_add (Finset.mem_inter.1 hx).2 hw)
  exact ottDyn_run_local Λ _ l S t₀ ∅ _
    (fun t' _ _ x hx w hw ↦ (h t' w (hball x hx _ le_rfl w hw)).1)
    fun t' _ _ x hx w hw s x' ↦ (h t' w (hball x hx _ (by omega) w hw)).2 s x'

/-- One step of the global chain compared for two noises (from C5): `y` has the same spin at time
`t + 1` if the two chains agree at time `t` within sup-distance `2 l + 1` of `y` and the noises
of the step `t + 1` agree at the centres within `3 l + 2` (coins) and `l` (codes) of `y`. -/
theorem ottEnc_global_succ_iff (Λ : Finset Site) (l S : ℕ) {ν ν' : OttNoise} (t : ℕ) {y : Site}
    (hσ : ∀ u ∈ ottBlock_ball y (2 * l + 1),
      (u ∈ ottDyn_global Λ l S ν t ↔ u ∈ ottDyn_global Λ l S ν' t))
    (hcoin : ∀ w ∈ ottBlock_ball y (3 * l + 2), ν.coin (t + 1) w = ν'.coin (t + 1) w)
    (hcode : ∀ w ∈ ottBlock_ball y l, ∀ (s : ℕ) (x : Site),
      ν.code (t + 1) w s x = ν'.code (t + 1) w s x) :
    y ∈ ottDyn_global Λ l S ν (t + 1) ↔ y ∈ ottDyn_global Λ l S ν' (t + 1) := by
  have e : ∀ ν₀ : OttNoise, ottDyn_global Λ l S ν₀ (t + 1) =
      ottDyn_step Λ Λ l S (ν₀.coin (t + 1)) (ν₀.code (t + 1)) (ottDyn_global Λ l S ν₀ t) := by
    intro ν₀
    simp only [ottDyn_global, ottDyn_run, Nat.zero_add]
  rw [e, e]
  exact ottDyn_step_local Λ Λ l S hσ hcoin hcode

/-- **The locality induction.** Let `B` be a set of space-time boxes with slab indices `≥ 3`
that absorbs the non-good boxes ∗-adjacent to it, and let `ν`, `ν'` agree near every block of
`LL` within sup-distance `1` of the block of a box of `B`. Then, for every box `(j, k)` equal or
∗-adjacent to a box of `B`, the global chains of `ν` and `ν'` agree on the block `j` at every
time `t` of the slab `((k - 1) K, k K]`. -/
theorem ottEnc_global_iff_of_near {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    {ν ν' : OttNoise} (hν : ν.init ⊆ ottBox_region L N) (hν' : ν'.init ⊆ ottBox_region L N)
    {B : Finset (Site × ℕ)} (hB3 : ∀ b ∈ B, 3 ≤ b.2)
    (hclosed : ∀ b ∈ B, ∀ c ∈ ottBox_boxes N M, ottBox_stGraph.Adj b c →
      ¬ottBox_good (ottBox_region L N) l S L K ν c.1 c.2 → c ∈ B)
    (hagree : ∀ b ∈ B, ∀ j ∈ ottBox_coarse N, j ∈ ottBlock_ball b.1 1 →
      ottEnc_agreeAt l L ν ν' j) (t : ℕ) :
    ∀ (y : Site) (k : ℕ), y ∈ ottBox_region L N → 1 ≤ k → k ≤ M → (k - 1) * K < t → t ≤ k * K →
      (∃ b ∈ B, ottBox_index L y ∈ ottBlock_ball b.1 1 ∧ b.2 ≤ k + 1 ∧ k ≤ b.2 + 1) →
      (y ∈ ottDyn_global (ottBox_region L N) l S ν t ↔
        y ∈ ottDyn_global (ottBox_region L N) l S ν' t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rintro y k hy hk1 hkM ht1 ht2 ⟨b, hb, hyb, hbk, hkb⟩
    have hj : ottBox_index L y ∈ ottBox_coarse N := ottEnc_index_mem_coarse hy
    have hyj : y ∈ ottBlock_ball (ottBox_centre L (ottBox_index L y)) L :=
      ottEnc_mem_ball_centre_index L y
    by_cases hc : (ottBox_index L y, k) ∈ B
    · -- a box of `B`: one step back (C5)
      have hk3 : 3 ≤ k := hB3 _ hc
      have hAg : ottEnc_agreeAt l L ν ν' (ottBox_index L y) :=
        hagree _ hc _ hj (ottBlock_self_mem_ball _ 1)
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hwball : ∀ (r : ℕ), r ≤ 3 * l + 2 → ∀ w ∈ ottBlock_ball y r,
          w ∈ ottBlock_ball (ottBox_centre L (ottBox_index L y)) (2 * L + 3 * l + 2) :=
        fun r hr w hw ↦ ottBlock_ball_mono _ (by omega) (ottBlock_mem_ball_add hyj hw)
      refine ottEnc_global_succ_iff _ l S t' (fun u hu ↦ ?_)
        (fun w hw ↦ (hAg (t' + 1) w (hwball _ le_rfl w hw)).1)
        fun w hw s x ↦ (hAg (t' + 1) w (hwball _ (by omega) w hw)).2 s x
      by_cases huΛ : u ∈ ottBox_region L N
      · have huj : ottBox_index L u ∈ ottBlock_ball (ottBox_index L y) 1 :=
          ottEnc_index_mem_ball (by omega) hu
        by_cases ht' : (k - 1) * K < t'
        · exact ih t' (by omega) u k huΛ hk1 hkM ht' (by omega)
            ⟨_, hc, huj, Nat.le_succ k, Nat.le_succ k⟩
        · have hkk : (k - 1) * K = (k - 1 - 1) * K + K := by
            have h1 : k - 1 = k - 1 - 1 + 1 := by omega
            conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
          have h1 : (k - 1 - 1) * K < t' := by
            generalize (k - 1) * K = a at ht1 ht' hkk
            generalize (k - 1 - 1) * K = a' at hkk ⊢
            omega
          have h2 : k ≤ k - 1 + 1 := by omega
          exact ih t' (by omega) u (k - 1) huΛ (by omega) (by omega) h1 (Nat.le_of_not_gt ht')
            ⟨_, hc, huj, h2, (Nat.sub_le k 1).trans (Nat.le_succ k)⟩
      · exact iff_of_false
          (fun h ↦ huΛ (ottDyn_run_subset subset_rfl l S ν 0 hν t' h))
          fun h ↦ huΛ (ottDyn_run_subset subset_rfl l S ν' 0 hν' t' h)
    · -- a box outside `B`: it is good, the chain is the local plus chain (E0)
      have hbox : (ottBox_index L y, k) ∈ ottBox_boxes N M :=
        Finset.mem_product.2 ⟨hj, Finset.mem_Icc.2 ⟨hk1, hkM⟩⟩
      have hadj : ottBox_stGraph.Adj b (ottBox_index L y, k) := by
        rcases (ottEnc_eq_or_adj_iff (a := b) (b := (ottBox_index L y, k))).2
          ⟨hyb, hbk, hkb⟩ with h | h
        · exact absurd (h ▸ hb) hc
        · exact h
      have hgood : ottBox_good (ottBox_region L N) l S L K ν (ottBox_index L y) k := by
        by_contra hng
        exact hc (hclosed b hb _ hbox hadj hng)
      have hAg : ottEnc_agreeAt l L ν ν' (ottBox_index L y) := hagree b hb _ hj hyb
      have hgood' : ottBox_good (ottBox_region L N) l S L K ν' (ottBox_index L y) k :=
        (ottEnc_good_iff_of_agreeAt _ S K hAg k).1 hgood
      have hcore : y ∈ ottBox_core (ottBox_region L N) L (ottBox_index L y) :=
        Finset.mem_inter.2 ⟨hy, ottBlock_ball_mono _ (by omega) hyj⟩
      have htI : t ∈ Finset.Ioc ((k - 1) * K) (k * K) := Finset.mem_Ioc.2 ⟨ht1, ht2⟩
      rw [ottBox_good_global_iff hν hgood htI hcore, ottBox_good_global_iff hν' hgood' htI hcore,
        ottEnc_plus_eq_of_agreeAt _ S hAg]

/-- If `C_Δ(ν) = D ≠ LL` and `L ≥ 3 l + 1`, two noises that agree on the coordinates owned by `D`
agree near every block of `LL` within sup-distance `1` of the block of a box of `Bad(Δ)(ν)`
(owner lemma: the centres near such a block are owned by blocks of `D`). -/
theorem ottEnc_agreeAt_of_cluster_eq {l S L K N M : ℕ} (hL : 3 * l + 1 ≤ L) {Δ D : Finset Site}
    (hD : D ≠ ottBox_coarse N) {ν ν' : OttNoise} (h : ottEnc_agree L N D ν ν')
    (hC : ottEnc_cluster l S L K N M ν Δ = D) :
    ∀ b ∈ ottEnc_badOf M (ottEnc_notGood l S L K N M ν) Δ, ∀ j ∈ ottBox_coarse N,
      j ∈ ottBlock_ball b.1 1 → ottEnc_agreeAt l L ν ν' j := by
  have hC' : ottEnc_clusterOf N M (ottEnc_notGood l S L K N M ν) Δ = D := hC
  have hg : ¬ottEnc_giantOf M (ottEnc_notGood l S L K N M ν) Δ := by
    refine ottEnc_not_giantOf_of_ne (N := N) ?_
    rw [hC']
    exact hD
  intro b hb j hj hjb t w hw
  obtain ⟨ho1, ho2⟩ := ottEnc_own_mem hL hj hw
  refine h t w ?_
  have ho3 : ottEnc_own L N w ∈ ottBlock_ball b.1 (1 + 1) := ottBlock_mem_ball_add hjb ho2
  rw [← hC']
  exact (ottEnc_mem_clusterOf_of_not_giantOf hg).2 ⟨ho1, b, hb, ho3⟩

/-- **Locality of the realised `Bad(Δ)`.** If `C_Δ(ν) = D ≠ LL`, `L ≥ 3 l + 1`, and `ν'` agrees
with `ν` on the coordinates owned by `D`, then `Bad(Δ)` is the same set of boxes for `ν'` and for
`ν`: every box equal or ∗-adjacent to a box of `Bad(Δ)(ν)` has the same status for both noises
(E1 and the owner lemma), and `Bad(Δ)` is determined by these statuses. -/
theorem ottEnc_badOf_eq_of_agree {l S L K N M : ℕ} (hL : 3 * l + 1 ≤ L) {Δ D : Finset Site}
    (hD : D ≠ ottBox_coarse N) {ν ν' : OttNoise} (h : ottEnc_agree L N D ν ν')
    (hC : ottEnc_cluster l S L K N M ν Δ = D) :
    ottEnc_badOf M (ottEnc_notGood l S L K N M ν') Δ =
      ottEnc_badOf M (ottEnc_notGood l S L K N M ν) Δ := by
  have hAg := ottEnc_agreeAt_of_cluster_eq hL hD h hC
  refine ottEnc_badOf_congr fun b hb c hbc ↦ ?_
  unfold ottEnc_notGood
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun hc ↦ not_congr ?_
  have hcb : c.1 ∈ ottBlock_ball b.1 1 := (ottEnc_eq_or_adj_iff.1 hbc).1
  exact ottEnc_good_iff_of_agreeAt _ S K (hAg b hb c.1 (Finset.mem_product.1 hc).1 hcb) c.2

end Ising3D
