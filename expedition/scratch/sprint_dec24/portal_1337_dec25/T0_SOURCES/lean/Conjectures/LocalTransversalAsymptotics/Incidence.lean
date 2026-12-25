import Conjectures.LocalTransversalAsymptotics.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Covering the group-point incidences by few batches

This is Section 2.3 of the written proof.  Sampling is replaced by a greedy choice and by
averaging over all `J`-subsets of the groups.
-/

set_option linter.unusedSectionVars false

namespace LocalTransversalAsymptotics

open Finset

variable {V : Type*} [DecidableEq V]

/-- Every pair from `U × S` lies in one of few batches. -/
theorem prod_cover (U S : Finset V) (y : ℝ) (hy : 1 ≤ y) :
    ∃ Φ : Finset (Finset V), (Φ.card : ℝ) ≤ (2 * U.card / y + 1) * (2 * S.card / y + 1) ∧
      (∀ P ∈ Φ, (P.card : ℝ) ≤ 2 * y) ∧ ∀ u ∈ U, ∀ x ∈ S, ∃ P ∈ Φ, x ∈ P ∧ u ∈ P := by
  obtain ⟨n, f, hn, -, hf, hcov⟩ := exists_blocks U y hy
  obtain ⟨n', g, hn', -, hg, hcov'⟩ := exists_blocks S y hy
  refine ⟨(range n ×ˢ range n').image fun p => f p.1 ∪ g p.2, ?_, ?_, ?_⟩
  · have h1 : (((range n ×ˢ range n').image fun p => f p.1 ∪ g p.2).card : ℝ) ≤ n * n' := by
      exact_mod_cast card_image_le.trans (by simp)
    have hy0 : 0 < y := by linarith
    exact h1.trans (mul_le_mul hn hn' (Nat.cast_nonneg _) (by positivity))
  · intro P hP
    obtain ⟨p, -, rfl⟩ := mem_image.1 hP
    have : ((f p.1 ∪ g p.2).card : ℝ) ≤ (f p.1).card + (g p.2).card := by
      exact_mod_cast card_union_le _ _
    have := hf p.1
    have := hg p.2
    linarith
  · intro u hu x hx
    obtain ⟨i, hi, hui⟩ := hcov u hu
    obtain ⟨j, hj, hxj⟩ := hcov' x hx
    exact ⟨f i ∪ g j, mem_image.2 ⟨(i, j), mem_product.2 ⟨hi, hj⟩, rfl⟩,
      mem_union_right _ hxj, mem_union_left _ hui⟩

/-- Some `J`-subset of the indices is contained in many of the sets `N y`. -/
theorem popular_subset {α ι : Type*} [DecidableEq ι] (I : Finset ι) (Y : Finset α)
    (N : α → Finset ι) (J d : ℕ) (hJ : J ≤ I.card) (hN : ∀ y ∈ Y, N y ⊆ I)
    (hd : ∀ y ∈ Y, d ≤ (N y).card) :
    ∃ K ⊆ I, K.card = J ∧
      Y.card * d.choose J ≤ (Y.filter fun y => K ⊆ N y).card * I.card.choose J := by
  have hne : (I.powersetCard J).Nonempty := powersetCard_nonempty.2 hJ
  have hsum : ∑ K ∈ I.powersetCard J, (Y.filter fun y => K ⊆ N y).card
      = ∑ y ∈ Y, ((N y).card).choose J := by
    have h1 : ∑ K ∈ I.powersetCard J, (Y.filter fun y => K ⊆ N y).card
        = ∑ y ∈ Y, ((I.powersetCard J).filter fun K => K ⊆ N y).card := by
      simp only [card_filter]
      exact sum_comm
    rw [h1]
    refine sum_congr rfl fun y hy => ?_
    have : ((I.powersetCard J).filter fun K => K ⊆ N y) = (N y).powersetCard J := by
      ext K
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hN y hy), h.2⟩, h.1⟩⟩
    rw [this, card_powersetCard]
  have hbest : ∃ K ∈ I.powersetCard J,
      Y.card * d.choose J ≤ (Y.filter fun y => K ⊆ N y).card * I.card.choose J := by
    refine exists_le_of_sum_le hne ?_
    rw [sum_const, card_powersetCard, ← sum_mul, hsum, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    calc Y.card * d.choose J = ∑ _y ∈ Y, d.choose J := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ Y, ((N y).card).choose J :=
          sum_le_sum fun y hy => Nat.choose_le_choose J (hd y hy)
  obtain ⟨K, hK, h⟩ := hbest
  rw [mem_powersetCard] at hK
  exact ⟨K, hK.1, hK.2, h⟩

theorem choose_ratio (J d n : ℕ) (hJd : J ≤ d) (Y C : ℕ)
    (h : Y * d.choose J ≤ C * n.choose J) :
    (Y : ℝ) * ((d : ℝ) - J) ^ J ≤ C * (n : ℝ) ^ J := by
  have h1 : (((d + 1 - J : ℕ) : ℝ) ^ J) / (J.factorial : ℝ) ≤ (d.choose J : ℝ) :=
    Nat.pow_le_choose J d
  have h2 : (n.choose J : ℝ) ≤ (n : ℝ) ^ J / (J.factorial : ℝ) := Nat.choose_le_pow_div J n
  have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast J.factorial_pos
  have h3 : ((d : ℝ) - J) ^ J ≤ ((d + 1 - J : ℕ) : ℝ) ^ J := by
    have hdj : (J : ℝ) ≤ d := by exact_mod_cast hJd
    apply pow_le_pow_left₀ (by linarith)
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have h4 : (Y : ℝ) * d.choose J ≤ C * n.choose J := by exact_mod_cast h
  have h5 : (Y : ℝ) * (((d : ℝ) - J) ^ J / J.factorial) ≤ C * ((n : ℝ) ^ J / J.factorial) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (le_trans h4 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
    exact le_trans (div_le_div_of_nonneg_right h3 hf.le) h1
  rw [← mul_div_assoc, ← mul_div_assoc] at h5
  exact (div_le_div_iff_of_pos_right hf).1 h5

/-- The pairs `(i, y)` of `R` are all covered by `Φ`, together with every point of `G i`. -/
def Covers (Φ : Finset (Finset V)) (G : ℕ → Finset V) (R : Finset (ℕ × V)) : Prop :=
  ∀ p ∈ R, ∀ x ∈ G p.1, ∃ P ∈ Φ, x ∈ P ∧ p.2 ∈ P

/-- The greedy phase: repeatedly batch `J` groups with many common points. -/
theorem peel (G : ℕ → Finset V) (R0 : Finset (ℕ × V)) (step end_ : ℝ) (β : ℝ)
    (hstep : 0 < step)
    (h : ∀ R ⊆ R0,
      (∃ Φ : Finset (Finset V), (Φ.card : ℝ) ≤ end_ ∧ (∀ P ∈ Φ, (P.card : ℝ) ≤ β) ∧
        Covers Φ G R) ∨
      ∃ (P : Finset V) (D : Finset (ℕ × V)), (P.card : ℝ) ≤ β ∧ D ⊆ R ∧ step ≤ D.card ∧
        Covers {P} G D) :
    ∀ R ⊆ R0, ∃ Φ : Finset (Finset V), (Φ.card : ℝ) ≤ R.card / step + end_ ∧
      (∀ P ∈ Φ, (P.card : ℝ) ≤ β) ∧ Covers Φ G R := by
  intro R
  induction R using Finset.strongInduction with
  | _ R ih =>
    intro hR
    rcases h R hR with ⟨Φ, h1, h2, h3⟩ | ⟨P, D, hP, hD, hsize, hcov⟩
    · refine ⟨Φ, le_trans h1 ?_, h2, h3⟩
      have : (0 : ℝ) ≤ R.card / step := div_nonneg (Nat.cast_nonneg _) hstep.le
      linarith
    · have hDne : D.Nonempty := by
        rw [← card_pos]
        have : (0 : ℝ) < D.card := lt_of_lt_of_le hstep hsize
        exact_mod_cast this
      have hss : R \ D ⊂ R := sdiff_ssubset hD hDne
      obtain ⟨Φ, h1, h2, h3⟩ := ih _ hss (sdiff_subset.trans hR)
      refine ⟨insert P Φ, ?_, ?_, ?_⟩
      · have hc : ((insert P Φ).card : ℝ) ≤ Φ.card + 1 := by exact_mod_cast card_insert_le _ _
        have hsd : ((R \ D).card : ℝ) = R.card - D.card := by
          rw [card_sdiff_of_subset hD, Nat.cast_sub (card_le_card hD)]
        have : ((R \ D).card : ℝ) / step + 1 ≤ R.card / step := by
          rw [div_add_one hstep.ne']
          exact div_le_div_of_nonneg_right (by linarith) hstep.le
        linarith
      · intro Q hQ
        rcases mem_insert.1 hQ with rfl | hQ
        exacts [hP, h2 Q hQ]
      · intro p hp x hx
        by_cases hpD : p ∈ D
        · obtain ⟨Q, hQ, h⟩ := hcov p hpD x hx
          rw [mem_singleton] at hQ
          exact ⟨P, mem_insert_self _ _, hQ ▸ h⟩
        · obtain ⟨Q, hQ, h⟩ := h3 p (mem_sdiff.2 ⟨hp, hpD⟩) x hx
          exact ⟨Q, mem_insert_of_mem hQ, h⟩

/-- **The incidence cover.** -/
theorem cover_incidences (θ M M1 β : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hM : 1 ≤ M) (hM1 : 1 ≤ M1)
    (hβ : 0 < β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ : ℝ, 0 < σ → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → Ev fun T k =>
      ∀ (V : Type) [DecidableEq V] (n : ℕ) (S Z : Finset V) (G W : ℕ → Finset V),
        (n : ℝ) ≤ 3 * M1 * L * ((k : ℝ) / T) → (S.card : ℝ) ≤ M1 * k → (Z.card : ℝ) ≤ M * k →
        (∀ i, G i ⊆ S) → (∀ i, ((G i).card : ℝ) ≤ T / L) →
        (∀ J : Finset ℕ, J ⊆ range n → (J.card : ℝ) ≤ σ * L / 2 →
          ((Z.filter fun y => ∃ i ∈ J, y ∈ W i).card : ℝ) ≤ ρ * k) →
        ∃ Φ : Finset (Finset V), (Φ.card : ℝ) ≤ β * ((k : ℝ) / T) ^ 2 ∧
          (∀ P ∈ Φ, (P.card : ℝ) ≤ θ / 2 * T) ∧
          ∀ i < n, ∀ y ∈ Z, y ∈ W i → ∀ x ∈ G i, ∃ P ∈ Φ, x ∈ P ∧ y ∈ P := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = β * θ ^ 2 / (1000 * M1) := ⟨_, rfl⟩
  have hM10 : 0 < M1 := by linarith
  have hM0 : 0 < M := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  refine ⟨ρ, hρ0, fun σ hσ => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 9 * M1 / σ + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌈48 * M * D / (θ * β)⌉₊ + 1 := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by omega
  have hJβ : 48 * M * D ≤ J * (θ * β) := by
    have h1 : 48 * M * D / (θ * β) ≤ J := by
      refine le_trans (Nat.le_ceil _) ?_
      rw [hJdef]
      exact_mod_cast Nat.le_succ _
    rwa [div_le_iff₀ (by positivity)] at h1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = β * θ ^ 2 / (1000 * (M + M1)) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  refine ⟨max (max ⌈6 / σ⌉₊ ⌈D⌉₊) (max ⌈4 * J / θ⌉₊ 1), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLσ : 6 / σ ≤ L := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
  have hLD : D ≤ L := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL)
  have hLJ : 4 * J / θ ≤ L := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = ζ * (ζ / (6 * M1 * L)) ^ J := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  refine (Ev.large (8 / θ)
    (max (max (max 1 (θ / ρ)) (max (θ / ζ) (2 * J / ζ)))
      (max (θ / (4 * c1)) (18 * M1 * L / β)))).mono ?_
  rintro T k ⟨hT, hq, hT1⟩ V _ n S Z G W hn hS hZ hGS hGc hfew
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (k : ℝ) / T := ⟨_, rfl⟩
  rw [← hqdef] at hn hq ⊢
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hkq : (k : ℝ) = q * T := by rw [hqdef, div_mul_cancel₀ _ hTpos.ne']
  have hq1 : 1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hq)
  have hqρ : θ / ρ ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hq)
  have hqζ : θ / ζ ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hq)
  have hqJ : 2 * J / ζ ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hq)
  have hqc : θ / (4 * c1) ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq)
  have hqL : 18 * M1 * L / β ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq)
  have hq0 : 0 < q := by linarith
  have hθT : 8 ≤ θ * T := by
    have := mul_le_mul_of_nonneg_left hT hθ.le
    rwa [mul_div_cancel₀ _ hθ.ne'] at this
  have hθρ : θ ≤ ρ * q := by
    have := (div_le_iff₀ hρ0).1 hqρ; linarith
  have hθζ : θ ≤ ζ * q := by
    have := (div_le_iff₀ hζ0).1 hqζ; linarith
  have h2J : 2 * J ≤ ζ * q := by
    have := (div_le_iff₀ hζ0).1 hqJ; linarith
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · refine ⟨∅, ?_, by simp, fun i hi => by omega⟩
    simp; positivity
  have hIne : (range n).Nonempty := ⟨0, mem_range.2 hnpos⟩
  -- points lying in many cores
  set H : Finset V := Z.filter fun y => D * q ≤ (((range n).filter fun i => y ∈ W i).card : ℝ)
    with hHdef
  have hHcard : (H.card : ℝ) ≤ 2 * ρ * k := by
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = D / (3 * M1 * L) := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := by rw [hl]; positivity
    have hl1 : l ≤ 1 := by
      rw [hl, div_le_one (by positivity)]
      have h1 : (L : ℝ) * 1 ≤ L * (3 * M1) := mul_le_mul_of_nonneg_left (by linarith) hL0.le
      linarith
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊σ * L / 2⌋₊ := ⟨_, rfl⟩
    have hσL : 6 ≤ σ * L := by
      have := (div_le_iff₀ hσ).1 hLσ; linarith
    have hs3 : σ * L / 3 ≤ s := by
      have := Nat.lt_floor_add_one (σ * L / 2)
      rw [← hs] at this
      linarith
    obtain ⟨K, hKlen, hKI, hrest⟩ := greedy (range n) hIne
      (fun y => (range n).filter fun i => y ∈ W i) l hl1 s H (fun y hy => by
        refine ⟨filter_subset _ _, le_trans ?_ (mem_filter.1 hy).2⟩
        rw [card_range]
        refine le_trans (mul_le_mul_of_nonneg_left hn hl0) (le_of_eq ?_)
        rw [hl]; field_simp)
    have hhalf : (1 - l) ^ s ≤ 1 / 2 := by
      have h1 : (1 - l) ^ s ≤ (Real.exp (-l)) ^ s :=
        pow_le_pow_left₀ (by linarith) (by
          have := Real.add_one_le_exp (-l); linarith) s
      rw [← Real.exp_nat_mul] at h1
      have h2 : 1 ≤ (s : ℝ) * l := by
        have h3 : σ * L / 3 * l ≤ s * l := mul_le_mul_of_nonneg_right hs3 hl0
        have h4 : σ * L / 3 * l = σ * D / (9 * M1) := by
          rw [hl]; field_simp; ring
        have h5 : 1 ≤ σ * D / (9 * M1) := by
          rw [le_div_iff₀ (by positivity), hD]
          have : σ * (9 * M1 / σ + 1) = 9 * M1 + σ := by field_simp
          linarith
        linarith
      have h6 : Real.exp ((s : ℝ) * -l) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h7 := Real.exp_neg_one_lt_half
      linarith
    have hKfin : ((K.toFinset).card : ℝ) ≤ σ * L / 2 := by
      have h1 : K.toFinset.card ≤ s := le_trans (List.toFinset_card_le _) hKlen
      refine le_trans (show ((K.toFinset).card : ℝ) ≤ s by exact_mod_cast h1) ?_
      rw [hs]; exact Nat.floor_le (by positivity)
    have hcov := hfew K.toFinset (fun i hi => hKI i (List.mem_toFinset.1 hi)) hKfin
    set H0 := H.filter fun y => ∀ i ∈ K, i ∉ (range n).filter fun i => y ∈ W i with hH0
    have hsub : H ⊆ H0 ∪ Z.filter fun y => ∃ i ∈ K.toFinset, y ∈ W i := by
      intro y hy
      by_cases h : ∀ i ∈ K, i ∉ (range n).filter fun i => y ∈ W i
      · exact mem_union_left _ (mem_filter.2 ⟨hy, h⟩)
      · push Not at h
        obtain ⟨i, hi, h⟩ := h
        exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hy).1,
          i, List.mem_toFinset.2 hi, (mem_filter.1 h).2⟩)
    have h1 : (H.card : ℝ) ≤ H0.card + ρ * k := by
      have h2 := le_trans (card_le_card hsub) (card_union_le _ _)
      have h3 : (H.card : ℝ) ≤ H0.card + (Z.filter fun y => ∃ i ∈ K.toFinset, y ∈ W i).card := by
        exact_mod_cast h2
      linarith
    have h4 : (H0.card : ℝ) ≤ 1 / 2 * H.card :=
      le_trans hrest (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _))
    linarith
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℝ, y0 = θ * T / 4 := ⟨_, rfl⟩
  have hy01 : 1 ≤ y0 := by rw [hy0]; linarith
  have hy00 : 0 < y0 := by linarith
  have hSblocks : 2 * (S.card : ℝ) / y0 + 1 ≤ 9 * M1 * q / θ := by
    have h1 : 2 * (S.card : ℝ) / y0 ≤ 8 * M1 * q / θ := by
      have e : 8 * M1 * q / θ = 2 * (M1 * k) / y0 := by
        rw [hy0, hkq]; field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hy00.le
    have h2 : 1 ≤ M1 * q / θ := by
      rw [le_div_iff₀ hθ, one_mul]
      exact le_trans hθ1 (one_le_mul_of_one_le_of_one_le hM1 hq1)
    have e : 9 * M1 * q / θ = 8 * M1 * q / θ + M1 * q / θ := by ring
    linarith
  have hUblocks : ∀ (U : Finset V) (τ : ℝ), θ ≤ τ * q → (U.card : ℝ) ≤ 2 * τ * k →
      2 * (U.card : ℝ) / y0 + 1 ≤ 17 * τ * q / θ := by
    intro U τ hτ hU
    have h1 : 2 * (U.card : ℝ) / y0 ≤ 16 * τ * q / θ := by
      have e : 16 * τ * q / θ = 2 * (2 * τ * k) / y0 := by
        rw [hy0, hkq]; field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hy00.le
    have h2 : 1 ≤ τ * q / θ := by rwa [le_div_iff₀ hθ, one_mul]
    have e : 17 * τ * q / θ = 16 * τ * q / θ + τ * q / θ := by ring
    linarith
  obtain ⟨Φ1, hΦ1, hΦ1s, hΦ1c⟩ := prod_cover H S y0 hy01
  have hΦ1' : (Φ1.card : ℝ) ≤ β / 6 * q ^ 2 := by
    refine hΦ1.trans ?_
    have h1 := hUblocks H ρ hθρ hHcard
    have hb1 : 0 ≤ 2 * (S.card : ℝ) / y0 + 1 :=
      add_nonneg (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hy00.le) zero_le_one
    have hb2 : 0 ≤ 17 * ρ * q / θ := div_nonneg (mul_nonneg (by linarith) hq0.le) hθ.le
    have h2 := le_trans (mul_le_mul_of_nonneg_right h1 hb1) (mul_le_mul_of_nonneg_left hSblocks hb2)
    refine h2.trans ?_
    have e : 17 * ρ * q / θ * (9 * M1 * q / θ) = 153 / 1000 * β * q ^ 2 := by
      rw [hρ]; field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg q)
    linarith
  -- the remaining incidences
  set R0 : Finset (ℕ × V) := (range n ×ˢ Z).filter fun p => p.2 ∈ W p.1 ∧ p.2 ∉ H with hR0
  have hR0card : (R0.card : ℝ) ≤ M * D * q * k := by
    have h1 : R0.card = ∑ y ∈ Z, (R0.filter fun p => p.2 = y).card :=
      card_eq_sum_card_fiberwise fun p hp => (mem_product.1 (mem_filter.1 hp).1).2
    have h2 : ∀ y ∈ Z, ((R0.filter fun p => p.2 = y).card : ℝ) ≤ D * q := by
      intro y hy
      by_cases hyH : y ∈ H
      · have : (R0.filter fun p => p.2 = y) = ∅ := by
          rw [filter_eq_empty_iff]
          rintro p hp rfl
          exact (mem_filter.1 hp).2.2 hyH
        rw [this]
        simp; positivity
      · have h3 : (R0.filter fun p => p.2 = y).card
            ≤ ((range n).filter fun i => y ∈ W i).card := by
          refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun a ha b hb hab => ?_)
          · rw [Finset.mem_coe, mem_filter] at hp
            have := mem_filter.1 hp.1
            exact mem_filter.2 ⟨(mem_product.1 this.1).1, hp.2 ▸ this.2.1⟩
          · rw [Finset.mem_coe, mem_filter] at ha hb
            exact Prod.ext hab (ha.2.trans hb.2.symm)
        have h4 : ¬ D * q ≤ (((range n).filter fun i => y ∈ W i).card : ℝ) :=
          fun h => hyH (mem_filter.2 ⟨hy, h⟩)
        exact le_trans (by exact_mod_cast h3) (not_le.1 h4).le
    have h3 : (R0.card : ℝ) ≤ Z.card * (D * q) := by
      rw [h1]
      push_cast
      refine le_trans (sum_le_sum h2) ?_
      rw [sum_const, nsmul_eq_mul]
    refine h3.trans ?_
    have := mul_le_mul_of_nonneg_right hZ (show 0 ≤ D * q by positivity)
    exact this.trans_eq (by ring)
  obtain ⟨step, hstepdef⟩ : ∃ step : ℝ, step = J * (θ * T / 8) := ⟨_, rfl⟩
  have hstep : 0 < step := by
    have : (0 : ℝ) < J := by exact_mod_cast hJ1
    have : 0 < θ * T / 8 := by positivity
    rw [hstepdef]; positivity
  obtain ⟨end_, hend⟩ : ∃ end_ : ℝ, end_ = β / 2 * q ^ 2 := ⟨_, rfl⟩
  have hpeel := peel G R0 step end_ (θ / 2 * T) hstep ?_ R0 Subset.rfl
  · obtain ⟨Φ2, hΦ2, hΦ2s, hΦ2c⟩ := hpeel
    refine ⟨Φ1 ∪ Φ2, ?_, ?_, ?_⟩
    · have h1 : (R0.card : ℝ) / step ≤ β / 6 * q ^ 2 := by
        rw [div_le_iff₀ hstep]
        refine hR0card.trans ?_
        have h2 := mul_le_mul_of_nonneg_left hJβ (show 0 ≤ T * q ^ 2 / 48 by positivity)
        have e1 : T * q ^ 2 / 48 * (48 * M * D) = M * D * q * k := by rw [hkq]; ring
        have e2 : T * q ^ 2 / 48 * (J * (θ * β)) = β / 6 * q ^ 2 * step := by
          rw [hstepdef]; ring
        linarith
      have h3 : ((Φ1 ∪ Φ2).card : ℝ) ≤ Φ1.card + Φ2.card := by exact_mod_cast card_union_le _ _
      have h4 : 0 ≤ β * q ^ 2 := by positivity
      rw [hend] at hΦ2
      linarith
    · intro P hP
      rcases mem_union.1 hP with hP | hP
      · refine (hΦ1s P hP).trans_eq ?_
        rw [hy0]; ring
      · exact hΦ2s P hP
    · intro i hi y hy hyW x hx
      by_cases hyH : y ∈ H
      · obtain ⟨P, hP, h⟩ := hΦ1c y hyH x (hGS i hx)
        exact ⟨P, mem_union_left _ hP, h⟩
      · have hp : (i, y) ∈ R0 :=
          mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hi, hy⟩, hyW, hyH⟩
        obtain ⟨P, hP, h⟩ := hΦ2c (i, y) hp x hx
        exact ⟨P, mem_union_right _ hP, h⟩
  -- one step of the peeling, or the end game
  intro R hR
  set N : V → Finset ℕ := fun y => (range n).filter fun i => (i, y) ∈ R with hN
  set Y : Finset V := Z.filter fun y => ζ * q ≤ ((N y).card : ℝ) with hY
  have hRmem : ∀ p ∈ R, p.1 < n ∧ p.2 ∈ Z := by
    intro p hp
    have := mem_product.1 (mem_filter.1 (hR hp)).1
    exact ⟨mem_range.1 this.1, this.2⟩
  have hGsmall : ∀ i, ((G i).card : ℝ) ≤ y0 / J := by
    intro i
    refine (hGc i).trans ?_
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
    rw [div_le_div_iff₀ hL0 hJ0, hy0]
    have := (div_le_iff₀ hθ).1 hLJ
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ (T : ℝ) / 4 by positivity)
    linarith
  by_cases hbig : ζ * k ≤ (Y.card : ℝ)
  · right
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌈ζ * q⌉₊ := ⟨_, rfl⟩
    have hdq : ζ * q ≤ d := by rw [hd]; exact Nat.le_ceil _
    have hJd : J ≤ d := by
      have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      have : (J : ℝ) ≤ d := by linarith
      exact_mod_cast this
    have hdY : ∀ y ∈ Y, d ≤ (N y).card := fun y hy => by rw [hd]; exact Nat.ceil_le.2 (mem_filter.1 hy).2
    have hJn : J ≤ (range n).card := by
      have hYne : Y.Nonempty := by
        rw [← card_pos]
        have hk0 : (0 : ℝ) < k := by rw [hkq]; positivity
        have : (0 : ℝ) < Y.card := lt_of_lt_of_le (by positivity) hbig
        exact_mod_cast this
      obtain ⟨y, hy⟩ := hYne
      exact le_trans hJd (le_trans (hdY y hy) (card_le_card (filter_subset _ _)))
    obtain ⟨K, hKI, hKJ, hpop⟩ := popular_subset (range n) Y N J d hJn
      (fun y _ => filter_subset _ _) hdY
    set C := Y.filter fun y => K ⊆ N y with hC
    have hCbig : y0 ≤ C.card := by
      have h1 := choose_ratio J d n hJd Y.card C.card (by rwa [card_range] at hpop)
      have h2 : (ζ * q / 2) ^ J ≤ ((d : ℝ) - J) ^ J := by
        refine pow_le_pow_left₀ (by positivity) ?_ J
        linarith
      have h3 : (n : ℝ) ^ J ≤ (3 * M1 * L * q) ^ J :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hn J
      have h4 : ζ * k * (ζ * q / 2) ^ J ≤ C.card * (3 * M1 * L * q) ^ J :=
        le_trans (mul_le_mul hbig h2 (by positivity) (Nat.cast_nonneg _))
          (le_trans h1 (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
      have e : ζ * k * (ζ * q / 2) ^ J = (c1 * k) * (3 * M1 * L * q) ^ J := by
        have e1 : ζ * q / 2 = ζ / (6 * M1 * L) * (3 * M1 * L * q) := by field_simp; ring
        rw [hc1, e1, mul_pow]; ring
      rw [e] at h4
      have h5 : c1 * k ≤ C.card := le_of_mul_le_mul_right h4 (by positivity)
      have h6 : y0 ≤ c1 * k := by
        have h7 := (div_le_iff₀ (show 0 < 4 * c1 by positivity)).1 hqc
        have h8 := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) T)
        rw [hy0, hkq]
        linarith
      linarith
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊y0⌋₊ := ⟨_, rfl⟩
    have hmC : m ≤ C.card := by rw [hm]; exact Nat.floor_le_of_le hCbig
    obtain ⟨C', hC', hC'card⟩ := exists_subset_card_eq hmC
    have hm8 : θ * T / 8 ≤ m := by
      have := Nat.lt_floor_add_one y0
      rw [← hm] at this
      rw [hy0] at this
      linarith
    refine ⟨K.biUnion G ∪ C', K ×ˢ C', ?_, ?_, ?_, ?_⟩
    · have h1 : ((K.biUnion G).card : ℝ) ≤ y0 := by
        have h2 : ((K.biUnion G).card : ℝ) ≤ ∑ i ∈ K, ((G i).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        refine h2.trans (le_trans (sum_le_sum fun i _ => hGsmall i) ?_)
        have hJ0 : (J : ℝ) ≠ 0 := by
          have : (0 : ℝ) < J := by exact_mod_cast hJ1
          exact this.ne'
        rw [sum_const, hKJ, nsmul_eq_mul, mul_div_cancel₀ _ hJ0]
      have h3 : (m : ℝ) ≤ y0 := by rw [hm]; exact Nat.floor_le (by linarith)
      have h4 : ((K.biUnion G ∪ C').card : ℝ) ≤ (K.biUnion G).card + C'.card := by
        exact_mod_cast card_union_le _ _
      rw [hC'card] at h4
      have e : θ / 2 * (T : ℝ) = y0 + y0 := by rw [hy0]; ring
      linarith
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      have h3 := (mem_filter.1 (hC' h2)).2 h1
      exact (mem_filter.1 h3).2
    · rw [card_product, hKJ, hC'card, hstepdef]
      push_cast
      exact mul_le_mul_of_nonneg_left hm8 (Nat.cast_nonneg _)
    · intro p hp x hx
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact ⟨_, mem_singleton_self _,
        mem_union_left _ (mem_biUnion.2 ⟨p.1, h1, hx⟩), mem_union_right _ h2⟩
  · left
    have hbig' : (Y.card : ℝ) ≤ 2 * (ζ / 2) * k := by
      have := (not_le.1 hbig).le; linarith
    obtain ⟨Φ3, hΦ3, hΦ3s, hΦ3c⟩ := prod_cover Y S y0 hy01
    set Vs : ℕ → Finset V := fun i => Z.filter fun y => (i, y) ∈ R ∧ y ∉ Y with hVs
    have hblocks : ∀ i, ∃ (m : ℕ) (f : ℕ → Finset V), (m : ℝ) ≤ 2 * (Vs i).card / y0 + 1 ∧
        (∀ j, f j ⊆ Vs i) ∧ (∀ j, ((f j).card : ℝ) ≤ y0) ∧
        ∀ x ∈ Vs i, ∃ j ∈ range m, x ∈ f j := fun i => exists_blocks _ _ hy01
    choose mm f hmm _ hfc hfcov using hblocks
    set Φ4 : Finset (Finset V) :=
      (range n).biUnion fun i => (range (mm i)).image fun j => G i ∪ f i j with hΦ4
    have hΦ4card : (Φ4.card : ℝ) ≤ ∑ i ∈ range n, (2 * ((Vs i).card : ℝ) / y0 + 1) := by
      have h1 : Φ4.card ≤ ∑ i ∈ range n, mm i := by
        refine le_trans card_biUnion_le (sum_le_sum fun i _ => ?_)
        exact le_trans card_image_le (card_range _).le
      have h2 : (Φ4.card : ℝ) ≤ ∑ i ∈ range n, (mm i : ℝ) := by exact_mod_cast h1
      exact h2.trans (sum_le_sum fun i _ => hmm i)
    have hVsum : ∑ i ∈ range n, ((Vs i).card : ℝ) ≤ M * k * (ζ * q) := by
      have h1 : ∑ i ∈ range n, (Vs i).card
          = ∑ y ∈ Z, ((range n).filter fun i => (i, y) ∈ R ∧ y ∉ Y).card := by
        simp only [hVs, card_filter]
        exact sum_comm
      have h2 : ∀ y ∈ Z, (((range n).filter fun i => (i, y) ∈ R ∧ y ∉ Y).card : ℝ)
          ≤ ζ * q := by
        intro y hy
        by_cases hyY : y ∈ Y
        · have : ((range n).filter fun i => (i, y) ∈ R ∧ y ∉ Y) = ∅ := by
            rw [filter_eq_empty_iff]
            exact fun i _ h => h.2 hyY
          rw [this]; simp; positivity
        · have h3 : ((range n).filter fun i => (i, y) ∈ R ∧ y ∉ Y).card ≤ (N y).card :=
            card_le_card fun i hi => by
              have := mem_filter.1 hi
              exact mem_filter.2 ⟨this.1, this.2.1⟩
          have h4 : ¬ ζ * q ≤ ((N y).card : ℝ) := fun h => hyY (mem_filter.2 ⟨hy, h⟩)
          exact le_trans (by exact_mod_cast h3) (not_le.1 h4).le
      have h3 : ∑ i ∈ range n, ((Vs i).card : ℝ) ≤ Z.card * (ζ * q) := by
        rw [← Nat.cast_sum, h1]
        push_cast
        refine le_trans (sum_le_sum h2) ?_
        rw [sum_const, nsmul_eq_mul]
      exact h3.trans (mul_le_mul_of_nonneg_right hZ (by positivity))
    have hΦ4' : (Φ4.card : ℝ) ≤ 8 * M * ζ * q ^ 2 / θ + 3 * M1 * L * q := by
      refine hΦ4card.trans ?_
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum]
      have h1 : 2 * ∑ i ∈ range n, ((Vs i).card : ℝ) / y0 ≤ 8 * M * ζ * q ^ 2 / θ := by
        have e : 8 * M * ζ * q ^ 2 / θ = 2 * (M * k * (ζ * q)) / y0 := by
          rw [hy0, hkq]; field_simp; ring
        rw [← sum_div, ← mul_div_assoc, e]
        exact div_le_div_of_nonneg_right (by linarith) hy00.le
      rw [← sum_div, ← mul_div_assoc] at h1
      linarith
    refine ⟨Φ3 ∪ Φ4, ?_, ?_, ?_⟩
    · have h3 : ((Φ3 ∪ Φ4).card : ℝ) ≤ Φ3.card + Φ4.card := by exact_mod_cast card_union_le _ _
      have h4 : (Φ3.card : ℝ) ≤ 17 * (ζ / 2) * q / θ * (9 * M1 * q / θ) * 2 := by
        refine hΦ3.trans ?_
        have h5 : 2 * (Y.card : ℝ) / y0 + 1 ≤ 17 * ζ * q / θ :=
          hUblocks Y ζ hθζ (le_trans hbig' (by
            have : 0 ≤ ζ * k := by positivity
            linarith))
        have hb1 : 0 ≤ 2 * (S.card : ℝ) / y0 + 1 :=
          add_nonneg (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hy00.le) zero_le_one
        have hb2 : 0 ≤ 17 * ζ * q / θ := div_nonneg (mul_nonneg (by linarith) hq0.le) hθ.le
        have h9 := le_trans (mul_le_mul_of_nonneg_right h5 hb1) (mul_le_mul_of_nonneg_left hSblocks hb2)
        refine h9.trans (le_of_eq ?_)
        ring
      have h6 : 17 * (ζ / 2) * q / θ * (9 * M1 * q / θ) * 2 ≤ 153 / 1000 * β * q ^ 2 := by
        have e : 17 * (ζ / 2) * q / θ * (9 * M1 * q / θ) * 2
            = 153 / 1000 * β * q ^ 2 * (M1 / (M + M1)) := by
          rw [hζ]; field_simp; ring
        rw [e]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by positivity)]; linarith
      have h7 : 8 * M * ζ * q ^ 2 / θ ≤ 8 / 1000 * β * q ^ 2 := by
        have e : 8 * M * ζ * q ^ 2 / θ = 8 / 1000 * β * q ^ 2 * (θ * (M / (M + M1))) := by
          rw [hζ]; field_simp
        rw [e]
        refine mul_le_of_le_one_right (by positivity) ?_
        have h11 : M / (M + M1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h12 := mul_le_mul hθ1 h11 (by positivity) zero_le_one
        linarith
      have h8 : 3 * M1 * L * q ≤ β / 6 * q ^ 2 := by
        have := (div_le_iff₀ hβ).1 hqL
        have := mul_le_mul_of_nonneg_right this hq0.le
        linarith
      have h9 : 0 ≤ β * q ^ 2 := by positivity
      rw [hend]
      linarith
    · intro P hP
      have e : θ / 2 * (T : ℝ) = y0 + y0 := by rw [hy0]; ring
      rcases mem_union.1 hP with hP | hP
      · have := hΦ3s P hP; linarith
      · obtain ⟨i, -, hP⟩ := mem_biUnion.1 hP
        obtain ⟨j, -, rfl⟩ := mem_image.1 hP
        have h1 : ((G i ∪ f i j).card : ℝ) ≤ (G i).card + (f i j).card := by
          exact_mod_cast card_union_le _ _
        have h2 := hfc i j
        have h3 : ((G i).card : ℝ) ≤ y0 := (hGsmall i).trans
          (div_le_self hy00.le (by exact_mod_cast hJ1))
        linarith
    · intro p hp x hx
      obtain ⟨hpn, hpZ⟩ := hRmem p hp
      by_cases hpY : p.2 ∈ Y
      · obtain ⟨P, hP, h⟩ := hΦ3c p.2 hpY x (hGS _ hx)
        exact ⟨P, mem_union_left _ hP, h⟩
      · have hpV : p.2 ∈ Vs p.1 := mem_filter.2 ⟨hpZ, hp, hpY⟩
        obtain ⟨j, hj, hpf⟩ := hfcov _ _ hpV
        exact ⟨G p.1 ∪ f p.1 j, mem_union_right _ (mem_biUnion.2 ⟨p.1, mem_range.2 hpn,
          mem_image.2 ⟨j, hj, rfl⟩⟩), mem_union_left _ hx, mem_union_right _ hpf⟩

end LocalTransversalAsymptotics
