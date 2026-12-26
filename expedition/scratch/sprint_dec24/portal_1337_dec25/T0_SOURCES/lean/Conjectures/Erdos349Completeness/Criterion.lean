import Conjectures.Erdos349Completeness.Thick
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Pairing

/-!
# Subset sums, spectra and the three-part completeness criterion

`FS a I` is the set of sums of the terms of `a` over finite sets of indices in `I`.
The criterion is Fan's Theorem 2.2 in the case of a countable square spectrum.
-/

open Filter Topology

namespace Erdos349

/-- Sums of distinct terms (distinct indices) of `a` with indices in `I`, including zero. -/
def FS (a : ℕ → ℕ) (I : Set ℕ) : Set ℕ := {m | ∃ F : Finset ℕ, ↑F ⊆ I ∧ ∑ n ∈ F, a n = m}

/-- A set of naturals is complete if it contains every sufficiently large integer. -/
def IsComplete' (S : Set ℕ) : Prop := ∀ᶠ m : ℕ in atTop, m ∈ S

/-- Bounded gaps. -/
def Syndetic' (S : Set ℕ) : Prop := ∃ g, ∀ n, ∃ x ∈ S, n ≤ x ∧ x ≤ n + g

/-- `θ` lies in the `q`-spectrum of the terms of `a` indexed by `I`. -/
def InSpec (q : ℕ) (a : ℕ → ℕ) (I : Set ℕ) (θ : UnitAddCircle) : Prop :=
  Summable (I.indicator fun n => ‖a n • θ‖ ^ q)

lemma FS_mono (a : ℕ → ℕ) {I J : Set ℕ} (h : I ⊆ J) : FS a I ⊆ FS a J :=
  fun _ ⟨F, hF, hs⟩ => ⟨F, hF.trans h, hs⟩

lemma FS_add {a : ℕ → ℕ} {I J : Set ℕ} (h : Disjoint I J) {x y : ℕ} (hx : x ∈ FS a I)
    (hy : y ∈ FS a J) : x + y ∈ FS a (I ∪ J) := by
  obtain ⟨F, hF, rfl⟩ := hx
  obtain ⟨G, hG, rfl⟩ := hy
  have hd : Disjoint F G := by
    rw [← Finset.disjoint_coe]
    exact h.mono hF hG
  refine ⟨F ∪ G, ?_, Finset.sum_union hd⟩
  rw [Finset.coe_union]
  exact Set.union_subset_union hF hG

/-- The Burr–Erdős gap lemma: if each term is at most the sum of the earlier ones plus a
constant, the subset sums have bounded gaps. -/
lemma syndetic_of_delta {a : ℕ → ℕ} {B : Set ℕ} [DecidablePred (· ∈ B)] {Δ : ℕ}
    (hΔ : ∀ n ∈ B, a n ≤ (∑ m ∈ Finset.range n with m ∈ B, a m) + Δ)
    (hinf : B.Infinite) (hpos : ∀ n ∈ B, 0 < a n) : Syndetic' (FS a B) := by
  classical
  set T : ℕ → ℕ := fun N => ∑ m ∈ Finset.range N with m ∈ B, a m with hT
  have step : ∀ N, T (N + 1) = T N + if N ∈ B then a N else 0 := by
    intro N
    simp only [hT, Finset.sum_filter, Finset.sum_range_succ]
  have key : ∀ N t, t ≤ T N → ∃ x ∈ FS a (B ∩ Set.Iio N), t ≤ x ∧ x ≤ t + Δ := by
    intro N
    induction N with
    | zero =>
      intro t ht
      have : t = 0 := by simpa [hT] using ht
      exact ⟨0, ⟨∅, by simp, by simp⟩, by omega, by omega⟩
    | succ N ih =>
      intro t ht
      have mono : FS a (B ∩ Set.Iio N) ⊆ FS a (B ∩ Set.Iio (N + 1)) :=
        FS_mono a (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio (by omega)))
      by_cases htN : t ≤ T N
      · obtain ⟨x, hx, h⟩ := ih t htN
        exact ⟨x, mono hx, h⟩
      rw [step] at ht
      split_ifs at ht with hN
      swap
      · omega
      have hsum : ∀ x ∈ FS a (B ∩ Set.Iio N), x + a N ∈ FS a (B ∩ Set.Iio (N + 1)) := by
        intro x hx
        have h1 : a N ∈ FS a {N} := ⟨{N}, by simp, by simp⟩
        have h2 : Disjoint (B ∩ Set.Iio N) {N} := by simp
        refine FS_mono a ?_ (FS_add h2 hx h1)
        rintro m (⟨hm, hlt⟩ | hm)
        · exact ⟨hm, Set.mem_Iio.2 (lt_trans hlt (Nat.lt_succ_self N))⟩
        · rw [Set.mem_singleton_iff] at hm
          subst hm
          exact ⟨hN, by simp⟩
      have haN : a N ≤ T N + Δ := hΔ N hN
      by_cases hta : t < a N
      · refine ⟨0 + a N, hsum 0 ⟨∅, by simp, by simp⟩, by omega, by omega⟩
      · obtain ⟨x, hx, h1, h2⟩ := ih (t - a N) (by omega)
        exact ⟨x + a N, hsum x hx, by omega, by omega⟩
  have unbounded : ∀ n, ∃ N, n ≤ T N := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨m, hm, hNm⟩ := hinf.exists_gt N
      refine ⟨m + 1, ?_⟩
      have h1 : T N ≤ T m := by
        refine Finset.sum_le_sum_of_subset ?_
        exact Finset.filter_subset_filter _ (Finset.range_mono hNm.le)
      rw [step, ite_eq_left hm]
      have := hpos m hm
      omega
  refine ⟨Δ, fun n => ?_⟩
  obtain ⟨N, hN⟩ := unbounded n
  obtain ⟨x, hx, h⟩ := key N n hN
  exact ⟨x, FS_mono a Set.inter_subset_left hx, h⟩

lemma exists_rep (θ : UnitAddCircle) : ∃ x : ℝ, (x : UnitAddCircle) = θ ∧ |x| = ‖θ‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨x - round x, ?_, (UnitAddCircle.norm_eq).symm⟩
  rw [AddCircle.coe_sub]
  have : ((round x : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  rw [this, sub_zero]

lemma norm_coe_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hx)

lemma norm_coe_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

/-- A countability principle for sequences of bounded ratio (Eggleston). -/
lemma countable_tendsto_zero {b : ℕ → ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    (hb : ∀ n, (b (n + 1) : ℝ) ≤ lam * b n) (hpos : ∀ n, 0 < b n)
    (hunb : ∀ K, ∃ n, K ≤ b n) :
    {θ : UnitAddCircle | Tendsto (fun n => ‖b n • θ‖) atTop (𝓝 0)}.Countable := by
  set ε : ℝ := 1 / (16 * lam) with hε
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  have hε0 : 0 < ε := by positivity
  set E : ℕ → Set UnitAddCircle := fun N => {θ | ∀ n, N ≤ n → ‖b n • θ‖ ≤ ε} with hE
  have hcover : {θ : UnitAddCircle | Tendsto (fun n => ‖b n • θ‖) atTop (𝓝 0)} ⊆ ⋃ N, E N := by
    intro θ hθ
    have := Tendsto.eventually_le_const hε0 hθ
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    exact Set.mem_iUnion.2 ⟨N, hN⟩
  refine Set.Countable.mono hcover (Set.countable_iUnion fun N => ?_)
  choose rep hrep using fun θ : UnitAddCircle => exists_rep θ
  have hbN : (0 : ℝ) < b N := by exact_mod_cast hpos N
  set δ : ℝ := 1 / (8 * lam * b N) with hδ
  have hδ0 : 0 < δ := by positivity
  refine Set.MapsTo.countable_of_injOn (f := fun θ => ⌊rep θ / δ⌋) (t := Set.univ)
    (Set.mapsTo_univ _ _) (fun θ hθ φ hφ h => ?_) Set.countable_univ
  by_contra hne
  set ψ : ℝ := ‖θ - φ‖ with hψ
  have hψ0 : 0 < ψ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hψδ : ψ < δ := by
    have h1 : |rep θ / δ - rep φ / δ| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, abs_div, abs_of_pos hδ0, div_lt_one hδ0] at h1
    refine lt_of_le_of_lt ?_ h1
    have : θ - φ = ((rep θ - rep φ : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, (hrep θ).1, (hrep φ).1]
    rw [hψ, this]
    exact norm_coe_le_abs _
  set x : ℝ := rep (θ - φ) with hx
  have hxψ : |x| = ψ := (hrep _).2
  have hex : ∃ n, N ≤ n ∧ 1 / (4 * lam) ≤ b n * ψ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (4 * lam * ψ))
    obtain ⟨n, hn⟩ := hunb (max K (∑ i ∈ Finset.range N, b i + 1))
    refine ⟨n, ?_, ?_⟩
    · by_contra hlt
      have : b n ≤ ∑ i ∈ Finset.range N, b i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      omega
    · have h1 : (K : ℝ) ≤ b n := by exact_mod_cast le_trans (le_max_left _ _) hn
      have h2 : 1 / (4 * lam * ψ) ≤ b n := hK.le.trans h1
      rw [div_le_iff₀ (by positivity)] at h2 ⊢
      linarith
  classical
  set n := Nat.find hex with hn
  obtain ⟨hNn, hbig⟩ := Nat.find_spec hex
  rw [← hn] at hNn hbig
  have hsmallN : (b N : ℝ) * ψ < 1 / (4 * lam) := by
    have h1 : (b N : ℝ) * ψ < b N * δ := mul_lt_mul_of_pos_left hψδ hbN
    have h2 : (b N : ℝ) * δ = 1 / (8 * lam) := by
      rw [hδ]
      field_simp
    have h3 : 1 / (8 * lam) < 1 / (4 * lam) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hNn' : N < n := by
    rcases hNn.lt_or_eq with h | h
    · exact h
    · rw [← h] at hbig
      linarith
  have hprev : (b (n - 1) : ℝ) * ψ < 1 / (4 * lam) := by
    by_contra hc
    exact Nat.find_min hex (show n - 1 < Nat.find hex by omega) ⟨by omega, not_lt.1 hc⟩
  have hup : (b n : ℝ) * ψ < 1 / 4 := by
    have h1 := hb (n - 1)
    rw [show n - 1 + 1 = n by omega] at h1
    have h2 : (b n : ℝ) * ψ ≤ lam * b (n - 1) * ψ := mul_le_mul_of_nonneg_right h1 hψ0.le
    have h3 : lam * ((b (n - 1) : ℝ) * ψ) < lam * (1 / (4 * lam)) :=
      mul_lt_mul_of_pos_left hprev hlam0
    have h4 : lam * (1 / (4 * lam)) = 1 / 4 := by
      field_simp
    nlinarith
  have hnorm : ‖b n • (θ - φ)‖ = b n * ψ := by
    have h1 : b n • (θ - φ) = (((b n : ℝ) * x : ℝ) : UnitAddCircle) := by
      rw [← (hrep (θ - φ)).1, ← hx, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    have h2 : |(b n : ℝ) * x| = b n * ψ := by
      rw [abs_mul, hxψ, Nat.abs_cast]
    rw [h1, norm_coe_of_abs_le (by rw [h2]; linarith), h2]
  have htri : ‖b n • (θ - φ)‖ ≤ 2 * ε := by
    rw [smul_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith [hθ n hNn, hφ n hNn]
  have : 2 * ε < 1 / (4 * lam) := by
    have h1 : 2 * ε = 1 / (8 * lam) := by
      rw [hε]
      ring
    rw [h1]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- Countability of the spectrum along any index set with bounded gaps. -/
lemma countable_inSpec {a : ℕ → ℕ} {r : ℝ} (hr : 1 ≤ r)
    (ha : ∀ n, (a (n + 1) : ℝ) ≤ r * a n) (hmono : StrictMono a) (hpos : ∀ n, 0 < a n)
    {I : Set ℕ} {G : ℕ} (hG : ∀ n, ∃ m ∈ I, n ≤ m ∧ m < n + G) {q : ℕ} (hq : q ≠ 0) :
    {θ | InSpec q a I θ}.Countable := by
  have hG0 : 0 < G := by
    obtain ⟨m, _, h1, h2⟩ := hG 0
    omega
  choose e he h1 h2 using fun k => hG (G * k)
  have hstep : ∀ n d, (a (n + d) : ℝ) ≤ r ^ d * a n := by
    intro n d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, pow_succ']
      refine (ha (n + d)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by linarith)
  have hele : ∀ k, e k ≤ e (k + 1) ∧ e (k + 1) ≤ e k + 2 * G := by
    intro k
    have := h1 k
    have := h2 k
    have := h1 (k + 1)
    have := h2 (k + 1)
    have : G * (k + 1) = G * k + G := by ring
    omega
  have hek : ∀ k, k ≤ e k := fun k =>
    (Nat.le_mul_of_pos_left k hG0).trans (h1 k)
  have hetop : Tendsto e atTop atTop := tendsto_atTop_mono hek tendsto_id
  refine (countable_tendsto_zero (b := a ∘ e) (lam := r ^ (2 * G)) (one_le_pow₀ hr)
    (fun k => ?_) (fun k => hpos _) (fun K => ?_)).mono fun θ hθ => ?_
  · have h3 := (hele k).1
    have h4 := (hele k).2
    have := hstep (e k) (e (k + 1) - e k)
    rw [Nat.add_sub_cancel' h3] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_right₀ hr (by omega)
  · exact ⟨K, (hek K).trans hmono.le_apply⟩
  · have h3 := (Summable.tendsto_atTop_zero hθ).comp hetop
    have h4 : Tendsto (fun k => ‖a (e k) • θ‖ ^ q) atTop (𝓝 0) := by
      refine h3.congr fun k => ?_
      simp [Set.indicator_of_mem (he k)]
    have h5 := h4.rpow_const (p := (q : ℝ)⁻¹) (Or.inr (by positivity))
    have h6 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    rw [Real.zero_rpow (inv_ne_zero h6)] at h5
    refine h5.congr fun k => ?_
    exact Real.pow_rpow_inv_natCast (norm_nonneg _) hq

lemma not_summable_of_blocks {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {s : Set ℕ} (hs : s.Infinite)
    {lo hi : ℕ → ℕ} (hlo : ∀ k, k ≤ lo k) (hsum : ∀ k ∈ s, 1 ≤ ∑ n ∈ Finset.Ico (lo k) (hi k), g n) :
    ¬ Summable g := by
  intro h
  have h1 := h.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h1.cauchySeq 1 one_pos
  obtain ⟨k, hk, hkN⟩ := hs.exists_gt N
  have h2 := hsum k hk
  have h3 : N ≤ lo k := le_trans hkN.le (hlo k)
  have h4 : lo k ≤ hi k := by
    by_contra hc
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at h2
    linarith
  have h5 := hN (hi k) (h3.trans h4)
  rw [Real.dist_eq, abs_lt] at h5
  have h6 := Finset.sum_range_add_sum_Ico g h4
  have h7 : ∑ n ∈ Finset.range N, g n ≤ ∑ n ∈ Finset.range (lo k), g n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h3) fun _ _ _ => hg _
  linarith [h5.2]

/-- Fan's Lemma 3.2: from bounded finite sets one can keep a single element each while
preserving countably many divergences. -/
lemma exists_selection {β : Type*} {J : Set β} (hJ : J.Countable) (X : ℕ → Finset ℕ) {K : ℕ}
    (hK : ∀ k, (X k).card ≤ K) (f : β → ℕ → ℝ) (hf : ∀ j n, 0 ≤ f j n)
    (hdiv : ∀ j ∈ J, ¬ Summable fun k => ∑ x ∈ X k, f j x) :
    ∃ E : ℕ → Finset ℕ, (∀ k, E k ⊆ X k) ∧ (∀ k, (E k).card ≤ 1) ∧
      ∀ j ∈ J, ¬ Summable fun k => ∑ x ∈ E k, f j x := by
  classical
  rcases J.eq_empty_or_nonempty with hJ0 | hJne
  · exact ⟨fun _ => ∅, fun _ => by simp, fun _ => by simp, by simp [hJ0]⟩
  obtain ⟨enum, henum⟩ := hJ.exists_eq_range hJne
  set j : ℕ → β := fun s => enum s.unpair.1 with hj
  have hjJ : ∀ s, j s ∈ J := fun s => henum ▸ ⟨_, rfl⟩
  have hnext : ∀ s lo, ∃ hi, lo < hi ∧ (K : ℝ) ≤ ∑ k ∈ Finset.Ico lo hi, ∑ x ∈ X k, f (j s) x := by
    intro s lo
    have hnn : ∀ k, 0 ≤ ∑ x ∈ X k, f (j s) x := fun k => Finset.sum_nonneg fun _ _ => hf _ _
    have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 (hdiv _ (hjJ s))
    obtain ⟨hi, hhi, h2⟩ := ((h1.eventually_ge_atTop
      (K + ∑ k ∈ Finset.range lo, ∑ x ∈ X k, f (j s) x)).and (eventually_gt_atTop lo)).exists
    refine ⟨hi, h2, ?_⟩
    have h3 := Finset.sum_range_add_sum_Ico (fun k => ∑ x ∈ X k, f (j s) x) h2.le
    linarith
  choose nxt hnxt1 hnxt2 using hnext
  let lo : ℕ → ℕ := fun s => Nat.rec 0 (fun s l => nxt s l) s
  have hlosucc : ∀ s, lo (s + 1) = nxt s (lo s) := fun s => rfl
  have hlomono : StrictMono lo := strictMono_nat_of_lt_succ fun s => hnxt1 _ _
  have hex : ∀ k, ∃ s, k < lo (s + 1) := fun k =>
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) hlomono.le_apply⟩
  set blk : ℕ → ℕ := fun k => Nat.find (hex k) with hblk
  have hblk_eq : ∀ s k, k ∈ Finset.Ico (lo s) (lo (s + 1)) → blk k = s := by
    intro s k hk
    rw [Finset.mem_Ico] at hk
    simp only [hblk, Nat.find_eq_iff]
    refine ⟨hk.2, fun t ht => not_lt.2 ?_⟩
    exact le_trans (hlomono.monotone (by omega : t + 1 ≤ s)) hk.1
  have hsel : ∀ k, ∃ E : Finset ℕ, E ⊆ X k ∧ E.card ≤ 1 ∧
      ∑ x ∈ X k, f (j (blk k)) x ≤ K * ∑ x ∈ E, f (j (blk k)) x := by
    intro k
    rcases (X k).eq_empty_or_nonempty with h | h
    · exact ⟨∅, by simp, by simp, by simp [h]⟩
    obtain ⟨x, hx, hmax⟩ := (X k).exists_max_image (f (j (blk k))) h
    refine ⟨{x}, by simpa using hx, by simp, ?_⟩
    rw [Finset.sum_singleton]
    have h1 := Finset.sum_le_card_nsmul (X k) (f (j (blk k))) (f (j (blk k)) x) hmax
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK k) (hf _ _))
  choose E hE1 hE2 hE3 using hsel
  refine ⟨E, hE1, hE2, fun θ hθ => ?_⟩
  rw [henum] at hθ
  obtain ⟨i, rfl⟩ := hθ
  by_cases hK0 : K = 0
  · have : ∀ k, X k = ∅ := fun k => Finset.card_eq_zero.1 (by have := hK k; omega)
    exact absurd (by simp [this]) (hdiv (enum i) (henum ▸ ⟨i, rfl⟩))
  refine not_summable_of_blocks (fun k => Finset.sum_nonneg fun _ _ => hf _ _)
    (s := Set.range (Nat.pair i)) (Set.infinite_range_of_injective fun a b h => ?_)
    (lo := lo) (hi := fun s => lo (s + 1)) (fun k => hlomono.le_apply) ?_
  · exact (Nat.pair_eq_pair.1 h).2
  rintro s ⟨t, rfl⟩
  set s := Nat.pair i t with hs
  have hjs : j s = enum i := by simp [hj, hs]
  have h1 : (K : ℝ) ≤ ∑ k ∈ Finset.Ico (lo s) (lo (s + 1)), ∑ x ∈ X k, f (j s) x :=
    hnxt2 s (lo s)
  have h2 : ∑ k ∈ Finset.Ico (lo s) (lo (s + 1)), ∑ x ∈ X k, f (j s) x
      ≤ K * ∑ k ∈ Finset.Ico (lo s) (lo (s + 1)), ∑ x ∈ E k, f (enum i) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hE3 k
    rw [hblk_eq s k hk] at this
    rwa [← hjs]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK0
  nlinarith

open Complex in
lemma norm_one_add_pow (θ : UnitAddCircle) (m : ℕ) :
    ‖(1 + (AddCircle.toCircle θ : ℂ) ^ m) / 2‖ ≤ Real.exp (-2 * ‖m • θ‖ ^ 2) := by
  obtain ⟨x, hx, hxn⟩ := exists_rep (m • θ)
  have h1 : (AddCircle.toCircle θ : ℂ) ^ m = Complex.exp ((2 * Real.pi * x : ℝ) * I) := by
    have h2 : (AddCircle.toCircle θ : ℂ) ^ m = (AddCircle.toCircle (m • θ) : ℂ) := by
      rw [AddCircle.toCircle_nsmul]
      simp
    rw [h2, ← hx, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 2
    push_cast
    ring
  rw [← hxn, sq_abs]
  have hx2 : |x| ≤ 1 / 2 := by
    rw [hxn]
    simpa using AddCircle.norm_le_half_period 1 (x := m • θ) one_ne_zero
  have hsin : (2 * |x|) ≤ |Real.sin (Real.pi * x)| := by
    have hpi := Real.pi_pos
    have h2 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith
    have h3 := Real.mul_le_sin (x := Real.pi * |x|) (by positivity) h2
    have h4 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
      field_simp
    rw [h4] at h3
    refine h3.trans (le_trans ?_ (le_refl _))
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      exact le_abs_self _
    · rw [h, mul_neg, Real.sin_neg]
      exact neg_le_abs _
  have hsq : ‖(1 + Complex.exp ((2 * Real.pi * x : ℝ) * I)) / 2‖ ^ 2
      = 1 - Real.sin (Real.pi * x) ^ 2 := by
    rw [Complex.sq_norm, Complex.exp_mul_I, Complex.normSq_apply]
    have hc := Real.cos_two_mul (Real.pi * x)
    have hs := Real.sin_two_mul (Real.pi * x)
    have h5 := Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    rw [hc, hs]
    linear_combination (Real.cos (Real.pi * x) ^ 2 + 1) * h5
  have h6 : ‖(1 + Complex.exp ((2 * Real.pi * x : ℝ) * I)) / 2‖ ^ 2
      ≤ Real.exp (-2 * x ^ 2) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have h7 : (2 * |x|) ^ 2 ≤ |Real.sin (Real.pi * x)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    rw [sq_abs, mul_pow, sq_abs] at h7
    have h8 := Real.add_one_le_exp ((2 : ℕ) * (-2 * x ^ 2))
    push_cast at h8 ⊢
    linarith
  rw [h1]
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le h6

/-- Along a set on which `‖a n θ‖ → 0` but is not summable, finite sums approximate `1/2`. -/
lemma exists_near_half {a : ℕ → ℕ} {C : Set ℕ} {θ : UnitAddCircle}
    (h2 : InSpec 2 a C θ) (h1 : ¬ InSpec 1 a C θ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (K : ℕ) :
    ∃ F : Finset ℕ, ↑F ⊆ C ∧ (∀ n ∈ F, K ≤ n) ∧ F.Nonempty ∧
      ‖(∑ n ∈ F, a n) • θ - ((1 / 2 : ℝ) : UnitAddCircle)‖ ≤ ε := by
  classical
  choose x hx hxn using fun n => exists_rep (a n • θ)
  have h3 : ∀ᶠ n in atTop, n ∈ C → ‖a n • θ‖ < ε := by
    have h4 := (Summable.tendsto_atTop_zero h2).eventually_lt_const (pow_pos hε 2)
    refine h4.mono fun n hn hnC => ?_
    rw [Set.indicator_of_mem hnC] at hn
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3
  set K' := max N K with hK'
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ¬ Summable (C.indicator fun n => max (σ * x n) 0) := by
    by_contra hc
    push Not at hc
    refine h1 (((hc 1 (Or.inl rfl)).add (hc (-1) (Or.inr rfl))).congr fun n => ?_)
    by_cases hn : n ∈ C
    · simp only [Set.indicator_of_mem hn, pow_one]
      rw [← hxn, one_mul, neg_one_mul]
      rcases le_total 0 (x n) with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
    · simp [Set.indicator_of_notMem hn]
  obtain ⟨σ, hσ, hdiv⟩ := hsign
  set g : ℕ → ℝ := C.indicator fun n => max (σ * x n) 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => Set.indicator_nonneg (fun _ _ => le_max_right _ _) n
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg hg0).1 hdiv
  set P : ℕ → ℝ := fun m => ∑ n ∈ Finset.Ico K' m, g n with hP
  have hex : ∃ m, 1 / 2 ≤ P m := by
    obtain ⟨m, hm, hm2⟩ := ((hsum.eventually_ge_atTop (1 / 2 + ∑ n ∈ Finset.range K', g n)).and
      (eventually_ge_atTop K')).exists
    refine ⟨m, ?_⟩
    have := Finset.sum_range_add_sum_Ico g hm2
    simp only [hP]
    linarith
  set m := Nat.find hex with hm
  have hmP : 1 / 2 ≤ P m := Nat.find_spec hex
  have hKm : K' < m := by
    by_contra hc
    simp only [hP] at hmP
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at hmP
    linarith
  have hprev : P (m - 1) < 1 / 2 := by
    have := Nat.find_min hex (show m - 1 < Nat.find hex by omega)
    exact not_le.1 this
  have hstep : P m = P (m - 1) + g (m - 1) := by
    simp only [hP]
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Finset.sum_Ico_succ_top (by omega)]
  have hgε : g (m - 1) ≤ ε := by
    by_cases hC : m - 1 ∈ C
    · simp only [hg, Set.indicator_of_mem hC]
      refine max_le ?_ hε.le
      have h5 := hN (m - 1) (by omega) hC
      rw [← hxn] at h5
      refine le_trans (le_abs_self _) ?_
      rcases hσ with h | h <;> simp [h] <;> exact h5.le
    · simp only [hg, Set.indicator_of_notMem hC]
      exact hε.le
  set F : Finset ℕ := (Finset.Ico K' m).filter (fun n => n ∈ C ∧ 0 < σ * x n) with hF
  have hFsum : ∑ n ∈ F, σ * x n = P m := by
    rw [hF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hC : n ∈ C
    · simp only [hg, Set.indicator_of_mem hC, hC, true_and]
      split_ifs with h
      · exact (max_eq_left h.le).symm
      · exact (max_eq_right (not_lt.1 h)).symm
    · simp [hg, hC]
  refine ⟨F, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
  · simp only [hF, Finset.coe_filter] at hn
    exact hn.2.1
  · simp only [hF, Finset.mem_filter, Finset.mem_Ico] at hn
    omega
  · rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hFsum
    linarith
  · have h5 : (∑ n ∈ F, a n) • θ = ((∑ n ∈ F, x n : ℝ) : UnitAddCircle) := by
      rw [Finset.sum_smul]
      rw [← QuotientAddGroup.mk'_apply, map_sum]
      exact Finset.sum_congr rfl fun n _ => (hx n).symm
    have h6 : ((1 / 2 : ℝ) : UnitAddCircle) = ((σ * (1 / 2) : ℝ) : UnitAddCircle) := by
      rcases hσ with h | h
      · rw [h, one_mul]
      · rw [h, neg_one_mul]
        have h9 := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))
        rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] at h9
        exact h9
    rw [h5, h6, ← AddCircle.coe_sub]
    refine (norm_coe_le_abs _).trans ?_
    have h7 : (∑ n ∈ F, x n) - σ * (1 / 2) = σ * (P m - 1 / 2) := by
      rw [← hFsum, ← Finset.mul_sum]
      rcases hσ with h | h <;> rw [h] <;> ring
    have h8 : |σ| = 1 := by
      rcases hσ with h | h <;> simp [h]
    rw [h7, abs_mul, h8, one_mul, abs_of_nonneg (by linarith)]
    linarith

lemma sum_powerset_pow (𝒦 : Finset (Finset ℕ)) (s : Finset ℕ → ℕ) (z : ℂ) :
    ((𝒦.powerset.card : ℂ))⁻¹ * ∑ w ∈ 𝒦.powerset, z ^ (∑ K ∈ w, s K)
      = ∏ K ∈ 𝒦, (1 + z ^ (s K)) / 2 := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add, Finset.card_powerset,
    div_eq_inv_mul]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun w _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm

/-- **Three-part completeness criterion** (Fan, Theorem 2.2, countable case). -/
theorem complete_of_three {a : ℕ → ℕ} {B₁ B₂ C : Set ℕ} (h12 : Disjoint B₁ B₂)
    (h1C : Disjoint B₁ C) (h2C : Disjoint B₂ C) (hB₁ : Syndetic' (FS a B₁))
    (hB₂ : Syndetic' (FS a B₂)) (hC1 : ∀ θ, InSpec 1 a C θ → θ = 0)
    (hC2 : {θ | InSpec 2 a C θ}.Countable) : IsComplete' (FS a (B₁ ∪ B₂ ∪ C)) := by
  classical
  have hCinf : ∀ K, ∃ n ∈ C, K ≤ n := by
    intro K
    by_contra h
    push Not at h
    have hhalf : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      refine hC1 _ (summable_of_ne_finset_zero (s := Finset.range K) fun n hn => ?_)
      rw [Finset.mem_range] at hn
      exact Set.indicator_of_notMem (fun hC => hn (h n hC)) _
    have h2 := congrArg norm hhalf
    rw [norm_coe_of_abs_le (by norm_num), norm_zero] at h2
    norm_num at h2
  -- enumerate the nonzero part of the square spectrum
  have hcount : ({θ | InSpec 2 a C θ} \ {0}).Countable := hC2.mono Set.sdiff_subset
  have hblocks : ∀ (θ : ℕ → UnitAddCircle), (∀ i, InSpec 2 a C (θ i) ∧ ¬ InSpec 1 a C (θ i)) →
      ∀ (r : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 → ∀ J : ℕ, ∃ 𝒦 : Finset (Finset ℕ),
        (∀ K ∈ 𝒦, ↑K ⊆ C) ∧ (∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ≠ L → Disjoint K L) ∧
        (∀ n ∈ C, n < r → {n} ∈ 𝒦) ∧
        (∀ i < J, ∃ K ∈ 𝒦, ‖(∑ n ∈ K, a n) • θ i - ((1 / 2 : ℝ) : UnitAddCircle)‖ ≤ ε) := by
    intro θ hθ r ε hε hε2 J
    have : ∃ 𝒦 : Finset (Finset ℕ), ∃ M : ℕ,
        (∀ K ∈ 𝒦, ↑K ⊆ C) ∧ (∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ≠ L → Disjoint K L) ∧
        (∀ n ∈ C, n < r → {n} ∈ 𝒦) ∧ (∀ K ∈ 𝒦, ∀ n ∈ K, n < M) ∧
        (∀ i < J, ∃ K ∈ 𝒦, ‖(∑ n ∈ K, a n) • θ i - ((1 / 2 : ℝ) : UnitAddCircle)‖ ≤ ε) := by
      induction J with
      | zero =>
        refine ⟨((Finset.range r).filter (· ∈ C)).image (fun n => {n}), r, ?_, ?_, ?_, ?_,
          fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        · intro K hK
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hK
          simpa using (Finset.mem_filter.1 hn).2
        · intro K hK L hL hne
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hK
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hL
          simpa [eq_comm] using hne
        · intro n hn hr
          exact Finset.mem_image.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hn⟩, rfl⟩
        · intro K hK n hn
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hK
          rw [Finset.mem_singleton] at hn
          subst hn
          exact Finset.mem_range.1 (Finset.mem_filter.1 hm).1
      | succ J ih =>
        obtain ⟨𝒦, M, h1, h2, h3, h4, h5⟩ := ih
        obtain ⟨F, hFC, hFM, _, hF⟩ :=
          exists_near_half (hθ J).1 (hθ J).2 hε hε2 M
        refine ⟨insert F 𝒦, max M (F.sup id + 1), ?_, ?_, ?_, ?_, ?_⟩
        · intro K hK
          rcases Finset.mem_insert.1 hK with hK' | hK'
          · rw [hK']
            exact hFC
          · exact h1 K hK'
        · have hd : ∀ K ∈ 𝒦, Disjoint F K := fun K hK =>
            Finset.disjoint_left.2 fun n hn hnK => absurd (h4 K hK n hnK) (not_lt.2 (hFM n hn))
          intro K hK L hL hne
          rcases Finset.mem_insert.1 hK with hK' | hK' <;>
            rcases Finset.mem_insert.1 hL with hL' | hL'
          · exact absurd (hK'.trans hL'.symm) hne
          · rw [hK']
            exact hd L hL'
          · rw [hL']
            exact (hd K hK').symm
          · exact h2 K hK' L hL' hne
        · exact fun n hn hr => Finset.mem_insert_of_mem (h3 n hn hr)
        · intro K hK n hn
          rcases Finset.mem_insert.1 hK with hK' | hK'
          · rw [hK'] at hn
            exact lt_max_of_lt_right (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
          · exact lt_max_of_lt_left (h4 K hK' n hn)
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · obtain ⟨K, hK, h⟩ := h5 i hi
            exact ⟨K, Finset.mem_insert_of_mem hK, h⟩
          · exact ⟨F, Finset.mem_insert_self _ _, hF⟩
    obtain ⟨𝒦, -, h1, h2, h3, -, h5⟩ := this
    exact ⟨𝒦, h1, h2, h3, h5⟩
  -- a uniform description, whether or not the spectrum has a nonzero element
  have hfam : ∃ 𝒦 : ℕ → Finset (Finset ℕ),
      (∀ r, ∀ K ∈ 𝒦 r, ↑K ⊆ C) ∧ (∀ r, ∀ K ∈ 𝒦 r, ∀ L ∈ 𝒦 r, K ≠ L → Disjoint K L) ∧
      (∀ r, ∀ n ∈ C, n < r → {n} ∈ 𝒦 r) ∧
      ∀ θ, InSpec 2 a C θ → θ ≠ 0 → ∀ᶠ r in atTop, ∃ K ∈ 𝒦 r,
        ‖(∑ n ∈ K, a n) • θ - ((1 / 2 : ℝ) : UnitAddCircle)‖ ≤ 1 / (r + 3) := by
    rcases ({θ | InSpec 2 a C θ} \ {0}).eq_empty_or_nonempty with h0 | hne
    · refine ⟨fun r => ((Finset.range r).filter (· ∈ C)).image (fun n => {n}), ?_, ?_, ?_, ?_⟩
      · intro r K hK
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hK
        simpa using (Finset.mem_filter.1 hn).2
      · intro r K hK L hL hne
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hL
        simpa [eq_comm] using hne
      · intro r n hn hr
        exact Finset.mem_image.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hn⟩, rfl⟩
      · intro θ hθ hθ0
        have : θ ∈ ({θ | InSpec 2 a C θ} \ {0}) := ⟨hθ, hθ0⟩
        rw [h0] at this
        exact absurd this (Set.notMem_empty _)
    obtain ⟨enum, henum⟩ := hcount.exists_eq_range hne
    have hen : ∀ i, InSpec 2 a C (enum i) ∧ ¬ InSpec 1 a C (enum i) := by
      intro i
      have : enum i ∈ ({θ | InSpec 2 a C θ} \ {0}) := henum ▸ ⟨i, rfl⟩
      exact ⟨this.1, fun h => this.2 (hC1 _ h)⟩
    have hε : ∀ r : ℕ, (0 : ℝ) < 1 / (r + 3) ∧ (1 : ℝ) / (r + 3) < 1 / 2 := by
      intro r
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩
    choose 𝒦 h1 h2 h3 h4 using fun r => hblocks enum hen r _ (hε r).1 (hε r).2 r
    refine ⟨𝒦, h1, h2, h3, fun θ hθ hθ0 => ?_⟩
    have : θ ∈ Set.range enum := henum ▸ ⟨hθ, hθ0⟩
    obtain ⟨i, rfl⟩ := this
    filter_upwards [eventually_gt_atTop i] with r hr
    exact h4 r i hr
  obtain ⟨𝒦, h1, h2, h3, h4⟩ := hfam
  -- the Fourier transforms of the uniform averages tend to zero
  have hart : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → Tendsto (fun r => (((𝒦 r).powerset.card : ℂ))⁻¹ *
      ∑ w ∈ (𝒦 r).powerset, z ^ (∑ K ∈ w, ∑ n ∈ K, a n)) atTop (𝓝 0) := by
    intro z hz hz1
    obtain ⟨θ, hθ⟩ : ∃ θ : UnitAddCircle, (AddCircle.toCircle θ : ℂ) = z := by
      let c : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
      refine ⟨(AddCircle.homeomorphCircle one_ne_zero).symm c, ?_⟩
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      simp at hθ
      exact hz1 hθ.symm
    simp_rw [sum_powerset_pow (z := z), ← hθ]
    have hfac : ∀ r, ∀ K ∈ 𝒦 r,
        ‖(1 + (AddCircle.toCircle θ : ℂ) ^ (∑ n ∈ K, a n)) / 2‖ ≤ 1 := by
      intro r K _
      refine (norm_one_add_pow θ _).trans ?_
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg ‖(∑ n ∈ K, a n) • θ‖]
    have hsub : ∀ r, ∀ T ⊆ 𝒦 r,
        ‖∏ K ∈ 𝒦 r, (1 + (AddCircle.toCircle θ : ℂ) ^ (∑ n ∈ K, a n)) / 2‖
          ≤ ∏ K ∈ T, ‖(1 + (AddCircle.toCircle θ : ℂ) ^ (∑ n ∈ K, a n)) / 2‖ := by
      intro r T hT
      rw [norm_prod, ← Finset.prod_sdiff hT]
      refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun K hK => hfac r K (Finset.mem_sdiff.1 hK).1
    by_cases hspec : InSpec 2 a C θ
    · have h5 : Tendsto (fun r : ℕ => Real.pi * (1 / ((r : ℝ) + 3))) atTop (𝓝 0) := by
        have h6 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
        have h7 : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 3)) atTop (𝓝 0) := by
          refine h6.congr fun r => ?_
          simp only [Function.comp]
          push_cast
          ring
        simpa using h7.const_mul Real.pi
      refine squeeze_zero_norm' ?_ h5
      filter_upwards [h4 θ hspec hθ0] with r ⟨K, hK, hKθ⟩
      refine (hsub r {K} (by simpa using hK)).trans ?_
      rw [Finset.prod_singleton]
      set m := ∑ n ∈ K, a n
      have h8 : (AddCircle.toCircle θ : ℂ) ^ m = (AddCircle.toCircle (m • θ) : ℂ) := by
        rw [AddCircle.toCircle_nsmul]
        simp
      obtain ⟨y, hy, hyn⟩ := exists_rep (m • θ - ((1 / 2 : ℝ) : UnitAddCircle))
      have h9 : m • θ = ((y + 1 / 2 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_add, hy, sub_add_cancel]
      have h10 : (AddCircle.toCircle (m • θ) : ℂ)
          = -Complex.exp (Complex.I * (2 * Real.pi * y : ℝ)) := by
        rw [h9, AddCircle.toCircle_apply_mk, Circle.coe_exp]
        have : ((2 * Real.pi / 1 * (y + 1 / 2) : ℝ) : ℂ) * Complex.I
            = Complex.I * (2 * Real.pi * y : ℝ) + Real.pi * Complex.I := by
          push_cast
          ring
        rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [h8, h10, norm_div, Complex.norm_two, ← sub_eq_add_neg, norm_sub_rev]
      have h11 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * y)
      have h12 : ‖2 * Real.pi * y‖ = 2 * Real.pi * |y| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [h12, hyn] at h11
      have h13 := mul_le_mul_of_nonneg_left hKθ Real.pi_pos.le
      linarith
    · have hg0 : ∀ n, 0 ≤ C.indicator (fun n => ‖a n • θ‖ ^ 2) n := fun n =>
        Set.indicator_nonneg (fun _ _ => by positivity) n
      have h5 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hg0).1 hspec
      have h6 : Tendsto (fun r => Real.exp (-2 *
          ∑ n ∈ Finset.range r, C.indicator (fun n => ‖a n • θ‖ ^ 2) n)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (h5.const_mul_atTop_of_neg (by norm_num))
      refine squeeze_zero_norm (fun r => ?_) h6
      set S := (Finset.range r).filter (· ∈ C) with hS
      have hT : S.image (fun n => ({n} : Finset ℕ)) ⊆ 𝒦 r := by
        intro K hK
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hK
        rw [hS, Finset.mem_filter, Finset.mem_range] at hn
        exact h3 r n hn.2 hn.1
      refine (hsub r _ hT).trans ?_
      rw [Finset.prod_image (fun _ _ _ _ h => Finset.singleton_inj.1 h), Finset.mul_sum]
      have h7 : ∑ n ∈ Finset.range r, -2 * C.indicator (fun n => ‖a n • θ‖ ^ 2) n
          = ∑ n ∈ S, -2 * ‖a n • θ‖ ^ 2 := by
        rw [hS, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h : n ∈ C <;> simp [h]
      rw [h7, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n _ => ?_
      simpa using norm_one_add_pow θ (a n)
  obtain ⟨g, hg⟩ := hB₂
  obtain ⟨g₁, hg₁⟩ := hB₁
  obtain ⟨n, hn⟩ := thick_add (X := FS a B₁) (Y := FS a C) hg₁
    (I := fun r => (𝒦 r).powerset) (y := fun _ w => ∑ K ∈ w, ∑ n ∈ K, a n)
    (fun r => ⟨∅, Finset.empty_mem_powerset _⟩)
    (fun r w hw => by
      rw [Finset.mem_powerset] at hw
      refine ⟨w.biUnion id, fun m hm => ?_, ?_⟩
      · obtain ⟨K, hK, hmK⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hm)
        exact h1 r K (hw hK) hmK
      · exact Finset.sum_biUnion fun K hK L hL hne => h2 r K (hw hK) L (hw hL) hne)
    hart g
  refine eventually_atTop.2 ⟨n + g, fun m hm => ?_⟩
  obtain ⟨z, hz, hz1, hz2⟩ := hg (m - n - g)
  obtain ⟨x, hx, t, ht, hxt⟩ := hn (m - z - n) (by omega)
  have h5 := FS_add (h12.union_right h1C) hx (FS_add h2C hz ht)
  have h6 : m = x + (z + t) := by omega
  rw [h6, Set.union_assoc]
  exact h5

end Erdos349
