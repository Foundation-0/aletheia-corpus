import Conjectures.Erdos349Completeness.Partition

/-!
# From a torsion spectrum to completeness

A sequence whose spectrum is `M`-torsion has ultimately periodic subset sums modulo `M`.
This also gives the spectral criterion for strong completeness below the plastic constant.
-/

open Filter Topology

namespace Erdos349

/-- From some index on, `a` is positive, strictly increasing, with ratios at most `r`, where
`r > 1` lies below the plastic constant. -/
def PlasticTail (a : ℕ → ℕ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ r ^ 3 < r + 1 ∧ ∃ N, ∀ n, N ≤ n →
    0 < a n ∧ a n < a (n + 1) ∧ (a (n + 1) : ℝ) ≤ r * a n

lemma tail_props {a : ℕ → ℕ} {r : ℝ} {N : ℕ}
    (h : ∀ n, N ≤ n → 0 < a n ∧ a n < a (n + 1) ∧ (a (n + 1) : ℝ) ≤ r * a n)
    {N' : ℕ} (hN' : N ≤ N') :
    StrictMono (fun n => a (n + N')) ∧ (∀ n, 0 < a (n + N')) ∧
      ∀ n, (a (n + 1 + N') : ℝ) ≤ r * a (n + N') := by
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_, fun n => (h _ (by omega)).1, fun n => ?_⟩
  · have := (h (n + N') (by omega)).2.1
    rwa [show n + N' + 1 = n + 1 + N' by omega] at this
  · have := (h (n + N') (by omega)).2.2
    rwa [show n + N' + 1 = n + 1 + N' by omega] at this

lemma inSpec_univ_iff_tail (q : ℕ) (a : ℕ → ℕ) (N : ℕ) (θ : UnitAddCircle) :
    InSpec q a Set.univ θ ↔ InSpec q (fun n => a (n + N)) Set.univ θ := by
  unfold InSpec
  rw [Set.indicator_univ, Set.indicator_univ]
  exact (summable_nat_add_iff (f := fun n => ‖a n • θ‖ ^ q) N).symm

/-- Sums of a tail are sums of the original terms with indices beyond `N`. -/
lemma FS_tail (a : ℕ → ℕ) (N : ℕ) : FS (fun n => a (n + N)) Set.univ ⊆ FS a (Set.Ici N) := by
  rintro m ⟨F, -, rfl⟩
  refine ⟨F.map (addRightEmbedding N), fun x hx => ?_, by simp⟩
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
  exact Set.mem_Ici.2 (Nat.le_add_left _ _)

/-- Every far enough tail represents all large multiples of a divisor `h` of `M`, and `h`
divides all late terms. -/
lemma exists_period {a : ℕ → ℕ} (ha : PlasticTail a) {M : ℕ} (hM : 0 < M)
    (hspec : ∀ θ, InSpec 1 a Set.univ θ → M • θ = 0) :
    ∃ h, h ∣ M ∧ ∃ N, ∀ N', N ≤ N' →
      ∀ᶠ m : ℕ in atTop, h ∣ m → m ∈ FS a (Set.Ici N') := by
  classical
  obtain ⟨r, hr, hr3, N, hN⟩ := ha
  have hex : ∃ h, 0 < h ∧ ∀ θ, InSpec 1 a Set.univ θ → h • θ = 0 := ⟨M, hM, hspec⟩
  set h := Nat.find hex with hh
  obtain ⟨h0, hkill⟩ := Nat.find_spec hex
  rw [← hh] at h0 hkill
  have hgcd : ∀ k : ℕ, (∀ θ, InSpec 1 a Set.univ θ → k • θ = 0) → h ∣ k := by
    intro k hk
    have hg : 0 < Nat.gcd k h := Nat.gcd_pos_of_pos_right _ h0
    have hgk : ∀ θ, InSpec 1 a Set.univ θ → Nat.gcd k h • θ = 0 := by
      intro θ hθ
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero (hk θ hθ))
        (addOrderOf_dvd_of_nsmul_eq_zero (hkill θ hθ))
    have h1 : h ≤ Nat.gcd k h := Nat.find_min' hex ⟨hg, hgk⟩
    have h2 : Nat.gcd k h ≤ h := Nat.le_of_dvd h0 (Nat.gcd_dvd_right _ _)
    have h3 : Nat.gcd k h = h := le_antisymm h2 h1
    exact h3 ▸ Nat.gcd_dvd_left k h
  refine ⟨h, hgcd M hspec, ?_⟩
  -- the spectrum is finite, so late terms annihilate it
  have hfin : {θ | InSpec 1 a Set.univ θ}.Finite := by
    refine Set.Finite.subset (AddCircle.finite_torsion (p := (1 : ℝ)) h0) fun θ hθ => ?_
    exact hkill θ hθ
  have hlate : ∀ᶠ n in atTop, ∀ θ ∈ {θ | InSpec 1 a Set.univ θ}, a n • θ = 0 := by
    rw [eventually_all_finite hfin]
    intro θ hθ
    have h1 : Tendsto (fun n => ‖a n • θ‖) atTop (𝓝 0) := by
      have := Summable.tendsto_atTop_zero (f := Set.univ.indicator fun n => ‖a n • θ‖ ^ 1) hθ
      simpa using this
    have h2 : 0 < (1 : ℝ) / h := by
      have : (0 : ℝ) < h := by exact_mod_cast h0
      positivity
    refine (h1.eventually_lt_const h2).mono fun n hn => ?_
    by_contra hne
    have htor : h • (a n • θ) = 0 := by
      rw [smul_comm, hkill θ hθ, smul_zero]
    have hfo : IsOfFinAddOrder (a n • θ) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨h, h0, htor⟩
    have hord : addOrderOf (a n • θ) ≤ h := addOrderOf_le_of_nsmul_eq_zero h0 htor
    have h3 := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder (p := (1 : ℝ)) hfo hne
    rw [nsmul_eq_mul] at h3
    have h4 : (addOrderOf (a n • θ) : ℝ) ≤ h := by exact_mod_cast hord
    have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    rw [lt_div_iff₀ (by exact_mod_cast h0)] at hn
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlate.and (eventually_ge_atTop N))
  refine ⟨N₁, fun N' hN' => ?_⟩
  have hNN' : N ≤ N' := (hN₁ N' hN').2
  obtain ⟨hmono, hpos, hratio⟩ := tail_props hN hNN'
  have hdvd : ∀ n, h ∣ a (n + N') := fun n =>
    hgcd _ fun θ hθ => (hN₁ (n + N') (by omega)).1 θ hθ
  set b : ℕ → ℕ := fun n => a (n + N') / h with hb
  have hab : ∀ n, h * b n = a (n + N') := fun n => Nat.mul_div_cancel' (hdvd n)
  have hbmono : StrictMono b := fun i j hij =>
    Nat.lt_of_mul_lt_mul_left (a := h) (by rw [hab, hab]; exact hmono hij)
  have hbpos : ∀ n, 0 < b n := fun n =>
    Nat.pos_of_mul_pos_left (by rw [hab]; exact hpos n)
  have hbratio : ∀ n, (b (n + 1) : ℝ) ≤ r * b n := by
    intro n
    have h1 := hratio n
    rw [← hab, ← hab] at h1
    push_cast at h1
    have h2 : (0 : ℝ) < h := by exact_mod_cast h0
    exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) h2
  have hbspec : ∀ θ, InSpec 1 b Set.univ θ → θ = 0 := by
    intro θ hθ
    obtain ⟨x, hx, -⟩ := exists_rep θ
    set φ : UnitAddCircle := ((x / h : ℝ) : UnitAddCircle) with hφ
    have h2 : (h : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    have hφθ : h • φ = θ := by
      rw [hφ, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ h2, hx]
    have hφspec : InSpec 1 a Set.univ φ := by
      rw [inSpec_univ_iff_tail 1 a N']
      unfold InSpec at hθ ⊢
      refine hθ.congr fun n => ?_
      simp only [Set.indicator_univ]
      rw [← hφθ, smul_smul, mul_comm, hab]
    rw [← hφθ]
    exact hkill φ hφspec
  have hc := complete_of_trivial_spec hr hr3 hbratio hbmono hbpos hbspec
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hc
  refine eventually_atTop.2 ⟨h * m₀, fun m hm hdm => ?_⟩
  obtain ⟨k, rfl⟩ := hdm
  obtain ⟨F, -, hF⟩ := hm₀ k (Nat.le_of_mul_le_mul_left hm h0)
  refine FS_tail a N' ⟨F, Set.subset_univ _, ?_⟩
  rw [← hF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => (hab n).symm

/-- **Ultimate periodicity.** If the spectrum is `M`-torsion, then every large integer in a
residue class modulo `M` met by the subset sums is a subset sum. This holds for every
cofinite set `I` of indices. -/
theorem ultimately_periodic {a : ℕ → ℕ} (ha : PlasticTail a) {M : ℕ} (hM : 0 < M)
    (hspec : ∀ θ, InSpec 1 a Set.univ θ → M • θ = 0) {I : Set ℕ} {K : ℕ} (hI : Set.Ici K ⊆ I) :
    ∀ᶠ m : ℕ in atTop, (∃ s ∈ FS a I, s ≡ m [MOD M]) → m ∈ FS a I := by
  classical
  obtain ⟨h, hhM, N, hN⟩ := exists_period ha hM hspec
  have : NeZero M := ⟨hM.ne'⟩
  have hwit : ∀ z : ZMod M, ∃ F : Finset ℕ, ↑F ⊆ I ∧
      ((∃ s ∈ FS a I, (s : ZMod M) = z) → ((∑ n ∈ F, a n : ℕ) : ZMod M) = z) := by
    intro z
    by_cases hz : ∃ s ∈ FS a I, (s : ZMod M) = z
    · obtain ⟨s, ⟨F, hF, rfl⟩, hs⟩ := hz
      exact ⟨F, hF, fun _ => hs⟩
    · exact ⟨∅, by simp, fun h => absurd h hz⟩
  choose W hWI hW using hwit
  set N' := max (max N K) ((Finset.univ.biUnion W).sup id + 1) with hN'
  have h1 := hN N' (le_trans (le_max_left N K) (le_max_left _ _))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 h1
  set B := ∑ z : ZMod M, ∑ n ∈ W z, a n with hB
  refine eventually_atTop.2 ⟨m₀ + B, fun m hm hres => ?_⟩
  obtain ⟨s, hs, hsm⟩ := hres
  set z : ZMod M := (m : ZMod M) with hz
  have h2 := hW z ⟨s, hs, (ZMod.natCast_eq_natCast_iff _ _ _).2 hsm⟩
  set w := ∑ n ∈ W z, a n with hw
  have hwB : w ≤ B :=
    Finset.single_le_sum (f := fun z => ∑ n ∈ W z, a n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)
  have hwm : w ≤ m := by omega
  have h3 : h ∣ m - w := by
    refine dvd_trans hhM ?_
    exact (Nat.modEq_iff_dvd' hwm).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h2)
  have h4 := hm₀ (m - w) (by omega) h3
  have h5 : w ∈ FS a (↑(W z)) := ⟨W z, subset_rfl, rfl⟩
  have hd : Disjoint (↑(W z) : Set ℕ) (Set.Ici N') := by
    refine Set.disjoint_left.2 fun n hn hn' => ?_
    have h6 : n ≤ (Finset.univ.biUnion W).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ _, hn⟩)
    have : N' ≤ n := hn'
    omega
  have h7 := FS_add hd h5 h4
  rw [Nat.add_sub_cancel' hwm] at h7
  refine FS_mono a (Set.union_subset (hWI z) ?_) h7
  refine subset_trans (Set.Ici_subset_Ici.2 ?_) hI
  exact le_trans (le_max_right N K) (le_max_left _ _)

/-- **The finite-prefix residue criterion** for a sequence with `M`-torsion spectrum. -/
theorem complete_iff_residues {a : ℕ → ℕ} (ha : PlasticTail a) {M : ℕ} (hM : 0 < M)
    (hspec : ∀ θ, InSpec 1 a Set.univ θ → M • θ = 0) {I : Set ℕ} {K : ℕ} (hI : Set.Ici K ⊆ I) :
    IsComplete' (FS a I) ↔
      ∃ L, ∀ z : ZMod M, ∃ F : Finset ℕ, ↑F ⊆ I ∩ Set.Iio L ∧
        ((∑ n ∈ F, a n : ℕ) : ZMod M) = z := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  constructor
  · intro hc
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hc
    have : ∀ z : ZMod M, ∃ F : Finset ℕ, ↑F ⊆ I ∧ ((∑ n ∈ F, a n : ℕ) : ZMod M) = z := by
      intro z
      obtain ⟨F, hF, hs⟩ := hm₀ (z.val + M * m₀) (by
        have := Nat.le_mul_of_pos_left m₀ hM
        omega)
      exact ⟨F, hF, by rw [hs]; simp⟩
    choose W hWI hW using this
    refine ⟨(Finset.univ.biUnion W).sup id + 1, fun z => ⟨W z, fun n hn => ⟨hWI z hn, ?_⟩, hW z⟩⟩
    have : n ≤ (Finset.univ.biUnion W).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ _, hn⟩)
    exact Set.mem_Iio.2 (by omega)
  · rintro ⟨L, hL⟩
    refine (ultimately_periodic ha hM hspec hI).mono fun m hm => hm ?_
    obtain ⟨F, hF, hz⟩ := hL m
    exact ⟨_, ⟨F, fun n hn => (hF hn).1, rfl⟩, (ZMod.natCast_eq_natCast_iff _ _ _).1 hz⟩

/-- A nonzero spectral angle obstructs completeness of some tail. -/
lemma trivial_spec_of_strong {a : ℕ → ℕ}
    (hs : ∀ N, IsComplete' (FS a (Set.Ici N))) (θ : UnitAddCircle)
    (hθ : InSpec 1 a Set.univ θ) : θ = 0 := by
  by_contra hθ0
  have h0 : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
  set ε := ‖θ‖ / 2 with hε
  have hfreq : ∀ m₀ : ℕ, ∃ m, m₀ ≤ m ∧ ε ≤ ‖m • θ‖ := by
    intro m₀
    by_contra h
    push Not at h
    have h1 := h m₀ le_rfl
    have h2 := h (m₀ + 1) (by omega)
    have h3 : ‖θ‖ ≤ ‖(m₀ + 1) • θ‖ + ‖m₀ • θ‖ := by
      have : θ = (m₀ + 1) • θ - m₀ • θ := by
        rw [succ_nsmul]
        abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  have hsum : Summable fun n => ‖a n • θ‖ := by
    have : InSpec 1 a Set.univ θ := hθ
    simpa [InSpec] using this
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add fun n => ‖a n • θ‖).eventually_lt_const
    (show 0 < ε by positivity)).exists
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hs N)
  obtain ⟨m, hm, hbig⟩ := hfreq m₀
  obtain ⟨F, hF, hFm⟩ := hm₀ m hm
  have h1 : ‖m • θ‖ ≤ ∑ n ∈ F, ‖a n • θ‖ := by
    rw [← hFm, Finset.sum_smul]
    exact norm_sum_le _ _
  have h2 : ∑ n ∈ F, ‖a n • θ‖ ≤ ∑' k, ‖a (k + N) • θ‖ := by
    have h3 : ∑ n ∈ F, ‖a n • θ‖ = ∑ k ∈ F.image (· - N), ‖a (k + N) • θ‖ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have : N ≤ n := hF hn
        rw [Nat.sub_add_cancel this]
      · intro x hx y hy hxy
        have h4 : N ≤ x := hF hx
        have h5 : N ≤ y := hF hy
        have hxy' : x - N = y - N := hxy
        omega
    rw [h3]
    exact ((summable_nat_add_iff N).2 hsum).sum_le_tsum _ fun _ _ => norm_nonneg _
  linarith

/-- **Strong completeness** below the plastic constant is equivalent to a trivial spectrum. -/
theorem strong_complete_iff {a : ℕ → ℕ} (ha : PlasticTail a) :
    (∀ F : Finset ℕ, IsComplete' (FS a (↑F)ᶜ)) ↔
      ∀ θ : UnitAddCircle, (Summable fun n => ‖a n • θ‖) → θ = 0 := by
  have hiff : ∀ θ : UnitAddCircle, InSpec 1 a Set.univ θ ↔ Summable fun n => ‖a n • θ‖ := by
    intro θ
    simp [InSpec]
  constructor
  · intro h θ hθ
    refine trivial_spec_of_strong (fun N => ?_) θ ((hiff θ).2 hθ)
    refine (h (Finset.range N)).mono fun m hm => FS_mono a (fun n hn => ?_) hm
    simpa using hn
  · intro h F
    have hI : Set.Ici (F.sup id + 1) ⊆ (↑F : Set ℕ)ᶜ := by
      intro n hn hF
      have h1 : n ≤ F.sup id := Finset.le_sup (f := id) hF
      have : F.sup id + 1 ≤ n := hn
      omega
    rw [complete_iff_residues ha one_pos
      (fun θ hθ => by rw [one_smul]; exact h θ ((hiff θ).1 hθ)) hI]
    exact ⟨0, fun z => ⟨∅, by simp, Subsingleton.elim _ _⟩⟩

end Erdos349
