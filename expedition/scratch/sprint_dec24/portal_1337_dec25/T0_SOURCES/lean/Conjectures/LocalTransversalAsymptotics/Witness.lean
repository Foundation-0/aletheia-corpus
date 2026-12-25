import Conjectures.LocalTransversalAsymptotics.Rows

/-!
# The witness theorem

This is Theorem 2 of the written proof: if the transversal number of a family of rank at most
`k` exceeds `T`, then `(1 + o(1)) (k / T) ^ r` edges already have transversal number above `r`.
-/

set_option linter.unusedSectionVars false

namespace LocalTransversalAsymptotics

open Finset Filter

/-- The exponential factor beats every fixed power. -/
theorem exists_large_exp (n : ℕ) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (L0 : ℕ) :
    ∃ L : ℕ, L0 ≤ L ∧ (L : ℝ) ^ n * Real.exp (-(c * L)) ≤ ε := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h2 : ∀ᶠ L : ℕ in atTop, (c * L) ^ n * Real.exp (-(c * L)) < c ^ n * ε :=
    h1.eventually (gt_mem_nhds (mul_pos (pow_pos hc n) hε))
  obtain ⟨L, h3, h4⟩ := (h2.and (eventually_ge_atTop L0)).exists
  refine ⟨L, h4, ?_⟩
  rw [mul_pow, mul_assoc] at h3
  exact (lt_of_mul_lt_mul_left h3 (pow_nonneg hc.le n)).le

/-- Polynomials of degree below `r` interpolate at distinct columns modulo `R`. -/
theorem interpolate {r l R t : ℕ} (hR : R = l.factorial * t + 1) {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (hP : P.card = r) (col : ι → ℕ) (hcol : ∀ v, col v < l)
    (hinj : Set.InjOn col P) (h : ι → ZMod R) :
    ∃ c : Fin r → ZMod R, ∀ v ∈ P, ∑ i : Fin r, c i * (col v : ZMod R) ^ (i : ℕ) = h v := by
  set e : Fin r ≃ P := (P.equivFinOfCardEq hP).symm with he
  set x : Fin r → ZMod R := fun j => (col (e j).1 : ZMod R) with hx
  have hunit : ∀ a b : ℕ, a < l → b < a → IsUnit ((a : ZMod R) - (b : ZMod R)) := by
    intro a b ha hab
    rw [← Nat.cast_sub hab.le, ZMod.isUnit_iff_coprime]
    have hdvd : a - b ∣ l.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have : R = 1 + (a - b) * (m * t) := by rw [hR, hm]; ring
    rw [this, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  have hdet : IsUnit (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    refine IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j hj => ?_
    rw [mem_Ioi] at hj
    have hne : col (e j).1 ≠ col (e i).1 := by
      intro h
      have h1 := hinj (e j).2 (e i).2 h
      exact hj.ne' (e.injective (Subtype.ext h1))
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · have h2 := (hunit _ _ (hcol (e i).1) h1).neg
      rw [neg_sub] at h2
      exact h2
    · exact hunit _ _ (hcol (e j).1) h1
  refine ⟨(Matrix.vandermonde x)⁻¹.mulVec fun j => h (e j).1, fun v hv => ?_⟩
  have h1 := congrFun (show (Matrix.vandermonde x).mulVec
      ((Matrix.vandermonde x)⁻¹.mulVec fun j => h (e j).1) = fun j => h (e j).1 by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec])
    (e.symm ⟨v, hv⟩)
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hx,
    Equiv.apply_symm_apply] at h1
  rw [← h1]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  rw [mul_comm]

/-- Averaging a function of the agreement set over all labellings of `N`. -/
theorem sum_labels {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] (N : Finset ℕ)
    (g : N → β) (F : Finset ℕ → ℝ) :
    ∑ h : N → β, F ((univ.filter fun v => h v = g v).map (Function.Embedding.subtype _))
      = (Fintype.card β : ℝ) ^ N.card * expect (1 / (Fintype.card β : ℝ)) N F := by
  rw [sum_agreement g fun A => F (A.map (Function.Embedding.subtype _)), Fintype.card_coe]
  congr 1
  unfold expect
  have hmap : ∀ M ⊆ N, (M.subtype fun x => x ∈ N).map (Function.Embedding.subtype _) = M :=
    fun M hM => subtype_map_of_mem fun x hx => hM hx
  have hsub : ∀ A : Finset N, A.map (Function.Embedding.subtype _) ⊆ N := by
    intro A x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  have hback : ∀ A : Finset N,
      (A.map (Function.Embedding.subtype _)).subtype (fun x => x ∈ N) = A := by
    intro A
    ext x
    simp
  refine sum_nbij' (fun A => A.map (Function.Embedding.subtype _))
    (fun M => M.subtype fun x => x ∈ N) (fun A _ => mem_powerset.2 (hsub A))
    (fun M _ => mem_powerset.2 (subset_univ _)) (fun A _ => hback A)
    (fun M hM => hmap M (mem_powerset.1 hM)) fun A _ => ?_
  have h1 : (N \ A.map (Function.Embedding.subtype _)).card = (univ \ A).card := by
    rw [card_sdiff_of_subset (hsub A), card_sdiff_of_subset (subset_univ A), card_map, card_univ,
      Fintype.card_coe]
  rw [card_map, h1]

set_option maxHeartbeats 2000000 in
/-- **Theorem 2.** A witness for `τ > r` of size `(1 + α) (k / T) ^ r`. -/
theorem witness (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) : Ev fun T k =>
    ∀ (V : Type) [DecidableEq V] (H : Set (Finset V)), RankLE H k → NoCover H T →
      Cost H ((1 + α) * ((k : ℝ) / T) ^ r) fun e => e.card ≤ r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  -- the constants, in the order of the written proof
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = α / (112 * r) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have h7ηr : 7 * η * r = α / 16 := by rw [hη]; field_simp; ring
  have hη1 : η ≤ 1 / 20 := by
    have h1 : η * 1 ≤ η * r := mul_le_mul_of_nonneg_left hr' hη0.le
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 2 * r * r := ⟨_, rfl⟩
  obtain ⟨Cm, hCm⟩ : ∃ c : ℝ, c = (s + 1) * (s : ℝ) ^ (2 * r) * (2 ^ s * 5) ^ s := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by rw [hCm]; positivity
  obtain ⟨L, hL0, hLexp⟩ := exists_large_exp ((2 * r + 1) * r) (η ^ 2) (α / 8)
    (pow_pos hη0 2) (by positivity) (max (2 * r) (max ⌈8 * Cm / α⌉₊ 1))
  have hL2r : 2 * r ≤ L := le_trans (le_max_left _ _) hL0
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL0
  have hLC : 8 * Cm / α ≤ L := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_trans (le_max_left _ 1) (le_max_right _ _)) hL0)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = L ^ (2 * r + 1) := ⟨_, rfl⟩
  have hDpos : (0 : ℝ) < D := by rw [hD]; push_cast; positivity
  obtain ⟨HD, hHD⟩ : ∃ x : ℝ, x = ∑ i ∈ range r, (D.choose i : ℝ) := ⟨_, rfl⟩
  have hHD1 : 1 ≤ HD := by
    rw [hHD]
    have := single_le_sum (s := range r) (f := fun i => (D.choose i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_range.2 (show 0 < r by omega))
    simpa using this
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ r * (5 * L) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hB0 : 0 < B := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ a ∈ range r, B ^ a := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]
    have := single_le_sum (s := range r) (f := fun a => B ^ a)
      (fun _ _ => pow_nonneg hB0.le _) (mem_range.2 (show 0 < r by omega))
    simpa using this
  have hK0 : 0 < K := by linarith
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌈8 * r * r * B ^ r / α⌉₊ + 1 := ⟨_, rfl⟩
  have hl0 : 0 < l := by omega
  have hlB : 8 * r * r * B ^ r ≤ α * l := by
    have h1 : 8 * r * r * B ^ r / α ≤ l := by
      refine le_trans (Nat.le_ceil _) ?_
      rw [hl]; exact_mod_cast Nat.le_succ _
    rw [div_le_iff₀ hα] at h1
    linarith
  obtain ⟨Cd, hCd⟩ : ∃ c : ℝ, c = 2 ^ r * r * 2 * K := ⟨_, rfl⟩
  have hCd0 : 0 < Cd := by rw [hCd]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = α * η / (8 * (D : ℝ) ^ r * Cd) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * r * B ^ r / δ + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * r * B ^ r / δ := by positivity
    rw [hM]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min 1 (η / HD)) (α / (8 * K)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min one_pos (div_pos hη0 (by linarith))) (by positivity)
  have hε1 : ε ≤ 1 := by rw [hε]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hεH : HD * ε ≤ η := by
    have h1 : ε ≤ η / HD := by rw [hε]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hεK : ε * (8 * K) ≤ α := by
    have h1 : ε ≤ α / (8 * K) := by rw [hε]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  choose Ce hCe0 hCe using fun j => elementary j (1 / 2) (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ j ∈ range r, Ce j := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact sum_nonneg fun j _ => hCe0 j
  have E1 := Ev.forall_lt r fun j _ => hCe j
  have E2 := Ev.forall_lt r fun j (hj : j < r) =>
    core_lemma (r - j) (by omega) M (1 / 2) ε hM1 (by norm_num) (by norm_num) hε0 hε1
  refine (E1.and (E2.and (Ev.large (4 * L)
    (max (max 1 (8 * K * C / α)) ((l.factorial + 1) / η))))).mono ?_
  rintro T k ⟨h1, h2, hT4, hq, hT1⟩ V _ H hrank hN
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (k : ℝ) / T := ⟨_, rfl⟩
  rw [← hqdef] at hq ⊢
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hkq : (k : ℝ) = q * T := by rw [hqdef, div_mul_cancel₀ _ hTpos.ne']
  have hq1 : 1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hqC : 8 * K * C / α ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hql : (l.factorial + 1) / η ≤ q := le_trans (le_max_right _ _) hq
  have hq0 : 0 < q := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the group size
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = T / L := ⟨_, rfl⟩
  have hTL : 4 * L ≤ T := by exact_mod_cast hT4
  have hbL : b * L ≤ T := hb ▸ Nat.div_mul_le_self T L
  have hb0 : 0 < b := hb ▸ Nat.div_pos (by omega) (by omega)
  have hTbL : T ≤ 2 * (b * L) := by
    have h3 := Nat.div_add_mod T L
    have h4 := Nat.mod_lt T (show 0 < L by omega)
    have h5 : L * 1 ≤ L * b := Nat.mul_le_mul_left L hb0
    rw [← hb] at h3
    rw [Nat.mul_comm b L]
    omega
  have hrb : 2 * (r * b) ≤ T := by
    have h3 : b * (2 * r) ≤ b * L := Nat.mul_le_mul_left b hL2r
    have h4 : b * (2 * r) = 2 * (r * b) := by ring
    omega
  have hrbR : 2 * ((r : ℝ) * b) ≤ T := by exact_mod_cast hrb
  -- the cores
  have hcoreY : ∀ (j : ℕ) (Y0 : Finset V), ∃ pr : Finset V × Finset V, j < r →
      NoCover (avoid H Y0) (1 / 2 * T) → (pr.1.card : ℝ) ≤ ε * T ∧ (pr.2.card : ℝ) ≤ 2 * k ∧
        Adm (avoid H Y0) k pr.1 pr.2 ε ∧
        ∀ Z : Finset V, Disjoint Z pr.2 → (Z.card : ℝ) ≤ M * k →
          Cost (avoid H Y0) (ε * ((k : ℝ) / T) ^ (r - j))
            fun t => t.card ≤ r - j ∧ (Disjoint t pr.2 ∨ ¬ Disjoint t Z) := by
    intro j Y0
    by_cases h : j < r ∧ NoCover (avoid H Y0) (1 / 2 * T)
    · obtain ⟨X, W, h3⟩ := h2 j h.1 V (avoid H Y0) (avoid_rank hrank _) h.2
      exact ⟨(X, W), fun _ _ => h3⟩
    · exact ⟨(∅, ∅), fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose core hcore using hcoreY
  set W : ℕ → Finset V → Finset V := fun j Y0 => (core j Y0).2 with hW
  obtain ⟨N, G, hT⟩ := exists_tree W b r δ q
  -- facts about the ideals of small size
  have hYcard : ∀ P : Finset ℕ, P ⊆ N → P.card ≤ r → (Y G P).card ≤ r * b := by
    intro P hPN hP
    refine card_biUnion_le.trans ((sum_le_card_nsmul P _ b fun v hv =>
      hT.card_le v (hPN hv)).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right b hP
  have hfacts : ∀ P ∈ small N r, NoCover (avoid H (Y G P)) (1 / 2 * T) := by
    intro P hP
    have hPm := mem_small.1 hP
    refine avoid_noCover hN _ ?_
    have h3 : ((Y G P).card : ℝ) ≤ r * b := by exact_mod_cast hYcard P hPm.1 hPm.2.2.le
    linarith
  have hPcore := fun P (hP : P ∈ small N r) =>
    hcore P.card (Y G P) (mem_small.1 hP).2.2 (hfacts P hP)
  have hUW : ∀ P ∈ small N r, ((Uc W G P).card : ℝ) ≤ 2 * k := by
    intro P hP
    refine le_trans (Nat.cast_le.2 (card_le_card sdiff_subset)) ?_
    exact (hPcore P hP).2.1
  have hUt : ∀ P ∈ small N r, ((Ut W δ q N G P).card : ℝ) ≤ 2 * k := fun P hP =>
    le_trans (Nat.cast_le.2 (card_le_card sdiff_subset)) (hUW P hP)
  have hLq : 1 ≤ (L : ℝ) * q := one_le_mul_of_one_le_of_one_le hL1' hq1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 5 * L * q := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hsmall : ∀ j < r, ∀ P ∈ ideals N j, P ∈ small N r := by
    intro j hj P hP
    have h3 := mem_ideals.1 hP
    exact mem_small.2 ⟨h3.1, h3.2.1, by omega⟩
  have hbd : Bounded N r c := by
    refine ⟨hT.pred_sub, hT.pred_closed, hT.pred_card, fun j hj P hP => ?_⟩
    refine le_trans (Nat.cast_le.2 (hT.children j hj P hP)) ?_
    have h3 := hUt P (hsmall j hj P hP)
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
    have h4 : (((Ut W δ q N G P).card / b : ℕ) : ℝ) ≤ 4 * L * q := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_iff₀ hbR]
      have h5 : (T : ℝ) ≤ 2 * (b * L) := by exact_mod_cast hTbL
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * q by positivity)
      rw [hkq] at h3
      linarith
    rw [cnt, Nat.cast_add, Nat.cast_one, hc]
    linarith
  have h2c : 2 ^ r * c = B * q := by rw [hc, hB]; ring
  have hBq0 : 0 ≤ B * q := mul_nonneg hB0.le hq0.le
  -- the number of ideals
  have hcount : ∀ a ≤ r, ((ideals N a).card : ℝ) ≤ (B * q) ^ a := by
    intro a ha
    rw [← h2c]
    exact card_ideals_le hbd hc0 ha
  have hZ : ∀ P ∈ small N r,
      ((Zall W r δ q N G P).card : ℝ) ≤ M * k := by
    intro P hP
    have hPm := mem_small.1 hP
    have h3 : ∀ j ∈ (range r).filter fun j => P.card < j,
        ((Zs W δ q N G P j).card : ℝ) ≤ 2 * B ^ r * k / δ := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      refine (card_Zs_le (w := 2 * k) hbd hc0 hδ0 hq0 (by positivity)
        (fun i hi Q hQ => hUW Q (hsmall i hi Q hQ)) hPm.2.1 hj.2 hj.1).trans ?_
      rw [h2c, mul_pow]
      have hqd : (0 : ℝ) < q ^ (j - P.card) := pow_pos hq0 _
      have h4 : B ^ (j - P.card) * q ^ (j - P.card) * (2 * k) / (δ * q ^ (j - P.card))
          = B ^ (j - P.card) * (2 * k) / δ := by
        field_simp
      rw [h4]
      have h5 : B ^ (j - P.card) ≤ B ^ r := pow_le_pow_right₀ hB1 (by omega)
      have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 2 * k by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    have h4 : ((Zall W r δ q N G P).card : ℝ)
        ≤ ∑ j ∈ (range r).filter fun j => P.card < j, ((Zs W δ q N G P j).card : ℝ) := by
      unfold Zall
      exact_mod_cast card_biUnion_le
    have h5 := h4.trans (sum_le_sum h3)
    rw [sum_const, nsmul_eq_mul] at h5
    have h6 : (((range r).filter fun j => P.card < j).card : ℝ) ≤ r := by
      exact_mod_cast (card_filter_le _ _).trans (card_range r).le
    have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 2 * B ^ r * (k : ℝ) / δ by positivity)
    have e : M * k = r * (2 * B ^ r * k / δ) + k := by rw [hM]; ring
    linarith
  have hqr : 0 < q ^ r := pow_pos hq0 r
  -- the preliminary requests
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ → Finset V → Prop, F = fun P t => t.card < r - P.card ∨
      (t.card ≤ r - P.card ∧
        (Disjoint t (Wc W G P) ∨ ¬ Disjoint t (Zall W r δ q N G P))) := ⟨_, rfl⟩
  have K1 : Cost H (α / 4 * q ^ r) fun e => ∃ P ∈ small N r, F P (e \ Y G P) := by
    have h3 : ∀ P ∈ small N r, Cost H (C * q ^ (r - P.card - 1) + ε * q ^ (r - P.card))
        fun e => F P (e \ Y G P) := by
      intro P hP
      have hPm := mem_small.1 hP
      have hlt : r - P.card - 1 < r := by omega
      have h4 := h1 (r - P.card - 1) hlt V (avoid H (Y G P)) (avoid_rank hrank _) (hfacts P hP)
      rw [← hqdef] at h4
      have h5 := (hPcore P hP).2.2.2 (Zall W r δ q N G P) (Zall_disjoint P) (hZ P hP)
      rw [← hqdef] at h5
      have h6 := h4.add h5 (H := F P) fun t ht => by
        rw [hF] at ht
        rcases ht with ht | ht
        · exact Or.inl (by omega)
        · exact Or.inr ht
      have h7 : Ce (r - P.card - 1) ≤ C := by
        rw [hC]
        exact single_le_sum (fun j _ => hCe0 j) (mem_range.2 hlt)
      have h8 := h6.mono (d := C * q ^ (r - P.card - 1) + ε * q ^ (r - P.card))
        (add_le_add (mul_le_mul_of_nonneg_right h7 (pow_nonneg hq0.le _)) le_rfl)
      refine h8.lift fun e he => ⟨e ∩ Y G P, inter_subset_right, ?_⟩
      rwa [sdiff_inter_self_left]
    refine (Cost.biUnion (small N r) _ _ _ h3 fun e he => he).mono ?_
    rw [sum_small fun a => C * q ^ (r - a - 1) + ε * q ^ (r - a)]
    have h4 : ∀ a ∈ range r, ((ideals N a).card : ℝ) * (C * q ^ (r - a - 1) + ε * q ^ (r - a))
        ≤ B ^ a * (C * q ^ (r - 1) + ε * q ^ r) := by
      intro a ha
      rw [mem_range] at ha
      have h5 := mul_le_mul_of_nonneg_right (hcount a ha.le)
        (show 0 ≤ C * q ^ (r - a - 1) + ε * q ^ (r - a) by positivity)
      refine h5.trans_eq ?_
      have e1 : q ^ (r - 1) = q ^ a * q ^ (r - a - 1) := by rw [← pow_add]; congr 1; omega
      have e2 : q ^ r = q ^ a * q ^ (r - a) := by rw [← pow_add]; congr 1; omega
      rw [e1, e2, mul_pow]; ring
    refine (sum_le_sum h4).trans ?_
    rw [← sum_mul, ← hK]
    have e : q ^ r = q ^ (r - 1) * q := by rw [← pow_succ]; congr 1; omega
    have h5 : 8 * K * C ≤ α * q := by
      have := (div_le_iff₀ hα).1 hqC
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hq0.le (r - 1))
    have h7 := mul_le_mul_of_nonneg_right hεK hqr.le
    have e3 : α * q * q ^ (r - 1) = α * q ^ r := by rw [e]; ring
    linarith
  -- the modulus
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈(1 + 6 * η) * q / l.factorial⌉₊ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = l.factorial * t + 1 := ⟨_, rfl⟩
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have hRlow : (1 + 6 * η) * q ≤ R := by
    have h3 : (1 + 6 * η) * q / l.factorial ≤ t := ht ▸ Nat.le_ceil _
    rw [div_le_iff₀ hfac] at h3
    rw [hR]; push_cast
    linarith
  have hRup : (R : ℝ) ≤ (1 + 7 * η) * q := by
    have h3 : (t : ℝ) < (1 + 6 * η) * q / l.factorial + 1 :=
      ht ▸ Nat.ceil_lt_add_one (by positivity)
    have h4 := mul_lt_mul_of_pos_left h3 hfac
    have h5 : (l.factorial : ℝ) * ((1 + 6 * η) * q / l.factorial + 1)
        = (1 + 6 * η) * q + l.factorial := by field_simp
    have h6 := (div_le_iff₀ hη0).1 hql
    rw [hR]; push_cast
    linarith
  have hR1 : (1 : ℝ) ≤ R := by
    have : 0 ≤ η * q := by positivity
    linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hRne : NeZero R := ⟨by omega⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / (R : ℝ) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hRpos]; exact hR1
  have hpR : p * R = 1 := by rw [hp]; field_simp
  have hpq : p * q ≤ 1 := by
    have h3 : q ≤ R := by
      have : 0 ≤ η * q := by positivity
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h3 hp0) hpR.le
  have hpk : p * k * (1 + 6 * η) ≤ T := by
    have h3 := mul_le_mul_of_nonneg_left hRlow (show 0 ≤ p * T from
      mul_nonneg hp0 (Nat.cast_nonneg T))
    have e : p * T * R = T := by
      rw [mul_right_comm, hpR, one_mul]
    rw [e] at h3
    rw [hkq]
    linarith
  have hpBq : ∀ a, (B * q) ^ a * p ^ a ≤ B ^ a := by
    intro a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hBq0 hp0) ?_ a
    have h3 := mul_le_mul_of_nonneg_left hpq hB0.le
    linarith
  -- the expected cost of a row
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset ℕ → Prop,
      bad = fun S => (1 - η) * T < (load G S : ℝ) := ⟨_, rfl⟩
  classical
  obtain ⟨row, hrow⟩ : ∃ row : Finset ℕ → ℝ, row = fun Mm =>
      1 + if bad (sel Mm) then ((sel Mm).card : ℝ) ^ r else 0 := ⟨_, rfl⟩
  have hErow : expect p N row ≤ 1 + 3 * α / 8 := by
    have hpoint : ∀ Mm ⊆ N, row Mm ≤ 1 + (((sel Mm).card : ℝ) ^ (2 * r) * (1 / (D : ℝ) ^ r)
        + ((D : ℝ) ^ r * (if (1 - η) * T < (load G (sel Mm) : ℝ) ∧ (sel Mm).card ≤ D ∧
            dup W r δ q N G Mm ≤ η * k then 1 else 0)
          + (D : ℝ) ^ r / (η * k) * dup W r δ q N G Mm)) := by
      intro Mm _
      have hkpos : (0 : ℝ) < k := by rw [hkq]; positivity
      have hDr : (0 : ℝ) < (D : ℝ) ^ r := pow_pos hDpos r
      have hn : (0 : ℝ) ≤ ((sel Mm).card : ℝ) ^ (2 * r) * (1 / (D : ℝ) ^ r) :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (div_nonneg zero_le_one hDr.le)
      have hd := dup_nonneg (W := W) (r := r) (δ := δ) (q := q) (N := N) (G := G) Mm
      have hd' : 0 ≤ (D : ℝ) ^ r / (η * k) * dup W r δ q N G Mm :=
        mul_nonneg (div_nonneg hDr.le (mul_nonneg hη0.le hkpos.le)) hd
      have hi : (0 : ℝ) ≤ (D : ℝ) ^ r * (if (1 - η) * T < (load G (sel Mm) : ℝ) ∧
          (sel Mm).card ≤ D ∧ dup W r δ q N G Mm ≤ η * k then 1 else 0) :=
        mul_nonneg hDr.le (by split_ifs <;> norm_num)
      rw [hrow]
      dsimp only
      refine add_le_add le_rfl ?_
      by_cases hb' : bad (sel Mm)
      swap
      · rw [ite_eq_right hb']
        exact add_nonneg hn (add_nonneg hi hd')
      rw [ite_eq_left hb']
      by_cases hE : (1 - η) * T < (load G (sel Mm) : ℝ) ∧
          (sel Mm).card ≤ D ∧ dup W r δ q N G Mm ≤ η * k
      · rw [ite_eq_left hE, mul_one]
        have h3 : ((sel Mm).card : ℝ) ^ r ≤ (D : ℝ) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hE.2.1) r
        linarith
      -- bad row: either many nodes or many repetitions
      rw [hbad] at hb'
      rw [ite_eq_right hE, mul_zero, zero_add]
      by_cases hcard : (sel Mm).card ≤ D
      · have hdup : η * k < dup W r δ q N G Mm := by
          by_contra h
          exact hE ⟨hb', hcard, not_lt.1 h⟩
        have h3 : ((sel Mm).card : ℝ) ^ r ≤ (D : ℝ) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) r
        have h4 : (D : ℝ) ^ r ≤ (D : ℝ) ^ r / (η * k) * dup W r δ q N G Mm := by
          have h5 := mul_le_mul_of_nonneg_left hdup.le
            (div_nonneg hDr.le (mul_nonneg hη0.le hkpos.le))
          rwa [div_mul_cancel₀ _ (mul_pos hη0 hkpos).ne'] at h5
        linarith
      · have h3 : (D : ℝ) ^ r ≤ ((sel Mm).card : ℝ) ^ r :=
          pow_le_pow_left₀ hDpos.le (by exact_mod_cast (not_le.1 hcard).le) r
        have h4 : ((sel Mm).card : ℝ) ^ r
            ≤ ((sel Mm).card : ℝ) ^ (2 * r) * (1 / (D : ℝ) ^ r) := by
          rw [mul_one_div, le_div_iff₀ hDr, two_mul, pow_add]
          exact mul_le_mul_of_nonneg_left h3 (pow_nonneg (Nat.cast_nonneg _) _)
        linarith
    refine (expect_mono hp0 hp1 hpoint).trans ?_
    rw [expect_add, expect_const, expect_add, expect_add, expect_mul]
    have e1 : expect p N (fun Mm => ((sel Mm).card : ℝ) ^ (2 * r) * (1 / (D : ℝ) ^ r))
        = 1 / (D : ℝ) ^ r * expect p N fun Mm => ((sel Mm).card : ℝ) ^ (2 * r) := by
      rw [← expect_mul]
      exact congrArg _ (funext fun _ => mul_comm _ _)
    rw [e1, expect_mul]
    have hDr : (0 : ℝ) < (D : ℝ) ^ r := pow_pos hDpos r
    -- the moment term
    have T1 : 1 / (D : ℝ) ^ r * expect p N (fun Mm => ((sel Mm).card : ℝ) ^ (2 * r))
        ≤ α / 8 := by
      have h3 := moment (s := s) hbd hc0 hp0 hp1 hs.ge
      rw [← hs] at h3
      have h4 : ∀ a ∈ range (s + 1), (a : ℝ) ^ (2 * r) * ((2 ^ s * c) ^ a * p ^ a)
          ≤ (s : ℝ) ^ (2 * r) * ((2 ^ s * 5) ^ s * (L : ℝ) ^ s) := by
        intro a ha
        rw [mem_range, Nat.lt_succ_iff] at ha
        refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha) _) ?_
          (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) hc0) _) (pow_nonneg hp0 _))
          (by positivity)
        rw [← mul_pow, ← mul_pow]
        have h5 : 2 ^ s * c * p ≤ 2 ^ s * 5 * L := by
          have e : 2 ^ s * c * p = 2 ^ s * 5 * L * (p * q) := by rw [hc]; ring
          rw [e]
          exact mul_le_of_le_one_right (by positivity) hpq
        refine (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hc0) hp0) h5 a).trans
          (pow_le_pow_right₀ ?_ ha)
        have h6 : (1 : ℝ) ≤ 2 ^ s * 5 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
        exact one_le_mul_of_one_le_of_one_le h6 hL1'
      have h5 := h3.trans (sum_le_sum h4)
      rw [sum_const, card_range, nsmul_eq_mul] at h5
      have e : ((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ (2 * r) * ((2 ^ s * 5) ^ s * (L : ℝ) ^ s))
          = Cm * (L : ℝ) ^ s := by rw [hCm]; push_cast; ring
      rw [e] at h5
      rw [one_div_mul_eq_div, div_le_iff₀ hDr]
      refine h5.trans ?_
      have h6 : (D : ℝ) ^ r = (L : ℝ) ^ s * (L : ℝ) ^ r := by
        rw [hD, hs]; push_cast; rw [← pow_mul, ← pow_add]; congr 1; ring
      have h7 : (L : ℝ) ≤ (L : ℝ) ^ r := le_self_pow₀ hL1' (by omega)
      have h8 : 8 * Cm ≤ α * L := by
        have := (div_le_iff₀ hα).1 hLC
        linarith
      have h9 := mul_le_mul_of_nonneg_left h7 hα.le
      have h10 := mul_le_mul_of_nonneg_right (h8.trans h9)
        (show 0 ≤ (L : ℝ) ^ s / 8 by positivity)
      rw [h6]
      linarith
    -- the exposure term
    have T2 : (D : ℝ) ^ r * expect p N (fun Mm => if (1 - η) * T < (load G (sel Mm) : ℝ) ∧
        (sel Mm).card ≤ D ∧ dup W r δ q N G Mm ≤ η * k then 1 else 0) ≤ α / 8 := by
      have h3 := crossing (W := W) (L := L) (D := D) (ε := ε) hT hrank hN hb0 hbL hp0 hp1 hpk
        hη0 hη1 hε0.le (hHD ▸ hεH) (fun P hP =>
          ⟨(core P.card (Y G P)).1, (hPcore P hP).1, (hPcore P hP).2.2.1⟩)
      refine (mul_le_mul_of_nonneg_left h3 hDr.le).trans ?_
      have e : (D : ℝ) ^ r = (L : ℝ) ^ ((2 * r + 1) * r) := by
        rw [hD]; push_cast; rw [← pow_mul]
      rw [e]
      exact hLexp
    -- the repetition term
    have T3 : (D : ℝ) ^ r / (η * k) * expect p N (dup W r δ q N G) ≤ α / 8 := by
      have hkpos : (0 : ℝ) < k := by rw [hkq]; positivity
      have h3 := dup_bound (w := 2 * k) hbd hc0 hp0 hpq hδ0 hq0 (by positivity) hUt
      have h4 : ∑ a ∈ range r, (2 ^ r * c) ^ a * p ^ a ≤ K := by
        rw [hK, h2c]
        exact sum_le_sum fun a _ => hpBq a
      have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      refine (mul_le_mul_of_nonneg_left h5
        (div_nonneg hDr.le (mul_nonneg hη0.le hkpos.le))).trans (le_of_eq ?_)
      have hDr' := hDr.ne'
      have e : (D : ℝ) ^ r / (η * k) * (2 ^ r * r * δ * (2 * k) * K)
          = (D : ℝ) ^ r * δ * Cd / η := by
        rw [hCd]; field_simp
      rw [e, hδ]
      field_simp
    linarith
  -- labels
  have hcols : ∀ col : N → Fin l, ∀ P ∈ ideals N r, ¬ Set.InjOn
      (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0) P →
      ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ ∃ (hx : x ∈ N) (hy : y ∈ N), col ⟨x, hx⟩ = col ⟨y, hy⟩ := by
    intro col P hP hni
    have hPN := (mem_ideals.1 hP).1
    unfold Set.InjOn at hni
    push Not at hni
    obtain ⟨x, hx, y, hy, he, hne⟩ := hni
    refine ⟨x, hx, y, hy, hne, hPN hx, hPN hy, Fin.ext ?_⟩
    rwa [dite_eq_left (hPN hx), dite_eq_left (hPN hy)] at he
  set rep : (N → Fin l) → Finset (Finset ℕ) := fun col =>
    (ideals N r).filter fun P => ¬ Set.InjOn
      (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0) P with hrep
  have hrepsum : ∑ col : N → Fin l, ((rep col).card : ℝ)
      ≤ (Fintype.card (N → Fin l) : ℝ) * (α / 8 * q ^ r) := by
    have h3 : ∀ P ∈ ideals N r, ((univ.filter fun col : N → Fin l => ¬ Set.InjOn
          (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0) P).card : ℝ)
        ≤ r * r * (Fintype.card (N → Fin l) / l) := by
      intro P hP
      have hPm := mem_ideals.1 hP
      have hlR : (0 : ℝ) < l := by exact_mod_cast hl0
      set Pn : Finset N := P.subtype fun v => v ∈ N with hPn
      have hPncard : Pn.card = r := by
        rw [hPn, card_subtype, filter_true_of_mem fun v hv => hPm.1 hv, hPm.2.2]
      have hsub : (univ.filter fun col : N → Fin l => ¬ Set.InjOn
            (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0) P)
          ⊆ Pn.offDiag.biUnion fun a => univ.filter fun col : N → Fin l => col a.1 = col a.2 := by
        intro col hcol
        obtain ⟨x, hx, y, hy, hne, hxN, hyN, he⟩ := hcols col P hP (mem_filter.1 hcol).2
        refine mem_biUnion.2 ⟨(⟨x, hxN⟩, ⟨y, hyN⟩), mem_offDiag.2
          ⟨mem_subtype.2 hx, mem_subtype.2 hy, fun h => hne (congrArg Subtype.val h)⟩,
          mem_filter.2 ⟨mem_univ _, he⟩⟩
      have h4 : ∀ a ∈ Pn.offDiag, ((univ.filter fun col : N → Fin l => col a.1 = col a.2).card : ℝ)
          = Fintype.card (N → Fin l) / l := by
        intro a ha
        have h5 := card_collision (β := Fin l) (mem_offDiag.1 ha).2.2
        rw [Fintype.card_fin] at h5
        rw [eq_div_iff hlR.ne']
        exact_mod_cast h5
      have h5 : ((univ.filter fun col : N → Fin l => ¬ Set.InjOn
            (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0) P).card : ℝ)
          ≤ ∑ a ∈ Pn.offDiag,
            ((univ.filter fun col : N → Fin l => col a.1 = col a.2).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul] at h5
      refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h6 : Pn.offDiag.card ≤ r * r := by
        rw [offDiag_card, hPncard]; exact Nat.sub_le _ _
      exact_mod_cast h6
    have h4 : ∑ col : N → Fin l, (rep col).card = ∑ P ∈ ideals N r,
        (univ.filter fun col : N → Fin l => ¬ Set.InjOn
          (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0) P).card := by
      simp only [hrep, card_filter]
      exact sum_comm
    rw [← Nat.cast_sum, h4, Nat.cast_sum]
    refine (sum_le_sum h3).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl0
    have h5 := mul_le_mul_of_nonneg_right (hcount r le_rfl)
      (show (0 : ℝ) ≤ r * r * (Fintype.card (N → Fin l) / l) by positivity)
    refine h5.trans ?_
    have h6 : (B * q) ^ r * (r * r) ≤ α / 8 * q ^ r * l := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_right hlB (show 0 ≤ q ^ r / 8 by positivity)
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6
      (show (0 : ℝ) ≤ Fintype.card (N → Fin l) / l by positivity)
    have e : α / 8 * q ^ r * l * (Fintype.card (N → Fin l) / l)
        = Fintype.card (N → Fin l) * (α / 8 * q ^ r) := by field_simp
    rw [e] at h7
    linarith
  -- the matching sets
  set val : (N → Fin l) → (Fin r → ZMod R) → N → ZMod R := fun col cf v =>
    ∑ i : Fin r, cf i * ((col v : ℕ) : ZMod R) ^ (i : ℕ) with hval
  set Mset : (N → Fin l) → (Fin r → ZMod R) → (N → ZMod R) → Finset ℕ := fun col cf h =>
    (univ.filter fun v => h v = val col cf v).map (Function.Embedding.subtype _) with hMset
  have hRr : (R : ℝ) ^ r ≤ (1 + α / 8) * q ^ r := by
    refine (pow_le_pow_left₀ hRpos.le hRup r).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ hqr.le
    have h3 : (1 + 7 * η) ^ r ≤ Real.exp (7 * η) ^ r := by
      refine pow_le_pow_left₀ (by positivity) ?_ r
      have := Real.add_one_le_exp (7 * η); linarith
    rw [← Real.exp_nat_mul] at h3
    have e : (r : ℝ) * (7 * η) = α / 16 := by rw [← h7ηr]; ring
    rw [e] at h3
    have h4 := Real.abs_exp_sub_one_le (x := α / 16) (by
      rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_of_pos (show 0 < α / 16 by positivity)] at h4
    have h5 := (abs_le.1 h4).2
    linarith
  have hZc : Fintype.card (ZMod R) = R := ZMod.card R
  have hrowsum : ∀ col : N → Fin l, ∑ h : N → ZMod R, ∑ cf : Fin r → ZMod R,
        row (Mset col cf h)
      ≤ (Fintype.card (N → ZMod R) : ℝ) * ((1 + α / 8) * (1 + 3 * α / 8) * q ^ r) := by
    intro col
    rw [sum_comm]
    have h3 : ∀ cf : Fin r → ZMod R, ∑ h : N → ZMod R, row (Mset col cf h)
        ≤ (Fintype.card (N → ZMod R) : ℝ) * (1 + 3 * α / 8) := by
      intro cf
      have h4 := sum_labels N (val col cf) row
      rw [hZc, ← hp] at h4
      rw [hMset]
      dsimp only
      rw [h4, Fintype.card_fun, hZc, Fintype.card_coe, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left hErow (by positivity)
    refine (sum_le_sum fun cf _ => h3 cf).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, hZc, Fintype.card_fin,
      Nat.cast_pow]
    have h4 := mul_le_mul_of_nonneg_right hRr (show 0 ≤ 1 + 3 * α / 8 by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4
      (show (0 : ℝ) ≤ Fintype.card (N → ZMod R) by positivity)
    linarith
  -- a good labelling
  obtain ⟨col, h, hgood⟩ : ∃ col : N → Fin l, ∃ h : N → ZMod R,
      ((rep col).card : ℝ) + ∑ cf : Fin r → ZMod R, row (Mset col cf h)
        ≤ α / 8 * q ^ r + (1 + α / 8) * (1 + 3 * α / 8) * q ^ r := by
    have : Nonempty (Fin l) := ⟨⟨0, hl0⟩⟩
    have hsum : ∑ x : (N → Fin l) × (N → ZMod R), (((rep x.1).card : ℝ)
          + ∑ cf : Fin r → ZMod R, row (Mset x.1 cf x.2))
        ≤ ∑ _x : (N → Fin l) × (N → ZMod R),
          (α / 8 * q ^ r + (1 + α / 8) * (1 + 3 * α / 8) * q ^ r) := by
      rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
        Fintype.sum_prod_type]
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum]
      have h3 := mul_le_mul_of_nonneg_left hrepsum
        (show (0 : ℝ) ≤ Fintype.card (N → ZMod R) by positivity)
      have h4 := sum_le_sum (s := univ) fun col (_ : col ∈ univ) => hrowsum col
      rw [sum_const, card_univ, nsmul_eq_mul] at h4
      linarith
    obtain ⟨x, -, hx⟩ := exists_le_of_sum_le univ_nonempty hsum
    exact ⟨x.1, x.2, hx⟩
  -- the requests
  have K2 : Cost H ((rep col).card : ℝ) fun e => ∃ P ∈ rep col, e ⊆ Y G P := by
    have h3 : ∀ P ∈ rep col, Cost H 1 fun e => e ⊆ Y G P := by
      intro P hP
      have hPm := mem_ideals.1 (mem_filter.1 hP).1
      have h4 : ((Y G P).card : ℝ) ≤ T := by
        have h5 : (Y G P).card ≤ T :=
          (hYcard P hPm.1 hPm.2.2.le).trans (by omega)
        exact_mod_cast h5
      obtain ⟨E, hE, hd⟩ := hN _ h4
      exact Cost.single hE fun e he => hd.mono_right he
    refine (Cost.biUnion (rep col) (fun _ => 1) _ _ h3 fun e he => he).mono ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
  have K3 : ∀ cf : Fin r → ZMod R, Cost H (row (Mset col cf h)) fun e =>
      ∃ P ⊆ sel (Mset col cf h), P.card = r ∧ e ⊆ Y G P := by
    intro cf
    set S := sel (Mset col cf h) with hS
    have hSN : S ⊆ N := by
      intro v hv
      have h3 := (mem_sel.1 hv).1
      rw [hMset] at h3
      obtain ⟨w, -, rfl⟩ := mem_map.1 h3
      exact w.2
    have hrowS : row (Mset col cf h)
        = 1 + if bad S then (S.card : ℝ) ^ r else 0 := by rw [hrow]
    rw [hrowS]
    by_cases hb' : bad S
    · rw [ite_eq_left hb']
      have h3 : ∀ A ∈ S.powersetCard r, Cost H 1 fun e => e ⊆ Y G A := by
        intro A hA
        rw [mem_powersetCard] at hA
        have h4 : ((Y G A).card : ℝ) ≤ T := by
          have h5 : (Y G A).card ≤ T :=
            (hYcard A (hA.1.trans hSN) hA.2.le).trans (by omega)
          exact_mod_cast h5
        obtain ⟨E, hE, hd⟩ := hN _ h4
        exact Cost.single hE fun e he => hd.mono_right he
      refine (Cost.biUnion (S.powersetCard r) (fun _ => 1) _ _ h3 fun e ⟨P, hPS, hP, he⟩ =>
        ⟨P, mem_powersetCard.2 ⟨hPS, hP⟩, he⟩).mono ?_
      rw [sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
      have h4 : ((S.card.choose r : ℕ) : ℝ) ≤ (S.card : ℝ) ^ r := by
        exact_mod_cast Nat.choose_le_pow S.card r
      linarith
    · rw [ite_eq_right hb', add_zero]
      rw [hbad] at hb'
      have h4 : ((S.biUnion G).card : ℝ) ≤ T := by
        have h5 : ((S.biUnion G).card : ℝ) ≤ load G S := by
          unfold load; exact_mod_cast card_biUnion_le
        have h6 : 0 ≤ η * T := by positivity
        have h7 := not_lt.1 hb'
        linarith
      obtain ⟨E, hE, hd⟩ := hN _ h4
      exact Cost.single hE fun e ⟨P, hPS, _, he⟩ =>
        hd.mono_right (he.trans (biUnion_subset_biUnion_of_subset_left G hPS))
  have K4 := Cost.biUnion (univ : Finset (Fin r → ZMod R)) (fun cf => row (Mset col cf h)) _
    (fun e => ∃ cf : Fin r → ZMod R, ∃ P ⊆ sel (Mset col cf h), P.card = r ∧ e ⊆ Y G P)
    (fun cf _ => K3 cf) (fun e ⟨cf, he⟩ => ⟨cf, mem_univ _, he⟩)
  have Kall := (K1.add K2 (H := fun e => (∃ P ∈ small N r, F P (e \ Y G P)) ∨
      ∃ P ∈ rep col, e ⊆ Y G P) fun t ht => ht).add K4
    (H := fun e => e.card ≤ r) ?_
  · refine Kall.mono ?_
    have h3 : α / 4 * q ^ r + (α / 8 * q ^ r + (1 + α / 8) * (1 + 3 * α / 8) * q ^ r)
        ≤ (1 + α) * q ^ r := by
      have h4 : α * α ≤ α := mul_le_of_le_one_left hα.le hα1
      have h5 : α / 4 + (α / 8 + (1 + α / 8) * (1 + 3 * α / 8)) ≤ 1 + α := by
        nlinarith [h4]
      have := mul_le_mul_of_nonneg_right h5 hqr.le
      linarith
    linarith
  -- every small set is killed
  intro e he
  by_cases h3 : ∃ P ∈ small N r, F P (e \ Y G P)
  · exact Or.inl (Or.inl h3)
  have hsurv : ∀ P ∈ small N r, ¬ F P (e \ Y G P) := fun P hP hf => h3 ⟨P, hP, hf⟩
  have h0 : ∅ ∈ small N r :=
    mem_small.2 ⟨empty_subset _, closed_empty, by rw [card_empty]; omega⟩
  have hecard : e.card = r := by
    have h4 := hsurv ∅ h0
    rw [hF] at h4
    have h5 : e \ Y G ∅ = e := by simp [Y]
    dsimp only at h4
    rw [h5, card_empty, Nat.sub_zero, not_or] at h4
    have := h4.1
    omega
  obtain ⟨P, hP, heP⟩ := covering (W := W) (δ := δ) (q := q) hb0 hT e hecard fun j hj P hP => by
    have hPs := hsmall j hj P hP
    have h4 := hsurv P hPs
    rw [hF] at h4
    dsimp only at h4
    rw [(mem_ideals.1 hP).2.2, not_or, not_and, not_or, not_not] at h4
    exact ⟨not_lt.1 h4.1, h4.2⟩
  have hPm := mem_ideals.1 hP
  by_cases hinj : Set.InjOn (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0) P
  swap
  · exact Or.inl (Or.inr ⟨P, mem_filter.2 ⟨hP, hinj⟩, heP⟩)
  refine Or.inr ?_
  obtain ⟨cf, hcf⟩ := interpolate hR P hPm.2.2
    (fun v => if h : v ∈ N then (col ⟨v, h⟩ : ℕ) else 0)
    (fun v => by
      split_ifs
      · exact (col _).2
      · exact hl0) hinj (fun v => if hv : v ∈ N then h ⟨v, hv⟩ else 0)
  refine ⟨cf, P, fun v hv => ?_, hPm.2.2, heP⟩
  have hmem : ∀ w ∈ P, w ∈ Mset col cf h := by
    intro w hw
    have hwN := hPm.1 hw
    rw [hMset]
    refine mem_map.2 ⟨⟨w, hwN⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    have h4 := hcf w hw
    rw [dite_eq_left hwN, dite_eq_left hwN] at h4
    exact h4.symm
  exact mem_sel.2 ⟨hmem v hv, fun a ha => hmem a (hPm.2.1 v hv ha)⟩

end LocalTransversalAsymptotics
