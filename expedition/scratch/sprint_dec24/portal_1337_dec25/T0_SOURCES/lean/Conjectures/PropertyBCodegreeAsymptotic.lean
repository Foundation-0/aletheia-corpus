import Conjectures.PropertyBCodegree
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymptotic consequences of the internal codegree theorem
-/

namespace PropertyB

open Finset Real Filter Topology

lemma choose_le_exp_mul_pow {N t : ℕ} (ht : 0 < t) (hN : 0 < N) :
    (N.choose t : ℝ) ≤ exp (t * (1 + log N - log t)) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.choose t : ℝ) ≤ (N : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t N
  have h2 := pow_div_factorial_le_exp (t : ℝ) htR.le t
  have e : exp (t * (1 + log N - log t)) = exp t * ((N : ℝ) ^ t / (t : ℝ) ^ t) := by
    rw [mul_sub, mul_add, mul_one, exp_sub, exp_add, exp_nat_mul, exp_nat_mul, exp_log hNR,
      exp_log htR, mul_div_assoc]
  rw [e]
  refine h1.trans ?_
  have h3 : (0 : ℝ) < (t : ℝ) ^ t := pow_pos htR t
  have h4 : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  rw [mul_div_assoc', div_le_div_iff₀ h4 h3]
  rw [div_le_iff₀ h4] at h2
  have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hNR.le t)
  linarith

lemma tendsto_log_nat : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma eventually_loglog (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 3 / 2 * log (log n) + C ≤ ε * log n := by
  have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_log_nat
  filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity),
    tendsto_log_nat.eventually_ge_atTop (max 1 (2 * C / ε))] with n hn hL
  have hL1 : (1 : ℝ) ≤ log n := (le_max_left _ _).trans hL
  have hL2 : 2 * C / ε ≤ log n := (le_max_right _ _).trans hL
  simp only [Function.comp] at hn
  rw [div_lt_iff₀ (by linarith)] at hn
  rw [div_le_iff₀ hε] at hL2
  linarith

lemma eventually_log_le (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, log n ≤ ε * n := by
  have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h2.eventually_lt_const hε, eventually_ge_atTop 1] with n hn h1n
  have : (0 : ℝ) < n := by exact_mod_cast h1n
  simp only [Function.comp] at hn
  rw [div_lt_iff₀ this] at hn
  exact hn.le

universe u

/-- For each scale `c`, the prefix degree bounds of the finite theorem give the exponential
codegree bound for large `n`.  The threshold on `n` is the only thing depending on `c`, so one
family and one choice of marked vertices serve every scale. -/
theorem deg_of_goodList (α β c ε : ℝ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H J : Finset (Finset V))
      (e : Finset V) (l : List V), (H.card : ℝ) ≤ 2 ^ n * (n : ℝ) ^ α →
      GoodList (lamb n (cap β n H.card)) ⌊β * n⌋₊ J e l →
      ∀ T ⊆ l.toFinset, T.card = ⌊c * n / logb 2 n⌋₊ →
        (2 : ℝ) ^ ((1 - β - c * (α + 1 / (2 - β)) - ε) * n) ≤ deg J T := by
  set a : ℝ := 1 / (2 - β) with ha
  have ha0 : 0 < a := by rw [ha]; exact div_pos one_pos (by linarith)
  set c' : ℝ := c * log 2 with hc'
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hc'0 : 0 < c' := mul_pos hc hl2
  set C0 : ℝ := 1 + log 2050 - log (c' / 2) with hC0
  have hgoal : (0 : ℝ) < ε * log 2 / (2 * c') := by positivity
  filter_upwards [eventually_ge_atTop 512, eventually_loglog C0 _ hgoal,
    eventually_log_le (ε * log 2 / 10) (by positivity),
    eventually_log_le (c' / 2) (by positivity),
    tendsto_log_nat.eventually_ge_atTop (max 1 (c' / β * 2))] with
    n hn hll hlog hlog2 hlarge V _ _ H J e l hcard hgood T hT hTc
  have hnR : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := log n with hL
  have hL1 : (1 : ℝ) ≤ L := (le_max_left _ _).trans hlarge
  have hL0 : 0 < L := by linarith
  have hLb : c' / β * 2 ≤ L := (le_max_right _ _).trans hlarge
  obtain ⟨hnd, hlen, hmem, hdeg⟩ := hgood
  set k := ⌊β * n⌋₊ with hk
  set t := ⌊c * n / logb 2 n⌋₊ with ht
  have earg : c * n / logb 2 n = c' * n / L := by
    rw [logb, ← hL, hc']; field_simp
  have htle : (t : ℝ) ≤ c' * n / L := by
    rw [ht, earg]; exact Nat.floor_le (by positivity)
  have hx2 : 2 ≤ c' * n / L := by
    rw [le_div_iff₀ hL0]
    linarith
  have htge : c' * n / L / 2 ≤ t := by
    have : c' * n / L < t + 1 := by rw [ht, earg]; exact Nat.lt_floor_add_one _
    linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have htk : t ≤ k := by
    rw [hk]
    refine Nat.le_floor (htle.trans ?_)
    rw [div_le_iff₀ hL0]
    have h1 : c' * 2 ≤ L * β := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hβ0] at hLb; exact hLb
    have := mul_le_mul_of_nonneg_right (show c' ≤ β * L by linarith) hn0.le
    linarith
  have hkn : (k : ℝ) ≤ β * n := Nat.floor_le (by positivity)
  set N := cap β n H.card with hN
  have h := hdeg k t ht1 htk le_rfl T (by rwa [List.take_of_length_le hlen.le]) hTc
  refine le_trans ?_ h
  have hnN : n ≤ N := Nat.le_add_right _ _
  have hN0 : 0 < N := lt_of_lt_of_le (by omega) hnN
  have htR : (0 : ℝ) < t := by exact_mod_cast ht1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hsq : √L ≤ L := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ √L by simpa using sqrt_le_sqrt hL1)
      (sqrt_nonneg L)
    rw [mul_one, mul_self_sqrt hL0.le] at this
    exact this
  have hsq1 : 1 ≤ √L := by simpa using sqrt_le_sqrt hL1
  -- the size of the cap
  have hNle : (N : ℝ) ≤ 2050 * (n : ℝ) ^ (1 + α + a) * √L := by
    set R : ℝ := 2 * H.card / 2 ^ n with hR
    set τ : ℝ := (n : ℝ) ^ (-a) / (128 * √L) with hτ
    have hτ0 : 0 < τ := by rw [hτ]; positivity
    have hR2 : R ≤ 2 * (n : ℝ) ^ α := by
      rw [hR, div_le_iff₀ (by positivity)]
      linarith
    have h1 : (N : ℝ) ≤ n + (8 * k * R / τ + 1) := by
      have e : N = n + ⌈8 * (k : ℝ) * R / τ⌉₊ := rfl
      rw [e, Nat.cast_add]
      have := Nat.ceil_lt_add_one (show 0 ≤ 8 * (k : ℝ) * R / τ by rw [hR]; positivity)
      linarith
    have hkn' : (k : ℝ) ≤ n := hkn.trans (mul_le_of_le_one_left hn0.le hβ1.le)
    have h2 : 8 * (k : ℝ) * R / τ ≤ 2048 * (n : ℝ) ^ (1 + α + a) * √L := by
      have e : 8 * (k : ℝ) * R / τ = 1024 * k * R * (n : ℝ) ^ a * √L := by
        rw [hτ, rpow_neg hn0.le]; field_simp; ring
      rw [e, rpow_add hn0, rpow_add hn0, rpow_one]
      have h3 : 1024 * (k : ℝ) * R ≤ 1024 * n * (2 * (n : ℝ) ^ α) := by
        have : 0 ≤ R := by rw [hR]; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hkn' (by norm_num)) hR2 this
          (by positivity)
      have := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ (n : ℝ) ^ a * √L by positivity)
      nlinarith
    have h4 : (n : ℝ) ≤ (n : ℝ) ^ (1 + α + a) * √L := by
      have h5 : (n : ℝ) ≤ (n : ℝ) ^ (1 + α + a) := by
        simpa using rpow_le_rpow_of_exponent_le (x := (n : ℝ)) (y := 1) (z := 1 + α + a)
          (by linarith) (by linarith)
      exact h5.trans (le_mul_of_one_le_right (by positivity) hsq1)
    linarith
  have hlogN : log N ≤ log 2050 + (1 + α + a) * L + log L / 2 := by
    refine (log_le_log hNR hNle).trans_eq ?_
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_rpow hn0, log_sqrt hL0.le]
  have hlogt : log (c' / 2) + L - log L ≤ log t := by
    refine le_trans (le_of_eq ?_) (log_le_log (by positivity) htge)
    rw [show c' * n / L / 2 = c' / 2 * n / L by ring, log_div (by positivity) hL0.ne',
      log_mul (by positivity) hn0.ne']
  have hlogL : 0 ≤ log L := log_nonneg hL1
  have hC : (N.choose t : ℝ) ≤ exp ((c * (α + a) * n + ε / 2 * n) * log 2) := by
    refine (choose_le_exp_mul_pow ht1 hN0).trans ?_
    rw [exp_le_exp]
    have h1 : 1 + log N - log t ≤ (α + a) * L + (3 / 2 * log L + C0) := by
      rw [hC0]; linarith
    have h2 : 0 ≤ (α + a) * L + ε * log 2 / (2 * c') * L := by
      have : 0 ≤ α + a := by linarith
      positivity
    have h3 : 1 + log N - log t ≤ (α + a) * L + ε * log 2 / (2 * c') * L := by linarith
    calc (t : ℝ) * (1 + log N - log t)
        ≤ t * ((α + a) * L + ε * log 2 / (2 * c') * L) := mul_le_mul_of_nonneg_left h3 htR.le
      _ ≤ c' * n / L * ((α + a) * L + ε * log 2 / (2 * c') * L) :=
          mul_le_mul_of_nonneg_right htle h2
      _ = (c * (α + a) * n + ε / 2 * n) * log 2 := by
          have h1 : c ≠ 0 := hc.ne'
          have h2 : log 2 ≠ 0 := hl2.ne'
          rw [hc']; field_simp
  have h5 : (n : ℝ) ^ 5 ≤ exp (ε / 2 * n * log 2) := by
    have e : (n : ℝ) ^ 5 = exp (5 * L) := by
      rw [show (5 : ℝ) * L = ((5 : ℕ) : ℝ) * L by norm_num, exp_nat_mul, hL, exp_log hn0]
    rw [e, exp_le_exp]
    linarith
  have hch : (0 : ℝ) < N.choose t := by
    exact_mod_cast Nat.choose_pos (htk.trans (le_trans (by
      have : (k : ℝ) ≤ n := hkn.trans (mul_le_of_le_one_left hn0.le hβ1.le)
      exact_mod_cast this) hnN))
  have hkn' : k ≤ n := by
    have : (k : ℝ) ≤ n := hkn.trans (mul_le_of_le_one_left hn0.le hβ1.le)
    exact_mod_cast this
  unfold lamb
  rw [le_div_iff₀ (by positivity)]
  have h2pow : ∀ x : ℝ, (2 : ℝ) ^ x = exp (x * log 2) := fun x => by
    rw [rpow_def_of_pos two_pos, mul_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h5 hC hch.le (exp_pos _).le)
    (rpow_nonneg two_pos.le _)).trans ?_
  rw [h2pow, ← exp_add, ← exp_add, ← rpow_natCast, h2pow, exp_le_exp, Nat.cast_sub hkn']
  have := mul_le_mul_of_nonneg_right hkn hl2.le
  linarith

/-- **Internal codegrees of Property B obstructions.** With `a = 1/(2-β)`, for all large `n`
every `n`-uniform non-two-colourable family `H` with at most `2^n n^α` edges has a subfamily
`J` of size at least `2^n / (1024 n^a)`, each of whose edges has `⌊β n⌋` marked vertices such
that any `⌊c n / log₂ n⌋` of them lie together in at least `2^((1-β-c(α+a)-ε) n)` edges of
`J`. -/
theorem codegree_asymptotic (α β c ε : ℝ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      (∀ e ∈ H, e.card = n) → NotTwoColorable H → (H.card : ℝ) ≤ 2 ^ n * (n : ℝ) ^ α →
      ∃ J ⊆ H, (2 : ℝ) ^ n / (1024 * (n : ℝ) ^ (1 / (2 - β))) ≤ J.card ∧
        ∀ e ∈ J, ∃ S ⊆ e, S.card = ⌊β * n⌋₊ ∧
          ∀ T ⊆ S, T.card = ⌊c * n / logb 2 n⌋₊ →
            (2 : ℝ) ^ ((1 - β - c * (α + 1 / (2 - β)) - ε) * n) ≤ deg J T := by
  filter_upwards [deg_of_goodList.{u} α β c ε hα hβ0 hβ1 hc hε, eventually_ge_atTop 512]
    with n h hn V _ _ H huni hH hcard
  obtain ⟨J, hJ, hsize, hgood⟩ := codegree β hβ0 hβ1 n hn H huni hH
  refine ⟨J, hJ, hsize, fun e he => ?_⟩
  obtain ⟨l, hl⟩ := hgood e he
  exact ⟨l.toFinset, fun v hv => hl.2.2.1 v (List.mem_toFinset.1 hv),
    (List.toFinset_card_of_nodup hl.1).trans hl.2.1, h V H J e l hcard hl⟩

/-- The example in the statement: at most `n 2^n` edges, `β = 1/2`, `c = 1/5`. -/
theorem codegree_example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      (∀ e ∈ H, e.card = n) → NotTwoColorable H → (H.card : ℝ) ≤ n * 2 ^ n →
      ∃ J ⊆ H, (2 : ℝ) ^ n / (1024 * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ J.card ∧
        ∀ e ∈ J, ∃ S ⊆ e, S.card = ⌊(n : ℝ) / 2⌋₊ ∧
          ∀ T ⊆ S, T.card = ⌊(n : ℝ) / 5 / logb 2 n⌋₊ →
            (2 : ℝ) ^ ((1 / 6 - ε) * n) ≤ deg J T := by
  filter_upwards [codegree_asymptotic.{u} 1 (1 / 2) (1 / 5) ε zero_le_one (by norm_num)
    (by norm_num) (by norm_num) hε] with n h V _ _ H huni hH hcard
  obtain ⟨J, hJ, h1, h2⟩ := h V H huni hH (by rw [rpow_one, mul_comm]; exact hcard)
  have e1 : (1 : ℝ) / (2 - 1 / 2) = 2 / 3 := by norm_num
  have e2 : (1 : ℝ) - 1 / 2 - 1 / 5 * (1 + 2 / 3) - ε = 1 / 6 - ε := by ring
  have e3 : (1 : ℝ) / 2 * n = n / 2 := by ring
  have e4 : (1 : ℝ) / 5 * n = n / 5 := by ring
  rw [e1] at h1 h2
  rw [e2, e3, e4] at h2
  exact ⟨J, hJ, h1, h2⟩

/-- **Two edges with a large intersection.** -/
theorem two_edges_large_intersection (α ε : ℝ) (hα : 0 ≤ α) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      (∀ e ∈ H, e.card = n) → NotTwoColorable H → (H.card : ℝ) ≤ 2 ^ n * (n : ℝ) ^ α →
      ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧
        (1 / (α + 1 / 2) - ε) * n / logb 2 n ≤ (e ∩ f).card := by
  set ε' := min ε (1 / (α + 1 / 2)) with hε'
  have hA : (0 : ℝ) < α + 1 / 2 := by linarith
  have hε'0 : 0 < ε' := lt_min hε (div_pos one_pos hA)
  set c := 1 / (α + 1 / 2) - ε' / 2 with hc
  have hc0 : 0 < c := by
    have : ε' ≤ 1 / (α + 1 / 2) := min_le_right _ _
    linarith [div_pos one_pos hA]
  set δ := ε' / 2 * (α + 1 / 2) with hδ
  have hδ0 : 0 < δ := mul_pos (by linarith) hA
  set β := min (δ / (2 * (1 + c))) (1 / 2) with hβ
  have hβ0 : 0 < β := lt_min (div_pos hδ0 (by linarith)) (by norm_num)
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hexp : δ / 4 ≤ 1 - β - c * (α + 1 / (2 - β)) - δ / 4 := by
    have h1 : c * (α + 1 / 2) = 1 - δ := by
      have e : 1 / (α + 1 / 2) * (α + 1 / 2) = 1 := one_div_mul_cancel hA.ne'
      rw [hc, sub_mul, e, hδ]
    have hβh : β ≤ 1 / 2 := min_le_right _ _
    have h2 : 1 / (2 - β) ≤ 1 / 2 + β := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : β * (2 * (1 + c)) ≤ δ := by
      rw [← le_div_iff₀ (by linarith)]; exact min_le_left _ _
    have h4 := mul_le_mul_of_nonneg_left h2 hc0.le
    nlinarith
  filter_upwards [codegree_asymptotic.{u} α β c (δ / 4) hα hβ0 hβ1 hc0 (by linarith),
    eventually_ge_atTop 512, eventually_log_le (ε' / 2 * log 2) (by positivity),
    tendsto_log_nat.eventually_ge_atTop (max 1 (c * log 2 / β * 2))] with
    n h hn hlog hlarge V _ _ H huni hH hcard
  have hnR : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hL1 : (1 : ℝ) ≤ log n := (le_max_left _ _).trans hlarge
  have hL0 : 0 < log n := by linarith
  have hlb : 0 < logb 2 n := div_pos hL0 hl2
  obtain ⟨J, hJ, hsize, hJ2⟩ := h V H huni hH hcard
  have hJne : J.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < J.card := lt_of_lt_of_le
      (div_pos (by positivity) (mul_pos (by norm_num) (rpow_pos_of_pos hn0 _))) hsize
    exact_mod_cast this
  obtain ⟨e, he⟩ := hJne
  obtain ⟨S, hS, hSc, hdeg⟩ := hJ2 e he
  have htk : ⌊c * n / logb 2 n⌋₊ ≤ S.card := by
    rw [hSc]
    refine Nat.floor_mono ?_
    have hLb : c * log 2 / β * 2 ≤ log n := (le_max_right _ _).trans hlarge
    rw [div_le_iff₀ hlb, logb]
    have h1 : c * log 2 * 2 ≤ log n * β := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hβ0] at hLb; exact hLb
    have h2 : c ≤ β * (log n / log 2) := by
      rw [mul_div_assoc', le_div_iff₀ hl2]
      have := mul_pos hc0 hl2
      linarith
    have := mul_le_mul_of_nonneg_right h2 hn0.le
    linarith
  obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq htk
  have h2 := hdeg T hTS hTc
  have h1 : (1 : ℝ) < deg J T := by
    refine lt_of_lt_of_le (one_lt_rpow one_lt_two (mul_pos ?_ hn0)) h2
    linarith
  have h1' : 1 < (J.filter fun f => T ⊆ f).card := by exact_mod_cast h1
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h1'
  rw [mem_filter] at hx hy
  refine ⟨x, hJ hx.1, y, hJ hy.1, hxy, ?_⟩
  have hT : T.card ≤ (x ∩ y).card := card_le_card (subset_inter hx.2 hy.2)
  refine le_trans ?_ (Nat.cast_le.2 hT)
  rw [hTc]
  have hfl : c * n / logb 2 n < ⌊c * n / logb 2 n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hstep : (1 / (α + 1 / 2) - ε) * n / logb 2 n ≤ c * n / logb 2 n - 1 := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hlb, one_mul, logb,
      div_le_iff₀ hl2]
    have h1 : ε' ≤ ε := min_le_left _ _
    have h2 : ε' / 2 ≤ c - (1 / (α + 1 / 2) - ε) := by rw [hc]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hn0.le hl2.le)
    nlinarith
  linarith

end PropertyB
