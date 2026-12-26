import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Jeffries dice: easy parts of the recurrence obstruction (`ties.md`)

Namespace `JeffriesDiceTournaments.Ties`. The law of a bounded integer variable is `p : ℤ → ℝ`
with finite support `S`, `p ≥ 0`, `∑ p = 1`. `imbalance S p n` is the quantity
`Pr(S_n > 0) - Pr(S_n < 0)` (definition identical to the Prove2Me mission definition) and `E S p n g`
is `𝔼 g(S_n)`, with `E_succ` the convolution recursion.

Proved here (no analysis beyond exponential moments):
* `imbalance_eq_zero_of_symm`: a symmetric law has imbalance `0` for every `n`;
* `eventually_imbalance_pos` / `eventually_imbalance_neg`: nonzero mean gives eventually a
  fixed nonzero sign;
* `symm_of_mgf_even`: `F(u) = F(-u)` for all real `u` forces `p z = p (-z)`;
* `infinite_ties_of_hardStep`: the mission statement follows from `HardStep`, the precise statement
  that a mean-zero nonsymmetric law has eventually nonvanishing imbalance.

`HardStep` (the analytic core of `ties.md`) is proved in `TiesHardStep.lean` as `hardStep`, which
gives the unconditional `jeffries_dice_ties` there; the proof is spread over the other `Ties*.lean`
modules. This file only contains the elementary reductions.
-/

namespace JeffriesDiceTournaments.Ties

/-- Expectation of `g (S_n)` for the sum of `n` independent copies of the law `p` on `S`. -/
noncomputable def E (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (g : ℤ → ℝ) : ℝ :=
  ∑ f : Fin n → ↥S, (∏ i, p (f i)) * g (∑ i, (f i : ℤ))

theorem E_zero (S : Finset ℤ) (p : ℤ → ℝ) (g : ℤ → ℝ) : E S p 0 g = g 0 := by
  simp [E]

theorem E_succ (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (g : ℤ → ℝ) :
    E S p (n + 1) g = ∑ z ∈ S, p z * E S p n (fun m => g (z + m)) := by
  unfold E
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ↥S)).sum_comp, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]



section
variable {S : Finset ℤ} {p : ℤ → ℝ}

theorem E_const_mul (n : ℕ) (c : ℝ) (g : ℤ → ℝ) :
    E S p n (fun m => c * g m) = c * E S p n g := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem E_add (n : ℕ) (g h : ℤ → ℝ) :
    E S p n (fun m => g m + h m) = E S p n g + E S p n h := by
  unfold E
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem E_const (hs : ∑ z ∈ S, p z = 1) (n : ℕ) (c : ℝ) :
    E S p n (fun _ => c) = c := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [E_succ]
    simp only [ih]
    rw [← Finset.sum_mul, hs, one_mul]

theorem E_mono (hn : ∀ z, 0 ≤ p z) (n : ℕ) {g h : ℤ → ℝ} (hgh : ∀ m, g m ≤ h m) :
    E S p n g ≤ E S p n h := by
  unfold E
  refine Finset.sum_le_sum fun f _ => ?_
  exact mul_le_mul_of_nonneg_left (hgh _) (Finset.prod_nonneg fun i _ => hn _)

/-- Moment generating function. -/
noncomputable def mgf (S : Finset ℤ) (p : ℤ → ℝ) (u : ℝ) : ℝ := ∑ z ∈ S, p z * Real.exp (u * z)

theorem E_exp (n : ℕ) (u : ℝ) :
    E S p n (fun m => Real.exp (u * m)) = mgf S p u ^ n := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [E_succ]
    have h : ∀ z ∈ S, p z * E S p n (fun m => Real.exp (u * ((z + m : ℤ) : ℝ))) =
        (p z * Real.exp (u * z)) * mgf S p u ^ n := by
      intro z _
      have : (fun m : ℤ => Real.exp (u * ((z + m : ℤ) : ℝ))) =
          fun m : ℤ => Real.exp (u * z) * Real.exp (u * m) := by
        funext m; rw [← Real.exp_add]; push_cast; ring_nf
      rw [this, E_const_mul, ih]; ring
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, pow_succ, mul_comm]
    rfl


theorem sum_neg_T (T : Finset ℤ) (hT : ∀ z, -z ∈ T ↔ z ∈ T) (f : ℤ → ℝ) :
    ∑ z ∈ T, f (-z) = ∑ z ∈ T, f z :=
  Finset.sum_equiv (Equiv.neg ℤ) (fun z => by simpa using (hT z).symm) (fun z _ => rfl)

theorem mem_symmHull (S : Finset ℤ) (z : ℤ) :
    -z ∈ S ∪ S.image (fun z => -z) ↔ z ∈ S ∪ S.image (fun z => -z) := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · exact Or.inr ⟨-z, h, by simp⟩
    · exact Or.inl (by rw [← neg_inj.mp h]; exact ha)
  · rintro (h | ⟨a, ha, h⟩)
    · exact Or.inr ⟨z, h, rfl⟩
    · exact Or.inl (by rw [← h]; simpa using ha)

theorem sum_neg_reindex (hs : ∀ z ∉ S, p z = 0) (hsym : ∀ z, p z = p (-z)) (f : ℤ → ℝ) :
    ∑ z ∈ S, p z * f (-z) = ∑ z ∈ S, p z * f z := by
  classical
  set T : Finset ℤ := S ∪ S.image (fun z => -z) with hT
  have h1 : ∑ z ∈ S, p z * f (-z) = ∑ z ∈ T, p z * f (-z) := by
    refine Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hs z hz]; simp
  have h2 : ∑ z ∈ S, p z * f z = ∑ z ∈ T, p z * f z := by
    refine Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hs z hz]; simp
  rw [h1, h2]
  refine Finset.sum_equiv (Equiv.neg ℤ) ?_ ?_
  · intro z
    simp only [hT, Finset.mem_union, Finset.mem_image, Equiv.neg_apply]
    constructor
    · rintro (h | ⟨a, ha, rfl⟩)
      · exact Or.inr ⟨z, h, rfl⟩
      · exact Or.inl (by simpa using ha)
    · rintro (h | ⟨a, ha, h⟩)
      · exact Or.inr ⟨-z, h, by simp⟩
      · exact Or.inl (by rw [← neg_inj.mp h]; exact ha)
  · intro z _
    simp [← hsym]

theorem E_neg (hs : ∀ z ∉ S, p z = 0) (hsym : ∀ z, p z = p (-z)) (n : ℕ) :
    ∀ g : ℤ → ℝ, E S p n (fun m => g (-m)) = E S p n g := by
  induction n with
  | zero => intro g; simp [E]
  | succ n ih =>
    intro g
    rw [E_succ, E_succ]
    have h : ∀ z ∈ S, p z * E S p n (fun m => g (-(z + m))) =
        p z * E S p n (fun m => g (-z + m)) := by
      intro z _
      have := ih (fun m => g (-z + m))
      rw [← this]
      congr 2
      funext m; congr 1; ring
    rw [Finset.sum_congr rfl h]
    exact sum_neg_reindex hs hsym (fun z => E S p n (fun m => g (z + m)))


/-- The imbalance of the written statement (copied verbatim from the mission definitions). -/
noncomputable def imbalance (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ f : Fin n → ↥S, (∏ i, p (f i)) *
    let z : ℤ := ∑ i, (f i : ℤ)
    if 0 < z then 1 else if z < 0 then -1 else 0

/-- Sign of an integer as a real number. -/
def sgnZ (z : ℤ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0

theorem imbalance_eq_E (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) :
    imbalance S p n = E S p n sgnZ := rfl

theorem sgnZ_neg (z : ℤ) : sgnZ (-z) = - sgnZ z := by
  unfold sgnZ
  rcases lt_trichotomy z 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

/-- A symmetric law has vanishing imbalance for every roll count. -/
theorem imbalance_eq_zero_of_symm (hs : ∀ z ∉ S, p z = 0) (hsym : ∀ z, p z = p (-z)) (n : ℕ) :
    imbalance S p n = 0 := by
  have h := E_neg hs hsym n sgnZ
  have h2 : E S p n (fun m => sgnZ (-m)) = - E S p n sgnZ := by
    have := E_const_mul (S := S) (p := p) n (-1) sgnZ
    rw [← neg_one_mul, ← this]
    congr 1; funext m; rw [sgnZ_neg]; ring
  rw [imbalance_eq_E]; linarith

theorem sgnZ_ge (l : ℝ) (hl : 0 < l) (m : ℤ) : 1 - 2 * Real.exp (-l * m) ≤ sgnZ m := by
  unfold sgnZ
  rcases lt_trichotomy m 0 with h | h | h
  · have : 1 ≤ Real.exp (-l * m) := by
      apply Real.one_le_exp
      have : (m : ℝ) < 0 := by exact_mod_cast h
      nlinarith
    simp only [neg_mul] at this ⊢
    simp [h, not_lt.mpr h.le]; linarith
  · subst h; simp
  · have : 0 ≤ Real.exp (-l * m) := (Real.exp_pos _).le
    simp only [neg_mul] at this ⊢
    simp [h]; linarith

theorem imbalance_ge (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    1 - 2 * mgf S p (-l) ^ n ≤ imbalance S p n := by
  have h1 : E S p n (fun m => 1 + (-2) * Real.exp (-l * m)) = 1 + (-2) * mgf S p (-l) ^ n := by
    rw [E_add, E_const hsum, E_const_mul, E_exp]
  have h2 := E_mono (S := S) (p := p) hn n
    (g := fun m => 1 + (-2) * Real.exp (-l * m)) (h := sgnZ)
    (fun m => by have := sgnZ_ge l hl m; linarith)
  rw [h1] at h2
  rw [imbalance_eq_E]; linarith

theorem mgf_nonneg (hn : ∀ z, 0 ≤ p z) (u : ℝ) : 0 ≤ mgf S p u :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hn z) (Real.exp_pos _).le

theorem mgf_zero (hsum : ∑ z ∈ S, p z = 1) : mgf S p 0 = 1 := by simp [mgf, hsum]

theorem hasDerivAt_mgf : HasDerivAt (mgf S p) (∑ z ∈ S, z * p z) 0 := by
  have : ∀ z ∈ S, HasDerivAt (fun u : ℝ => p z * Real.exp (u * z)) (z * p z) 0 := by
    intro z _
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (z:ℝ)).exp.const_mul (p z)
    exact h.congr_deriv (by simp; ring)
  exact (HasDerivAt.fun_sum this).congr_deriv (by simp)

theorem exists_lt_one_of_deriv_neg {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (h0 : f 0 = 1)
    (hd : d < 0) : ∃ t : ℝ, 0 < t ∧ f t < 1 := by
  have h1 := h.tendsto_slope_zero_right
  have h2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t⁻¹ • (f (0 + t) - f 0) < 0 :=
    h1.eventually (gt_mem_nhds hd)
  have h3 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := (h2.and h3).exists
  refine ⟨t, ht0, ?_⟩
  simp only [zero_add, smul_eq_mul, h0] at ht
  have : f t - 1 < 0 := by
    by_contra hc; push Not at hc
    have := mul_nonneg (inv_nonneg.mpr ht0.le) hc; linarith
  linarith


theorem eventually_imbalance_pos (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1)
    (hμ : 0 < ∑ z ∈ S, z * p z) : ∀ᶠ n in Filter.atTop, 0 < imbalance S p n := by
  have hd : HasDerivAt (fun t => mgf S p (-t)) (-(∑ z ∈ S, z * p z)) 0 := by
    have h0 : HasDerivAt (mgf S p) (∑ z ∈ S, z * p z) (-(0:ℝ)) := by
      simpa using hasDerivAt_mgf (S := S) (p := p)
    exact (h0.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))).congr_deriv (by simp)
  obtain ⟨t, ht, hlt⟩ := exists_lt_one_of_deriv_neg hd (by simpa using mgf_zero hsum)
    (by linarith)
  have hF0 := mgf_nonneg hn (S := S) (-t)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hlt
  have hev : ∀ᶠ n in Filter.atTop, mgf S p (-t) ^ n < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with n hn'
  have := imbalance_ge hn hsum ht n
  linarith

theorem sgnZ_le (l : ℝ) (hl : 0 < l) (m : ℤ) : sgnZ m ≤ -1 + 2 * Real.exp (l * m) := by
  unfold sgnZ
  rcases lt_trichotomy m 0 with h | h | h
  · have : 0 ≤ Real.exp (l * m) := (Real.exp_pos _).le
    simp [h, not_lt.mpr h.le]; linarith
  · subst h; simp
  · have : 1 ≤ Real.exp (l * m) := by
      apply Real.one_le_exp
      have : (0:ℝ) < m := by exact_mod_cast h
      nlinarith
    simp [h]; linarith

theorem imbalance_le (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    imbalance S p n ≤ -1 + 2 * mgf S p l ^ n := by
  have h1 : E S p n (fun m => -1 + 2 * Real.exp (l * m)) = -1 + 2 * mgf S p l ^ n := by
    rw [E_add, E_const hsum, E_const_mul, E_exp]
  have h2 := E_mono (S := S) (p := p) hn n
    (g := sgnZ) (h := fun m => -1 + 2 * Real.exp (l * m))
    (fun m => sgnZ_le l hl m)
  rw [h1] at h2
  rw [imbalance_eq_E]; linarith

theorem eventually_imbalance_neg (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1)
    (hμ : ∑ z ∈ S, z * p z < 0) : ∀ᶠ n in Filter.atTop, imbalance S p n < 0 := by
  obtain ⟨t, ht, hlt⟩ := exists_lt_one_of_deriv_neg (hasDerivAt_mgf (S := S) (p := p))
    (mgf_zero hsum) hμ
  have hF0 := mgf_nonneg hn (S := S) t
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hlt
  have hev : ∀ᶠ n in Filter.atTop, mgf S p t ^ n < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with n hn'
  have := imbalance_le hn hsum ht n
  linarith

/-- Vanishing exponential polynomial with integer frequencies has vanishing coefficients. -/
theorem coeff_eq_zero_of_exp_sum (T : Finset ℤ) (c : ℤ → ℝ)
    (h : ∀ u : ℝ, ∑ z ∈ T, c z * Real.exp (u * z) = 0) : ∀ z ∈ T, c z = 0 := by
  by_contra hcon
  push Not at hcon
  set T' := T.filter (fun z => c z ≠ 0) with hT'
  have hne : T'.Nonempty := by
    obtain ⟨z, hz, hz0⟩ := hcon
    exact ⟨z, by simp [hT', hz, hz0]⟩
  set M := T'.max' hne with hM
  have hMmem : M ∈ T' := Finset.max'_mem _ _
  have hM0 : c M ≠ 0 := (Finset.mem_filter.mp hMmem).2
  have hMT : M ∈ T := (Finset.mem_filter.mp hMmem).1
  have hzero : ∀ z ∈ T, M < z → c z = 0 := by
    intro z hz hlt
    by_contra hc
    have : z ∈ T' := by simp [hT', hz, hc]
    have := Finset.le_max' T' z this
    omega
  have hlim : Filter.Tendsto (fun u : ℝ => ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M)))
      Filter.atTop (nhds (c M)) := by
    have : c M = ∑ z ∈ T, (if z = M then c M else 0) := by simp [hMT]
    rw [this]
    refine tendsto_finsetSum _ fun z hz => ?_
    by_cases hzM : z = M
    · subst hzM; simp
    · rcases lt_or_gt_of_ne hzM with hlt | hgt
      · simp only [hzM, ite_false]
        have hneg : ((z:ℝ) - M) < 0 := by
          have : (z:ℝ) < M := by exact_mod_cast hlt
          linarith
        have h1 : Filter.Tendsto (fun u : ℝ => u * ((z:ℝ) - M)) Filter.atTop Filter.atBot :=
          Filter.Tendsto.atTop_mul_const_of_neg hneg Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (c z)
      · simp [hzM, hzero z hz hgt]
  have hzero' : ∀ u : ℝ, ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M)) = 0 := by
    intro u
    have : ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M)) =
        Real.exp (-(u * M)) * ∑ z ∈ T, c z * Real.exp (u * z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [this, h u, mul_zero]
  have hf : (fun u : ℝ => ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M))) = fun _ => 0 := funext hzero'
  rw [hf] at hlim
  exact hM0 (tendsto_nhds_unique hlim tendsto_const_nhds)

theorem symm_of_mgf_even (hs : ∀ z ∉ S, p z = 0) (h : ∀ u, mgf S p u = mgf S p (-u)) :
    ∀ z, p z = p (-z) := by
  classical
  set T : Finset ℤ := S ∪ S.image (fun z => -z) with hT
  have hsub : ∀ f : ℤ → ℝ, ∑ z ∈ S, p z * f z = ∑ z ∈ T, p z * f z := fun f =>
    Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hs z hz]; simp
  have key : ∀ u : ℝ, ∑ z ∈ T, (p z - p (-z)) * Real.exp (u * z) = 0 := by
    intro u
    have e1 := hsub (fun z => Real.exp (u * z))
    have e3 := hsub (fun z => Real.exp (-u * z))
    have h' := h u
    unfold mgf at h'
    simp only [sub_mul, Finset.sum_sub_distrib]
    have e4 : ∑ z ∈ T, p (-z) * Real.exp (u * z) = ∑ z ∈ T, p z * Real.exp (-u * z) := by
      have := sum_neg_T T (mem_symmHull S) (fun z => p (-z) * Real.exp (u * z))
      rw [← this]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [neg_neg, Int.cast_neg]
      ring_nf
    rw [e4, ← e1, ← e3]; linarith
  intro z
  by_cases hz : z ∈ T
  · exact sub_eq_zero.mp (coeff_eq_zero_of_exp_sum T (fun z => p z - p (-z)) key z hz)
  · have h1 : p z = 0 := hs z fun h => hz (Finset.mem_union_left _ h)
    have h2 : p (-z) = 0 := hs (-z) fun h' => hz (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-z, h', by simp⟩))
    rw [h1, h2]


theorem finite_zeros_of_eventually_ne
    (h : ∀ᶠ n in Filter.atTop, imbalance S p n ≠ 0) :
    {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  by_contra hc
  exact hN n (not_lt.mp hc) hn.2

/-- The analytic theorem of `ties.md` (proved as `hardStep`): a mean-zero, nonsymmetric bounded integer law
has eventually nonvanishing imbalance. -/
def HardStep : Prop :=
  ∀ (S : Finset ℤ) (p : ℤ → ℝ), (∀ z, 0 ≤ p z) → (∀ z ∉ S, p z = 0) → ∑ z ∈ S, p z = 1 →
    ∑ z ∈ S, z * p z = 0 → (∃ z, p z ≠ p (-z)) →
    ∀ᶠ n in Filter.atTop, imbalance S p n ≠ 0

/-- The mission statement, assuming the hard step. -/
theorem infinite_ties_of_hardStep (H : HardStep) (S : Finset ℤ) (p : ℤ → ℝ)
    (hn : ∀ z, 0 ≤ p z) (hs : ∀ z ∉ S, p z = 0) (ht : ∑ z ∈ S, p z = 1)
    (hi : {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Infinite) :
    (∀ z, p z = p (-z)) ∧ ∀ n : ℕ, 0 < n → imbalance S p n = 0 := by
  have hsymm : ∀ z, p z = p (-z) := by
    by_contra hc
    push Not at hc
    rcases lt_trichotomy (∑ z ∈ S, z * p z) 0 with hμ | hμ | hμ
    · exact hi (finite_zeros_of_eventually_ne
        ((eventually_imbalance_neg hn ht hμ).mono fun n h => h.ne))
    · exact hi (finite_zeros_of_eventually_ne (H S p hn hs ht hμ hc))
    · exact hi (finite_zeros_of_eventually_ne
        ((eventually_imbalance_pos hn ht hμ).mono fun n h => h.ne'))
  exact ⟨hsymm, fun n _ => imbalance_eq_zero_of_symm hs hsymm n⟩

end

end JeffriesDiceTournaments.Ties
