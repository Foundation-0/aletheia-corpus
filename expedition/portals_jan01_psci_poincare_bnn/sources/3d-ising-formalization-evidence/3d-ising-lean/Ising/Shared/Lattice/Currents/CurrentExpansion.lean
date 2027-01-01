import Ising.Shared.Lattice.Currents.CurrentDefs

/-!
# The random-current expansion of Ising correlations on a finite graph
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The partition function of currents with sources `A`: `Z_A = Σ_{∂n = A} w(n)`. -/
noncomputable def currentSum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V) : ℝ :=
  ∑' n : E → ℕ, Set.indicator {n : E → ℕ | currentSources E n = A} (currentWeight E J) n

/-- Every finite set of functions `ι → ℕ` lies in some box `{n | ∀ i, n i < N}`. -/
theorem exists_subset_piFinset_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : Finset (ι → ℕ)) : ∃ N : ℕ, t ⊆ Fintype.piFinset fun _ : ι ↦ Finset.range N := by
  refine ⟨t.sup (fun n ↦ Finset.univ.sup n) + 1, fun n hn ↦ ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact (Finset.le_sup (f := n) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun n : ι → ℕ ↦ Finset.univ.sup n) hn)

/-- A nonnegative product family `n ↦ ∏ i, f i (n i)` over `ι → ℕ` is summable when each
factor series is. -/
theorem summable_pi_prod_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ → ℝ)
    (hf0 : ∀ i k, 0 ≤ f i k) (hf : ∀ i, Summable (f i)) :
    Summable fun n : ι → ℕ ↦ ∏ i, f i (n i) := by
  refine summable_of_sum_le (c := ∏ i, ∑' k, f i k)
    (fun n ↦ Finset.prod_nonneg fun i _ ↦ hf0 i (n i)) fun t ↦ ?_
  obtain ⟨N, hN⟩ := exists_subset_piFinset_range t
  calc ∑ n ∈ t, ∏ i, f i (n i)
      ≤ ∑ n ∈ Fintype.piFinset fun _ : ι ↦ Finset.range N, ∏ i, f i (n i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun n _ _ ↦
          Finset.prod_nonneg fun i _ ↦ hf0 i (n i)
    _ = ∏ i, ∑ k ∈ Finset.range N, f i k := Finset.sum_prod_piFinset _ _
    _ ≤ ∏ i, ∑' k, f i k :=
        Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hf0 i k)
          fun i _ ↦ (hf i).sum_le_tsum _ fun k _ ↦ hf0 i k

/-- Product of finitely many absolutely convergent series, as one series over `ι → ℕ`. -/
theorem hasSum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ → ℝ) (s : ι → ℝ)
    (hf : Summable fun n : ι → ℕ ↦ ‖∏ i, f i (n i)‖) (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun n : ι → ℕ ↦ ∏ i, f i (n i)) (∏ i, s i) := by
  have hmono : Monotone fun N : ℕ ↦ Fintype.piFinset fun _ : ι ↦ Finset.range N :=
    fun a b hab ↦ Fintype.piFinset_subset _ _ fun _ ↦ Finset.range_subset_range.2 hab
  refine hasSum_of_subseq_of_summable hf (tendsto_atTop_finset_of_monotone hmono fun n ↦ ?_) ?_
  · obtain ⟨N, hN⟩ := exists_subset_piFinset_range ({n} : Finset (ι → ℕ))
    exact ⟨N, hN (Finset.mem_singleton_self n)⟩
  · simp_rw [Finset.sum_prod_piFinset]
    exact tendsto_finsetProd _ fun i _ ↦ (hs i).tendsto_sum_nat

/-- Spins are `±1`. -/
theorem abs_spin (S : Finset V) (x : V) : |spin S x| = 1 := by
  unfold spin
  split_ifs <;> simp

/-- Bond spins are `±1`. -/
theorem abs_pairSpin (S : Finset V) (e : Sym2 V) : |pairSpin S e| = 1 := by
  induction e using Sym2.ind with
  | _ x y => simp [pairSpin, abs_mul, abs_spin]

/-- A power of a bond spin on a non-diagonal bond inside `Vs` as a product of vertex spins. -/
theorem pairSpin_pow_eq_prod (Vs : Finset V) (S : Finset V) (z : Sym2 V) (hz : ¬ z.IsDiag)
    (hzV : ∀ v ∈ z, v ∈ Vs) (k : ℕ) :
    pairSpin S z ^ k = ∏ v ∈ Vs, spin S v ^ (if v ∈ z then k else 0) := by
  induction z using Sym2.ind with
  | _ x y =>
    rw [Sym2.mk_isDiag_iff] at hz
    have hx : x ∈ Vs := hzV x (Sym2.mem_mk_left x y)
    have hy : y ∈ Vs := hzV y (Sym2.mem_mk_right x y)
    simp only [pow_ite, pow_zero]
    rw [← Finset.prod_filter]
    have hfil : Vs.filter (fun v ↦ v ∈ s(x, y)) = {x, y} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl) <;> simp [hx, hy]
    rw [hfil, Finset.prod_pair hz, ← mul_pow]
    rfl

/-- `∏_e σ_e^{n_e} = ∏_v σ_v^{deg_n v}` when every bond joins two distinct vertices of `Vs`. -/
theorem prod_pairSpin_pow (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (S : Finset V) (n : E → ℕ) :
    ∏ e : E, pairSpin S e ^ n e =
      ∏ v ∈ Vs, spin S v ^ ∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [pairSpin_pow_eq_prod Vs S e (hE e e.2).1 (hE e e.2).2]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- Summing `∏_{v ∈ Vs} σ_v^{m v}` over all configurations gives `2^{|Vs|}` if every `m v` is
even and `0` otherwise. -/
theorem sum_powerset_prod_spin_pow_aux (Vs : Finset V) (m : V → ℕ) :
    ∑ S ∈ Vs.powerset, ∏ v ∈ Vs, spin S v ^ m v =
      if ∀ v ∈ Vs, Even (m v) then 2 ^ Vs.card else 0 := by
  have h : ∀ S ∈ Vs.powerset, ∏ v ∈ Vs, spin S v ^ m v = ∏ v ∈ S, (-1 : ℝ) ^ m v := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    simp only [spin, ite_pow, one_pow]
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hS]
  rw [Finset.sum_congr rfl h, ← Finset.prod_add_one]
  split_ifs with hm
  · rw [Finset.prod_congr rfl fun v hv ↦ by rw [(hm v hv).neg_one_pow], Finset.prod_const]
    norm_num
  · push Not at hm
    obtain ⟨v, hv, hodd⟩ := hm
    exact Finset.prod_eq_zero hv (by rw [hodd.neg_one_pow]; norm_num)

/-- `∂n = A` iff every vertex of `Vs` has even `deg_n v + 1[v ∈ A]`, when all bonds lie in `Vs`
and `A ⊆ Vs`. -/
theorem currentSources_eq_iff (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (A : Finset V) (hA : A ⊆ Vs) (n : E → ℕ) :
    currentSources E n = (A : Set V) ↔
      ∀ v ∈ Vs, Even ((∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e) +
        if v ∈ A then 1 else 0) := by
  rw [Set.ext_iff]
  constructor
  · intro h v _
    have hv := h v
    simp only [currentSources, Set.mem_ofPred_eq, Finset.mem_coe] at hv
    split_ifs with hvA
    · exact (hv.2 hvA).add_one
    · rw [add_zero]
      exact Nat.not_odd_iff_even.1 fun h' ↦ hvA (hv.1 h')
  · intro h v
    simp only [currentSources, Set.mem_ofPred_eq, Finset.mem_coe]
    by_cases hv : v ∈ Vs
    · have hev := h v hv
      split_ifs at hev with hvA
      · exact iff_of_true (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hev)) hvA
      · rw [add_zero] at hev
        exact iff_of_false (Nat.not_odd_iff_even.2 hev) hvA
    · have h0 : (∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e) = 0 :=
        Finset.sum_eq_zero fun e _ ↦
          Set.indicator_of_notMem (s := {e : E | v ∈ (e : Sym2 V)})
            (fun he ↦ hv (hE e e.2 v he)) _
      rw [h0]
      exact iff_of_false (by simp) fun h' ↦ hv (hA h')

omit [DecidableEq V] in
/-- Current weights are nonnegative for nonnegative couplings. -/
theorem currentWeight_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (n : E → ℕ) : 0 ≤ currentWeight E J n := by
  exact Finset.prod_nonneg fun e _ ↦ div_nonneg (pow_nonneg (hJ e e.2) _) (Nat.cast_nonneg _)

/-- The current weights are summable (their sum is `∏_e exp (J_e)`). -/
theorem summable_currentWeight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) : Summable (currentWeight E J) := by
  exact summable_pi_prod_of_nonneg (fun (e : E) (k : ℕ) ↦ J e ^ k / (k.factorial : ℝ))
    (fun e _ ↦ div_nonneg (pow_nonneg (hJ e e.2) _) (Nat.cast_nonneg _))
    fun e ↦ Real.summable_pow_div_factorial (J e)

omit [DecidableEq V] in
/-- `Z_A ≥ 0`. -/
theorem currentSum_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A : Set V) : 0 ≤ currentSum E J A := by
  exact tsum_nonneg fun n ↦
    Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg E J hJ n) n

/-- `Z_∅ > 0` (the zero current has no sources and weight `1`). -/
theorem currentSum_empty_pos (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e) :
    0 < currentSum E J ∅ := by
  have hs : Summable (Set.indicator {n : E → ℕ | currentSources E n = ∅} (currentWeight E J)) :=
    (summable_currentWeight E J hJ).indicator _
  have h0 : currentSources E (0 : E → ℕ) = ∅ := by
    ext v
    simp [currentSources]
  have hw : currentWeight E J 0 = 1 := by
    simp [currentWeight]
  calc (0 : ℝ) < 1 := one_pos
    _ = Set.indicator {n : E → ℕ | currentSources E n = ∅} (currentWeight E J) 0 := by
        rw [Set.indicator_of_mem (by exact h0), hw]
    _ ≤ currentSum E J ∅ := hs.le_tsum 0 fun n _ ↦
        Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg E J hJ n) n

/-- Random-current expansion: `Σ_σ σ_A exp(Σ_e J_e σ_e) = 2^{|V|} Z_A`. -/
theorem sum_prod_spin_mul_exp_eq (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A : Finset V) (hA : A ⊆ Vs) :
    ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e) =
      2 ^ Vs.card * currentSum E J (A : Set V) := by
  have hS : ∀ S ∈ Vs.powerset, HasSum
      (fun n : E → ℕ ↦ (∏ x ∈ A, spin S x) *
        (currentWeight E J n * ∏ e : E, pairSpin S e ^ n e))
      ((∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e)) := by
    intro S _
    refine HasSum.mul_left _ ?_
    have h := hasSum_pi_prod
      (fun (e : E) (k : ℕ) ↦ (J e * pairSpin S e) ^ k / (k.factorial : ℝ))
      (fun e : E ↦ Real.exp (J e * pairSpin S e)) ?_ ?_
    · rw [← Finset.sum_coe_sort E, Real.exp_sum]
      convert h using 1
      funext n
      simp only [currentWeight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [mul_pow]
      ring
    · refine (summable_currentWeight E J hJ).congr fun n ↦ ?_
      simp only [currentWeight, Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [abs_div, abs_pow, abs_mul, abs_pairSpin, mul_one, abs_of_nonneg (hJ e e.2),
        Nat.abs_cast]
    · intro e
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  have key : ∀ n : E → ℕ, ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) *
      (currentWeight E J n * ∏ e : E, pairSpin S e ^ n e) =
      2 ^ Vs.card * Set.indicator {n : E → ℕ | currentSources E n = A} (currentWeight E J) n := by
    intro n
    have hterm : ∀ S : Finset V, (∏ x ∈ A, spin S x) *
        (currentWeight E J n * ∏ e : E, pairSpin S e ^ n e) =
        currentWeight E J n * ∏ v ∈ Vs, spin S v ^
          ((∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e) +
            if v ∈ A then 1 else 0) := by
      intro S
      have hA' : ∏ x ∈ A, spin S x = ∏ v ∈ Vs, spin S v ^ (if v ∈ A then 1 else 0) := by
        simp only [pow_ite, pow_one, pow_zero]
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hA]
      rw [prod_pairSpin_pow Vs E hE S n, hA']
      simp_rw [pow_add, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.mul_sum, sum_powerset_prod_spin_pow_aux,
      Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, ← currentSources_eq_iff Vs E (fun e he ↦ (hE e he).2) A hA n]
    split_ifs <;> ring
  rw [← (hasSum_sum hS).tsum_eq, currentSum, ← tsum_mul_left]
  exact tsum_congr key

/-- Correlations as ratios of current sums: `⟨σ_A⟩ = Z_A / Z_∅`. -/
theorem graphGibbs_prod_spin_eq (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A : Finset V) (hA : A ⊆ Vs) :
    graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) =
      currentSum E J (A : Set V) / currentSum E J ∅ := by
  have h1 := sum_prod_spin_mul_exp_eq Vs E J hE hJ A hA
  have h0 := sum_prod_spin_mul_exp_eq Vs E J hE hJ ∅ (Finset.empty_subset _)
  simp only [Finset.prod_empty, one_mul, Finset.coe_empty] at h0
  rw [graphGibbs, h1, h0, mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]

/-- The double-current weights are summable (with any event). -/
theorem summable_doubleCurrent (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (T : Set ((E → ℕ) × (E → ℕ))) :
    Summable (Set.indicator T
      (fun p : (E → ℕ) × (E → ℕ) ↦ currentWeight E J p.1 * currentWeight E J p.2)) := by
  exact ((summable_currentWeight E J hJ).mul_of_nonneg (summable_currentWeight E J hJ)
    (fun n ↦ currentWeight_nonneg E J hJ n) fun n ↦ currentWeight_nonneg E J hJ n).indicator T

/-- Without an event, the double-current weight factorises: `W^{A,B}[true] = Z_A Z_B`. -/
theorem doubleCurrentWeight_true (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) :
    doubleCurrentWeight E J A B (fun _ ↦ True) = currentSum E J A * currentSum E J B := by
  have hw := summable_currentWeight E J hJ
  have hA : Summable (Set.indicator {n : E → ℕ | currentSources E n = A} (currentWeight E J)) :=
    hw.indicator _
  have hB : Summable (Set.indicator {n : E → ℕ | currentSources E n = B} (currentWeight E J)) :=
    hw.indicator _
  have h0 : ∀ C : Set V,
      0 ≤ Set.indicator {n : E → ℕ | currentSources E n = C} (currentWeight E J) :=
    fun C n ↦ Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg E J hJ n) n
  rw [currentSum, currentSum, hA.tsum_mul_tsum hB (hA.mul_of_nonneg hB (h0 A) (h0 B)),
    doubleCurrentWeight]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, and_true]
  split_ifs <;> simp_all

end Ising3D
