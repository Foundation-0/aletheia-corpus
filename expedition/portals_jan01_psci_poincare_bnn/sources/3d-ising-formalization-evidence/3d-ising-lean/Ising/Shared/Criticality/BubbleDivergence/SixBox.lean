import Ising.Shared.Criticality.BubbleDivergence.Lemma25
import Ising.Shared.Criticality.BubbleDivergence.LatticeDefs

/-!
# Bubble divergence, stage S8 (L6): the finite six-box inequality

For `n ≥ 1` and each of the six directions `k = (i, ε)`, let `Λ k ⊇ Λ_n` be a finite region
invariant under the reflection `R_k` in the plane `ε x_i = n`. Under the hypothesis
`φ_β(S) ≥ 1` for all `S ⊆ Λ_{n-1}` containing the origin,

`1 - Σ_k ⟨σ_0 σ_{R_k 0}⟩_{Λ k} ≤ β Σ_k Σ_{x ∈ Λ_{n-1}} Σ_{y ∼ x}
    (⟨σ_0 σ_x⟩_{Λ k} - ⟨σ_0 σ_{R_k x}⟩_{Λ k}) ⟨σ_y σ_{R_k y}⟩_{Λ k}`

(`bubble_sixbox_finite`, the finite form of Theorem 1.2 of Duminil-Copin–Panis; referee L6).

The six boxes carry six independent sourceless currents; no joint measure is needed, because the
inequality between the integrands is a sum of functions of one current each. Everything in this
file is proved (from the locked statements of the stages S5–S7):

* `bubble_avg_separable`: an inequality `c ≤ Σ_k h_k(ω_k)` valid for all tuples can be averaged
  coordinate by coordinate;
* `bubble_sixbox_pointwise` (deterministic): for six sets `T k` avoiding the six faces,
  `1 - Σ_k 1[0 ∉ T k] ≤ β Σ_k Σ_x Σ_y 1[0, x ∈ T k, y ∉ T k] ⟨σ_0 σ_x⟩_{T k ∩ Λ_{n-1}}`
  (the definition of `φ` on `S = ⋂_k T k` and Griffiths' inequality);
* `bubble_sixbox_integrand_eq`: for `T k = S_{Λ_n}(m_k)`, the random set of the current of the
  `k`-th box, the summands are the functionals of Lemma 2.4 and Lemma 2.5;
* `bubble_sixbox_marginal`: the mean of the integrand of one box, by `bubble_mean_connH`
  (Lemma 2.4) and `bubble_lemma25` (Lemma 2.5) in the reflection structure `bubble_boxRS`.
-/

open Filter Topology

namespace Ising3D

/-! ### Averaging a separable inequality -/

/-- Averaging a lower bound in one coordinate: if `d ≤ h ω` for all `ω`, then `d ≤ E[h]` for the
normalised nonnegative summable weight `p`. -/
theorem bubble_avg_one {Ω : Type*} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hps : Summable p)
    (hZ : 0 < ∑' ω, p ω) (h : Ω → ℝ) (C : ℝ) (hC : ∀ ω, |h ω| ≤ C) (d : ℝ)
    (hd : ∀ ω, d ≤ h ω) : d ≤ (∑' ω, p ω * h ω) / ∑' ω, p ω := by
  have hs : Summable fun ω ↦ p ω * h ω := by
    refine Summable.of_norm_bounded (hps.mul_right C) fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp ω)]
    exact mul_le_mul_of_nonneg_left (hC ω) (hp ω)
  rw [le_div_iff₀ hZ, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun ω ↦ by nlinarith [hp ω, hd ω]) (hps.mul_left d) hs

/-- **Averaging a separable inequality.** If `c ≤ Σ_k h_k(ω_k)` for every tuple `ω`, then
`c ≤ Σ_k E_k[h_k]` for the normalised weights `p_k` (no product measure is needed). -/
theorem bubble_avg_separable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (p : ∀ k, Ω k → ℝ) (hp : ∀ k ω, 0 ≤ p k ω) (hps : ∀ k, Summable (p k))
    (hZ : ∀ k, 0 < ∑' ω, p k ω) (h : ∀ k, Ω k → ℝ) (C : ℝ) (hC : ∀ k ω, |h k ω| ≤ C) (c : ℝ)
    (hpt : ∀ ω : ∀ k, Ω k, c ≤ ∑ k, h k (ω k)) :
    c ≤ ∑ k, (∑' ω, p k ω * h k ω) / ∑' ω, p k ω := by
  classical
  have hne : ∀ k, Nonempty (Ω k) := by
    intro k
    by_contra hk
    rw [not_nonempty_iff] at hk
    have h0 := hZ k
    rw [tsum_empty] at h0
    exact lt_irrefl 0 h0
  have key : ∀ s : Finset ι, ∀ ω : ∀ k, Ω k,
      c ≤ ∑ k ∈ s, (∑' a, p k a * h k a) / ∑' a, p k a + ∑ k ∈ sᶜ, h k (ω k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ω
      simpa using hpt ω
    | insert j s hj ih =>
      intro ω
      have hjc : j ∉ (insert j s)ᶜ := by simp
      have hcompl : sᶜ = insert j (insert j s)ᶜ := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          simp [hj]
        · simp [hkj]
      have h1 : ∀ a : Ω j,
          c - ∑ k ∈ s, (∑' a, p k a * h k a) / ∑' a, p k a -
            ∑ k ∈ (insert j s)ᶜ, h k (ω k) ≤ h j a := by
        intro a
        have h2 := ih (Function.update ω j a)
        rw [hcompl, Finset.sum_insert hjc, Function.update_self] at h2
        have e : ∑ k ∈ (insert j s)ᶜ, h k (Function.update ω j a k) =
            ∑ k ∈ (insert j s)ᶜ, h k (ω k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j := by
            rintro rfl
            exact hjc hk
          rw [Function.update_of_ne hkj]
        rw [e] at h2
        linarith
      have h3 := bubble_avg_one (p j) (hp j) (hps j) (hZ j) (h j) C (hC j) _ h1
      rw [Finset.sum_insert hj]
      linarith
  have hfin := key Finset.univ fun k ↦ Classical.choice (hne k)
  simpa using hfin

/-! ### The pointwise inequality -/

/-- **The pointwise six-box inequality.** Let `T k`, for the six directions `k`, be finite sets
of sites with `ε x_i < n` on `T k`. Then, under the hypothesis on `φ_β`,
`1 - Σ_k 1[0 ∉ T k] ≤ β Σ_k Σ_{x ∈ Λ_{n-1}} Σ_{y ∼ x}
    1[0 ∈ T k, x ∈ T k, y ∉ T k] ⟨σ_0 σ_x⟩_{T k ∩ Λ_{n-1}}`. -/
theorem bubble_sixbox_pointwise (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n)
    (hφ : ∀ S : Finset Site, S ⊆ cube (n - 1) → (0 : Site) ∈ S → 1 ≤ bubblePhi β S)
    (T : Fin 3 × Bool → Finset Site)
    (hface : ∀ k, ∀ z ∈ T k, bubbleSign k.2 * z k.1 < n) :
    1 - ∑ k, (if (0 : Site) ∈ T k then (0 : ℝ) else 1) ≤
      β * ∑ k, ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
        if (0 : Site) ∈ T k ∧ x ∈ T k ∧ y ∉ T k then
          gibbs (T k ∩ cube (n - 1)) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x)
        else 0 := by
  classical
  have h0c : (0 : Site) ∈ cube (n - 1) := by
    rw [mem_cube_iff_abs_le]
    intro d
    simp
  -- the summands are nonnegative
  have htnn : ∀ k, ∀ x ∈ cube (n - 1), ∀ y : Site, (0 : ℝ) ≤
      if (0 : Site) ∈ T k ∧ x ∈ T k ∧ y ∉ T k then
        gibbs (T k ∩ cube (n - 1)) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x)
      else 0 := by
    intro k x hx y
    split_ifs with h
    · exact bubble_gibbs_pair_nonneg β hβ (Finset.mem_inter.2 ⟨h.1, h0c⟩)
        (Finset.mem_inter.2 ⟨h.2.1, hx⟩)
    · exact le_rfl
  -- a site of all six sets lies in the smaller cube
  have hcube : ∀ z : Site, (∀ k, z ∈ T k) → z ∈ cube (n - 1) := by
    intro z hz
    rw [mem_cube_iff_abs_le]
    intro d
    have h1 := hface (d, true) z (hz _)
    have h2 := hface (d, false) z (hz _)
    simp only [bubbleSign, ↓reduceIte, one_mul, Bool.false_eq_true, neg_mul] at h1 h2
    rw [abs_le]
    have h3 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [h3]
    constructor <;> omega
  have hRnn : 0 ≤ β * ∑ k, ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
      if (0 : Site) ∈ T k ∧ x ∈ T k ∧ y ∉ T k then
        gibbs (T k ∩ cube (n - 1)) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x)
      else 0 :=
    mul_nonneg hβ (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun x hx ↦
      Finset.sum_nonneg fun y _ ↦ htnn k x hx y)
  by_cases hall : ∀ k, (0 : Site) ∈ T k
  · have hL : ∑ k, (if (0 : Site) ∈ T k then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
    rw [hL, sub_zero]
    set S : Finset Site := (cube (n - 1)).filter fun z ↦ ∀ k, z ∈ T k with hS
    have hSc : S ⊆ cube (n - 1) := Finset.filter_subset _ _
    have h0S : (0 : Site) ∈ S := Finset.mem_filter.2 ⟨h0c, hall⟩
    refine (hφ S hSc h0S).trans ?_
    unfold bubblePhi
    refine mul_le_mul_of_nonneg_left ?_ hβ
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hSc fun u hu _ ↦
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun y _ ↦ htnn k u hu y)
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun y hy ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y _ _ ↦
        Finset.sum_nonneg fun k _ ↦ htnn k u (hSc hu) y)
    have hyS := (Finset.mem_sdiff.1 hy).2
    have huS := Finset.mem_filter.1 hu
    obtain ⟨k₁, hk₁⟩ : ∃ k, y ∉ T k := by
      by_contra hcon
      push Not at hcon
      exact hyS (Finset.mem_filter.2 ⟨hcube y hcon, hcon⟩)
    have hsub : S ⊆ T k₁ ∩ cube (n - 1) := fun z hz ↦
      Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hz).2 k₁, hSc hz⟩
    refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ htnn k u (hSc hu) y)
      (Finset.mem_univ k₁))
    simp only [hall k₁, huS.2 k₁, hk₁, not_false_eq_true, and_self, ↓reduceIte]
    exact bubble_gibbs_pair_mono β hβ hsub h0S hu
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have h1 : (1 : ℝ) ≤ ∑ k, (if (0 : Site) ∈ T k then (0 : ℝ) else 1) := by
      have h2 := Finset.single_le_sum (f := fun k ↦ if (0 : Site) ∈ T k then (0 : ℝ) else 1)
        (fun k _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k₀)
      simpa [hk₀] using h2
    linarith
/-! ### Linearity of the sourceless current mean and the marginal of one box -/

section Generic

variable {V : Type*} [DecidableEq V]

/-- The sourceless current mean is additive on bounded functionals. -/
theorem bubble_avg_mean_add (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (F G : (E → ℕ) → ℝ) (C D : ℝ) (hF : ∀ n, |F n| ≤ C) (hG : ∀ n, |G n| ≤ D) :
    bubbleMean E J (fun n ↦ F n + G n) = bubbleMean E J F + bubbleMean E J G := by
  rw [bubbleMean, bubbleCurrentExp_add E J hJ ∅ F G C D hF hG, add_div, bubbleMean, bubbleMean]

omit [DecidableEq V] in
/-- The sourceless current mean commutes with multiplication by a constant. -/
theorem bubble_avg_mean_const_mul (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (c : ℝ)
    (F : (E → ℕ) → ℝ) : bubbleMean E J (fun n ↦ c * F n) = c * bubbleMean E J F := by
  rw [bubbleMean, bubbleCurrentExp_const_mul, mul_div_assoc, bubbleMean]

/-- The sourceless current mean commutes with finite sums of bounded functionals. -/
theorem bubble_avg_mean_finset_sum {ι : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (s : Finset ι) (F : ι → (E → ℕ) → ℝ) (C : ℝ)
    (hF : ∀ i ∈ s, ∀ n, |F i n| ≤ C) :
    bubbleMean E J (fun n ↦ ∑ i ∈ s, F i n) = ∑ i ∈ s, bubbleMean E J (F i) := by
  rw [bubbleMean, bubbleCurrentExp_finset_sum E J hJ ∅ s F C hF, Finset.sum_div]
  rfl

/-- The sourceless current mean commutes with finite double sums of bounded functionals. -/
theorem bubble_avg_mean_sum_sum {ι κ : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (s : Finset ι) (N : ι → Finset κ) (F : ι → κ → (E → ℕ) → ℝ) (C : ℝ)
    (hF : ∀ i j n, |F i j n| ≤ C) :
    bubbleMean E J (fun n ↦ ∑ i ∈ s, ∑ j ∈ N i, F i j n) =
      ∑ i ∈ s, ∑ j ∈ N i, bubbleMean E J (F i j) := by
  have e : (fun n ↦ ∑ i ∈ s, ∑ j ∈ N i, F i j n) =
      fun n ↦ ∑ q ∈ s.sigma N, F q.1 q.2 n := by
    funext n
    exact Finset.sum_sigma' s N fun i j ↦ F i j n
  rw [e, bubble_avg_mean_finset_sum E J hJ (s.sigma N) (fun q ↦ F q.1 q.2) C
    (fun q _ n ↦ hF q.1 q.2 n), Finset.sum_sigma']

omit [DecidableEq V] in
/-- The mean of a functional as a ratio of sums against the sourceless current weight. -/
theorem bubble_avg_mean_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (F : (E → ℕ) → ℝ) :
    (∑' m : E → ℕ, Set.indicator {m : E → ℕ | currentSources E m = ∅} (currentWeight E J) m *
        F m) /
      ∑' m : E → ℕ, Set.indicator {m : E → ℕ | currentSources E m = ∅} (currentWeight E J) m =
      bubbleMean E J F := by
  classical
  unfold bubbleMean bubbleCurrentExp currentSum
  congr 1
  refine tsum_congr fun m ↦ ?_
  by_cases hm : currentSources E m = ∅ <;>
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, ↓reduceIte, zero_mul]

/-- The integrand of the six-box inequality in one box is bounded. -/
theorem bubble_sixbox_abs_le (E : Finset (Sym2 V)) (θ : V → V) (L H U : Finset V) (β : ℝ)
    (o : V) (s : Finset V) (N : V → Finset V) (m : E → ℕ) :
    |Set.indicator {m : E → ℕ | bubbleConnH E θ L H m o} (fun _ ↦ (1 : ℝ)) m +
        β * ∑ x ∈ s, ∑ y ∈ N x, bubbleLocalCorr E θ L H U β o x y m| ≤
      1 + |β| * ∑ x ∈ s, ∑ _y ∈ N x, (1 : ℝ) := by
  classical
  have h1 : |Set.indicator {m : E → ℕ | bubbleConnH E θ L H m o} (fun _ ↦ (1 : ℝ)) m| ≤ 1 := by
    rw [Set.indicator_apply]
    split_ifs <;> simp
  have h2 : |∑ x ∈ s, ∑ y ∈ N x, bubbleLocalCorr E θ L H U β o x y m| ≤
      ∑ x ∈ s, ∑ _y ∈ N x, (1 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦
        abs_bubbleLocalCorr_le_one E θ L H U β o x y m))
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg β)

/-- **The marginal of one box**, generic form: in a reflection structure, the mean of
`1[o ↔ H] + β Σ_{x ∈ s} Σ_{y ∈ N x} 1[o, x ∈ S_U, y ↔ H] ⟨σ_o σ_x⟩_{S_U}` is bounded by
Lemma 2.4 and Lemma 2.5. -/
theorem bubble_sixbox_mean_le {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
    {L H : Finset V} (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (U : Finset V)
    (hU : U ⊆ L) (o : V) (ho : o ∈ L) (s : Finset V) (hs : s ⊆ L) (N : V → Finset V)
    (hN : ∀ x ∈ s, N x ⊆ L ∪ H) :
    (∑' m : E → ℕ, Set.indicator {m : E → ℕ | currentSources E m = ∅}
          (currentWeight E fun _ ↦ β) m *
        (Set.indicator {m : E → ℕ | bubbleConnH E θ L H m o} (fun _ ↦ (1 : ℝ)) m +
          β * ∑ x ∈ s, ∑ y ∈ N x, bubbleLocalCorr E θ L H U β o x y m)) /
      ∑' m : E → ℕ, Set.indicator {m : E → ℕ | currentSources E m = ∅}
        (currentWeight E fun _ ↦ β) m ≤
      graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S o * spin S (θ o)) +
        β * ∑ x ∈ s, ∑ y ∈ N x,
          (graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S o * spin S x) -
              graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S o * spin S (θ x))) *
            graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S y * spin S (θ y)) := by
  classical
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hF : ∀ m : E → ℕ,
      |Set.indicator {m : E → ℕ | bubbleConnH E θ L H m o} (fun _ ↦ (1 : ℝ)) m| ≤ 1 := by
    intro m
    rw [Set.indicator_apply]
    split_ifs <;> simp
  have hG : ∀ m : E → ℕ, |β * ∑ x ∈ s, ∑ y ∈ N x, bubbleLocalCorr E θ L H U β o x y m| ≤
      |β| * ∑ x ∈ s, ∑ _y ∈ N x, (1 : ℝ) := by
    intro m
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ ↦ abs_bubbleLocalCorr_le_one E θ L H U β o x y m)))
      (abs_nonneg β)
  rw [bubble_avg_mean_eq E (fun _ ↦ β),
    bubble_avg_mean_add E (fun _ ↦ β) hJ _ _ 1 _ hF hG,
    bubble_avg_mean_const_mul,
    bubble_avg_mean_sum_sum E (fun _ ↦ β) hJ s N (fun x y ↦ bubbleLocalCorr E θ L H U β o x y) 1
      (fun x y m ↦ abs_bubbleLocalCorr_le_one E θ L H U β o x y m),
    bubble_mean_connH hRS β hβ o ho]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ)
  exact Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
    bubble_lemma25 hRS β hβ U hU o x y ho (hs hx) (hN x hx hy)

/-- The indicator of `o ∉ S_U(n)` is the indicator of `o ↔ H`, for `o ∈ U`. -/
theorem bubble_sixbox_ite_conn (E : Finset (Sym2 V)) (θ : V → V) (L H U : Finset V)
    (m : E → ℕ) {o : V} (ho : o ∈ U) :
    (if o ∈ bubbleFree E θ L H U m then (0 : ℝ) else 1) =
      Set.indicator {m : E → ℕ | bubbleConnH E θ L H m o} (fun _ ↦ (1 : ℝ)) m := by
  classical
  by_cases hc : bubbleConnH E θ L H m o
  · have hnot : o ∉ bubbleFree E θ L H U m := fun h ↦ (mem_bubbleFree.1 h).2 hc
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hnot, hc, ↓reduceIte]
  · have hmem : o ∈ bubbleFree E θ L H U m := mem_bubbleFree.2 ⟨ho, hc⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hmem, hc, ↓reduceIte]

end Generic

/-! ### The lattice boxes -/

/-- The summand of the pointwise six-box inequality is the functional of Lemma 2.5. -/
theorem bubble_sixbox_ite_localCorr (β : ℝ) {Λ : Finset Site} (θ : Site → Site)
    (L H : Finset Site) {U U' : Finset Site} (hU : U' ⊆ U) (hUΛ : U ⊆ Λ)
    (m : latticeEdges Λ → ℕ) {o x y : Site} (ho : o ∈ U') (hx : x ∈ U') (hy : y ∈ U) :
    (if o ∈ bubbleFree (latticeEdges Λ) θ L H U m ∧ x ∈ bubbleFree (latticeEdges Λ) θ L H U m ∧
        y ∉ bubbleFree (latticeEdges Λ) θ L H U m then
      gibbs (bubbleFree (latticeEdges Λ) θ L H U m ∩ U') (fun _ ↦ β) 0
        (fun S ↦ spin S o * spin S x)
    else 0) = bubbleLocalCorr (latticeEdges Λ) θ L H U' β o x y m := by
  classical
  have hsub : bubbleFree (latticeEdges Λ) θ L H U' m ⊆ Λ :=
    (bubbleFree_subset _ _ _ _ _ _).trans (hU.trans hUΛ)
  have hiff : (o ∈ bubbleFree (latticeEdges Λ) θ L H U m ∧
      x ∈ bubbleFree (latticeEdges Λ) θ L H U m ∧
        y ∉ bubbleFree (latticeEdges Λ) θ L H U m) ↔
      (o ∈ bubbleFree (latticeEdges Λ) θ L H U' m ∧
        x ∈ bubbleFree (latticeEdges Λ) θ L H U' m ∧
          bubbleConnH (latticeEdges Λ) θ L H m y) := by
    simp only [mem_bubbleFree, ho, hx, hy, hU ho, hU hx, true_and, not_not]
  rw [bubbleFree_inter _ _ _ _ hU m, gibbs_eq_graphGibbs_bubbleInduced hsub, bubbleLocalCorr,
    Set.indicator_apply]
  exact if_congr hiff rfl rfl

/-- The random set of the cube `Λ_n` avoids the reflection plane `ε x_i = n`. -/
theorem bubble_sixbox_face (k : Fin 3 × Bool) (n : ℕ) {Λ : Finset Site} (hΛ : cube n ⊆ Λ)
    (m : latticeEdges Λ → ℕ) :
    ∀ z ∈ bubbleFree (latticeEdges Λ) (bubbleRefl k n) (bubbleLeft k n Λ) (bubblePlane k n Λ)
      (cube n) m, bubbleSign k.2 * z k.1 < n := by
  intro z hz
  rw [mem_bubbleFree] at hz
  rcases Finset.mem_union.1 (cube_subset_bubbleLeft_union_bubblePlane k n hΛ hz.1) with h | h
  · exact (Finset.mem_filter.1 h).2
  · exact absurd (bubbleConnH_of_mem _ _ _ m h) hz.2

/-- The origin belongs to every centred cube. -/
theorem bubble_sixbox_zero_mem_cube (n : ℕ) : (0 : Site) ∈ cube n := by
  rw [mem_cube_iff_abs_le]
  intro d
  simp

/-- **The integrand of one box**: the functional of the current of one box that is averaged in
the six-box inequality is the summand of the pointwise inequality for the random set
`T = S_{Λ_n}(m)`. -/
theorem bubble_sixbox_integrand_eq (β : ℝ) {Λ : Finset Site} (θ : Site → Site)
    (L H : Finset Site) {n : ℕ} (hn : 1 ≤ n) (hΛ : cube n ⊆ Λ) (m : latticeEdges Λ → ℕ) :
    Set.indicator {m : latticeEdges Λ → ℕ | bubbleConnH (latticeEdges Λ) θ L H m 0}
          (fun _ ↦ (1 : ℝ)) m +
        β * ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
          bubbleLocalCorr (latticeEdges Λ) θ L H (cube (n - 1)) β 0 x y m =
      (if (0 : Site) ∈ bubbleFree (latticeEdges Λ) θ L H (cube n) m then (0 : ℝ) else 1) +
        β * ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
          if (0 : Site) ∈ bubbleFree (latticeEdges Λ) θ L H (cube n) m ∧
              x ∈ bubbleFree (latticeEdges Λ) θ L H (cube n) m ∧
              y ∉ bubbleFree (latticeEdges Λ) θ L H (cube n) m then
            gibbs (bubbleFree (latticeEdges Λ) θ L H (cube n) m ∩ cube (n - 1)) (fun _ ↦ β) 0
              (fun S ↦ spin S 0 * spin S x)
          else 0 := by
  have hsub : cube (n - 1) ⊆ cube n := cube_subset_cube (Nat.sub_le n 1)
  refine congrArg₂ (· + ·) (bubble_sixbox_ite_conn (latticeEdges Λ) θ L H (cube n) m
    (bubble_sixbox_zero_mem_cube n)).symm (congrArg (β * ·)
      (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_))
  have hy' : y ∈ cube n := by
    have h1 := bubbleNbrs_subset_cube hx hy
    rwa [Nat.sub_add_cancel hn] at h1
  exact (bubble_sixbox_ite_localCorr β θ L H hsub hΛ m (bubble_sixbox_zero_mem_cube (n - 1))
    hx hy').symm

/-- **The marginal of one lattice box**: the mean of the integrand of one box is bounded by the
term of that box in the six-box inequality. -/
theorem bubble_sixbox_marginal (β : ℝ) (hβ : 0 ≤ β) {Λ : Finset Site} {θ : Site → Site}
    {L H : Finset Site} (hRS : BubbleRS Λ (latticeEdges Λ) θ L H) (U : Finset Site)
    (hU : U ⊆ L) (ho : (0 : Site) ∈ L) (N : Site → Finset Site) (hN : ∀ x ∈ U, N x ⊆ L ∪ H) :
    (∑' m : latticeEdges Λ → ℕ,
        Set.indicator {m : latticeEdges Λ → ℕ | currentSources (latticeEdges Λ) m = ∅}
          (currentWeight (latticeEdges Λ) fun _ ↦ β) m *
        (Set.indicator {m : latticeEdges Λ → ℕ | bubbleConnH (latticeEdges Λ) θ L H m 0}
            (fun _ ↦ (1 : ℝ)) m +
          β * ∑ x ∈ U, ∑ y ∈ N x, bubbleLocalCorr (latticeEdges Λ) θ L H U β 0 x y m)) /
      ∑' m : latticeEdges Λ → ℕ,
        Set.indicator {m : latticeEdges Λ → ℕ | currentSources (latticeEdges Λ) m = ∅}
          (currentWeight (latticeEdges Λ) fun _ ↦ β) m ≤
      gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S (θ 0)) +
        β * ∑ x ∈ U, ∑ y ∈ N x,
          (gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) -
              gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S (θ x))) *
            gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S y * spin S (θ y)) := by
  have e : ∀ A : Finset Site → ℝ,
      gibbs Λ (fun _ ↦ β) 0 A = graphGibbs Λ (latticeEdges Λ) (fun _ ↦ β) A :=
    fun A ↦ gibbs_eq_graphGibbs Λ β A
  simp only [e]
  exact bubble_sixbox_mean_le hRS β hβ U hU 0 ho U hU N hN

/-- **The finite six-box inequality** (referee L6; the finite form of Theorem 1.2). -/
theorem bubble_sixbox_finite (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n)
    (hφ : ∀ S : Finset Site, S ⊆ cube (n - 1) → (0 : Site) ∈ S → 1 ≤ bubblePhi β S)
    (Λ : Fin 3 × Bool → Finset Site) (hΛ : ∀ k, cube n ⊆ Λ k)
    (hsym : ∀ k, ∀ x ∈ Λ k, bubbleRefl k n x ∈ Λ k) :
    1 - ∑ k, gibbs (Λ k) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S (bubbleRefl k n 0)) ≤
      β * ∑ k, ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
        (gibbs (Λ k) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) -
            gibbs (Λ k) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S (bubbleRefl k n x))) *
          gibbs (Λ k) (fun _ ↦ β) 0 (fun S ↦ spin S y * spin S (bubbleRefl k n y)) := by
  have hJ : ∀ k, ∀ e ∈ latticeEdges (Λ k), (0 : ℝ) ≤ (fun _ : Sym2 Site ↦ β) e :=
    fun _ _ _ ↦ hβ
  have havg := bubble_avg_separable
    (Ω := fun k : Fin 3 × Bool ↦ (latticeEdges (Λ k) → ℕ))
    (fun k ↦ Set.indicator
      {m : latticeEdges (Λ k) → ℕ | currentSources (latticeEdges (Λ k)) m = ∅}
      (currentWeight (latticeEdges (Λ k)) fun _ ↦ β))
    (fun k m ↦ Set.indicator_nonneg
      (fun m _ ↦ currentWeight_nonneg (latticeEdges (Λ k)) (fun _ ↦ β) (hJ k) m) m)
    (fun k ↦ (summable_currentWeight (latticeEdges (Λ k)) (fun _ ↦ β) (hJ k)).indicator _)
    (fun k ↦ currentSum_empty_pos (latticeEdges (Λ k)) (fun _ ↦ β) (hJ k))
    (fun k m ↦ Set.indicator {m : latticeEdges (Λ k) → ℕ | bubbleConnH (latticeEdges (Λ k))
          (bubbleRefl k n) (bubbleLeft k n (Λ k)) (bubblePlane k n (Λ k)) m 0}
          (fun _ ↦ (1 : ℝ)) m +
        β * ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
          bubbleLocalCorr (latticeEdges (Λ k)) (bubbleRefl k n) (bubbleLeft k n (Λ k))
            (bubblePlane k n (Λ k)) (cube (n - 1)) β 0 x y m)
    (1 + |β| * ∑ x ∈ cube (n - 1), ∑ _y ∈ bubbleNbrs x, (1 : ℝ))
    (fun k m ↦ bubble_sixbox_abs_le (latticeEdges (Λ k)) (bubbleRefl k n)
      (bubbleLeft k n (Λ k)) (bubblePlane k n (Λ k)) (cube (n - 1)) β 0 (cube (n - 1))
      bubbleNbrs m)
    1 ?_
  · have hk := fun k : Fin 3 × Bool ↦ bubble_sixbox_marginal β hβ
      (bubble_boxRS k n (Λ k) (hsym k)) (cube (n - 1)) (cube_pred_subset_bubbleLeft k hn (hΛ k))
      (zero_mem_bubbleLeft k hn (hΛ k (bubble_sixbox_zero_mem_cube n))) bubbleNbrs
      (fun x hx ↦ by
        have h1 := bubbleNbrs_subset_cube hx
        rw [Nat.sub_add_cancel hn] at h1
        exact h1.trans (cube_subset_bubbleLeft_union_bubblePlane k n (hΛ k)))
    have hsum := havg.trans (Finset.sum_le_sum fun k _ ↦ hk k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
  · intro ω
    have hpw := bubble_sixbox_pointwise β hβ n hn hφ
      (fun k ↦ bubbleFree (latticeEdges (Λ k)) (bubbleRefl k n) (bubbleLeft k n (Λ k))
        (bubblePlane k n (Λ k)) (cube n) (ω k))
      (fun k ↦ bubble_sixbox_face k n (hΛ k) (ω k))
    have hterm := fun k : Fin 3 × Bool ↦ bubble_sixbox_integrand_eq β (bubbleRefl k n)
      (bubbleLeft k n (Λ k)) (bubblePlane k n (Λ k)) hn (hΛ k) (ω k)
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith

end Ising3D
