import Ising.Shared.Lattice.GibbsStates.GibbsInfContinuity
import Ising.Shared.Lattice.Graphs.EvenDirCount

/-!
# The `β`-derivative of an infinite-volume bond expectation below the critical coupling
-/

open Filter Topology

namespace Ising3D

/-- The infinite-volume covariance of two bond variables. -/
noncomputable def bondCovInf (β : ℝ) (b b' : Bond) : ℝ :=
  gibbsInf β (fun S ↦ bondSpin b S * bondSpin b' S) -
    gibbsInf β (bondSpin b) * gibbsInf β (bondSpin b')

/-- Bond covariances are non-negative (second Griffiths inequality). -/
theorem bondCovInf_nonneg {β : ℝ} (hβ : 0 ≤ β) (b b' : Bond) : 0 ≤ bondCovInf β b b' := by
  rw [bondCovInf, sub_nonneg]
  exact gibbsInf_pair_mul_pair_le β hβ (bond_fst_ne_snd b) (bond_fst_ne_snd b')

/-- The two ends of a bond. -/
def bondEnds (b : Bond) : Finset Site := {b.1, b.1 + unitVec b.2}

/-- A bond variable is the spin product over the two ends of the bond. -/
theorem bondSpin_eq_prod_ends (b : Bond) (S : Finset Site) :
    bondSpin b S = ∏ x ∈ bondEnds b, spin S x := by
  rw [bondEnds, Finset.prod_pair (bond_fst_ne_snd b)]
  rfl

/-- Finite-volume expectations of spin products lie in `[-1, 1]`. -/
theorem abs_gibbs_le_one_of_eq_prod {Λ : Finset Site} {s : ℝ} {A : Finset Site → ℝ}
    (hA : ∃ T : Finset Site, ∀ S, A S = ∏ y ∈ T, spin S y) :
    |gibbs Λ (fun _ ↦ s) 0 A| ≤ 1 := by
  obtain ⟨T, hT⟩ := hA
  obtain rfl : A = fun S ↦ ∏ y ∈ T, spin S y := funext hT
  rw [gibbs_eq_graphGibbs]
  exact abs_graphGibbs_prod_spin_le_one _ _ _ T

/-- The covariance of two bond variables in the cube `[-n, n]³` at coupling `s`. -/
noncomputable def cubeBondCov (n : ℕ) (s : ℝ) (b₀ b : Bond) : ℝ :=
  gibbs (cube n) (fun _ ↦ s) 0 (fun S ↦ bondSpin b₀ S * bondSpin b S) -
    gibbs (cube n) (fun _ ↦ s) 0 (bondSpin b₀) * gibbs (cube n) (fun _ ↦ s) 0 (bondSpin b)

/-- Finite-volume expectations are continuous in the coupling. -/
theorem continuous_gibbs_coupling (Λ : Finset Site) (A : Finset Site → ℝ) :
    Continuous fun s : ℝ ↦ gibbs Λ (fun _ ↦ s) 0 A :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_gibbs Λ A s).continuousAt

/-- Finite-volume bond covariances are continuous in the coupling. -/
theorem continuous_cubeBondCov (n : ℕ) (b₀ b : Bond) :
    Continuous fun s : ℝ ↦ cubeBondCov n s b₀ b :=
  (continuous_gibbs_coupling _ _).sub
    ((continuous_gibbs_coupling _ _).mul (continuous_gibbs_coupling _ _))

/-- Second Griffiths inequality for two bonds of a cube. -/
theorem cubeBondCov_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s) {b₀ b : Bond}
    (hb₀ : bondEnds b₀ ⊆ cube n) (hb : b ∈ bonds (cube n)) : 0 ≤ cubeBondCov n s b₀ b := by
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb
  have key := graphGibbs_prod_spin_mul_le (cube n) (latticeEdges (cube n)) (fun _ ↦ s)
    (latticeEdges_valid _) (fun _ _ ↦ hs) (bondEnds b₀) hb₀ b.1 (b.1 + unitVec b.2) hb.1 hb.2
    (bond_fst_ne_snd b)
  simp only [← bondSpin_eq_prod_ends] at key
  rw [cubeBondCov, sub_nonneg]
  simp only [gibbs_eq_graphGibbs]
  exact key

/-- Finite-volume bond covariances are at most `2`. -/
theorem cubeBondCov_le_two (n : ℕ) (s : ℝ) (b₀ b : Bond) : cubeBondCov n s b₀ b ≤ 2 := by
  have key : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → x - y * z ≤ 2 := by
    intro x y z hx hy hz
    have hyz : |y * z| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg y, abs_nonneg z]
    obtain ⟨_, _⟩ := abs_le.1 hx
    obtain ⟨_, _⟩ := abs_le.1 hyz
    linarith
  exact key _ _ _
    (abs_gibbs_le_one_of_eq_prod (A := fun S ↦ bondSpin b₀ S * bondSpin b S)
      (exists_prod_spin_pair_mul_pair _ _ _ _))
    (abs_gibbs_le_one_of_eq_prod (A := bondSpin b₀) (exists_prod_spin_pair _ _))
    (abs_gibbs_le_one_of_eq_prod (A := bondSpin b) (exists_prod_spin_pair _ _))

/-- A summable majorant of the covariances of the bond `b₀` with the bonds `b`, uniform in the
volume and in the coupling `s ≤ β₂`. -/
noncomputable def bondCovMajorant (β₂ : ℝ) (b₀ b : Bond) : ℝ :=
  (if b.1 ∈ bondEnds b₀ ∨ b.1 + unitVec b.2 ∈ bondEnds b₀ then 2 else 0) +
    ∑ c ∈ bondEnds b₀, twoPoint β₂ (b.1 - c)

/-- The majorant is non-negative. -/
theorem bondCovMajorant_nonneg {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (b₀ b : Bond) :
    0 ≤ bondCovMajorant β₂ b₀ b := by
  unfold bondCovMajorant
  refine add_nonneg ?_ (Finset.sum_nonneg fun c _ ↦ twoPoint_nonneg β₂ hβ₂ _)
  split_ifs <;> norm_num

/-- The majorant is summable when the susceptibility at `β₂` is finite. -/
theorem summable_bondCovMajorant {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (hχ : Summable (twoPoint β₂))
    (b₀ : Bond) : Summable (bondCovMajorant β₂ b₀) := by
  refine Summable.add ?_ (summable_sum fun c _ ↦ ?_)
  · refine summable_of_ne_finset_zero (s := (bondEnds b₀ ∪ (bondEnds b₀).biUnion fun c ↦
      Finset.univ.image fun d ↦ c - unitVec d) ×ˢ Finset.univ) fun b hb ↦ ?_
    rw [ite_eq_right_iff]
    rintro (h | h)
    · exact absurd (Finset.mem_product.2 ⟨Finset.mem_union_left _ h, Finset.mem_univ _⟩) hb
    · refine absurd (Finset.mem_product.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨_, h, Finset.mem_image.2 ⟨b.2, Finset.mem_univ _,
          add_sub_cancel_right b.1 (unitVec b.2)⟩⟩), Finset.mem_univ _⟩) hb
  · have h1 : Summable fun x : Site ↦ twoPoint β₂ (x - c) := (Equiv.subRight c).summable_iff.2 hχ
    have h2 := h1.mul_of_nonneg (Summable.of_finite (f := fun _ : Fin 3 ↦ (1 : ℝ)))
      (fun x ↦ twoPoint_nonneg β₂ hβ₂ _) (fun _ ↦ zero_le_one)
    simpa using h2

/-- Domination of the finite-volume bond covariances by the majorant. -/
theorem cubeBondCov_le_majorant {n : ℕ} {s β₂ : ℝ} (hs : 0 ≤ s) (hsβ₂ : s ≤ β₂)
    {b₀ b : Bond} (hb₀ : bondEnds b₀ ⊆ cube n) (hb : b ∈ bonds (cube n)) :
    cubeBondCov n s b₀ b ≤ bondCovMajorant β₂ b₀ b := by
  have hsum : 0 ≤ ∑ c ∈ bondEnds b₀, twoPoint β₂ (b.1 - c) :=
    Finset.sum_nonneg fun c _ ↦ twoPoint_nonneg β₂ (hs.trans hsβ₂) _
  unfold bondCovMajorant
  split_ifs with ht
  · linarith [cubeBondCov_le_two n s b₀ b]
  · obtain ⟨h1, h2⟩ := not_or.1 ht
    have key := gibbs_prod_spin_mul_bondSpin_sub_le n hs hsβ₂ (bondEnds b₀) hb₀ b hb h1 h2
    simp only [← bondSpin_eq_prod_ends] at key
    rw [zero_add]
    exact key

/-- The ends of a fixed bond eventually lie in the cube `[-n, n]³`. -/
theorem eventually_bondEnds_subset_cube (b : Bond) : ∀ᶠ n in atTop, bondEnds b ⊆ cube n := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube (bondEnds b)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact hn₀.trans (cube_subset_cube hn)

/-- Every bond is eventually a bond of the cube `[-n, n]³`. -/
theorem eventually_mem_bonds_cube (b : Bond) : ∀ᶠ n in atTop, b ∈ bonds (cube n) := by
  filter_upwards [eventually_bondEnds_subset_cube b] with n hn
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨hn (by simp [bondEnds]), hn (by simp [bondEnds])⟩

/-- Finite-volume bond covariances converge to the infinite-volume one. -/
theorem tendsto_cubeBondCov {s : ℝ} (hs : 0 ≤ s) (b₀ b : Bond) :
    Tendsto (fun n ↦ cubeBondCov n s b₀ b) atTop (𝓝 (bondCovInf s b₀ b)) :=
  (tendsto_gibbs_cube_of_eq_prod (A := fun S ↦ bondSpin b₀ S * bondSpin b S) s hs
    (exists_prod_spin_pair_mul_pair _ _ _ _)).sub
    ((tendsto_gibbs_cube_of_eq_prod (A := bondSpin b₀) s hs (exists_prod_spin_pair _ _)).mul
      (tendsto_gibbs_cube_of_eq_prod (A := bondSpin b) s hs (exists_prod_spin_pair _ _)))

/-- Domination of the infinite-volume bond covariances by the majorant. -/
theorem bondCovInf_le_majorant {s β₂ : ℝ} (hs : 0 ≤ s) (hsβ₂ : s ≤ β₂) (b₀ b : Bond) :
    bondCovInf s b₀ b ≤ bondCovMajorant β₂ b₀ b :=
  le_of_tendsto (tendsto_cubeBondCov hs b₀ b) <|
    ((eventually_bondEnds_subset_cube b₀).and (eventually_mem_bonds_cube b)).mono fun _ hn ↦
      cubeBondCov_le_majorant hs hsβ₂ hn.1 hn.2

/-- Below the critical coupling the covariances of a bond with all bonds are summable. -/
theorem summable_bondCovInf {β : ℝ} (hβ : 0 ≤ β) (h : β < criticalCoupling) (b₀ : Bond) :
    Summable fun b : Bond ↦ bondCovInf β b₀ b :=
  Summable.of_nonneg_of_le (fun b ↦ bondCovInf_nonneg hβ b₀ b)
    (fun b ↦ bondCovInf_le_majorant hβ le_rfl b₀ b)
    (summable_bondCovMajorant hβ (summable_twoPoint_of_lt_criticalCoupling hβ h) b₀)


/-- Infinite-volume expectations of spin products are continuous in the coupling on
`[0, β_c)`. -/
theorem continuousOn_gibbsInf_of_eq_prod {A : Finset Site → ℝ}
    (hA : ∃ T : Finset Site, ∀ S, A S = ∏ y ∈ T, spin S y) :
    ContinuousOn (fun s : ℝ ↦ gibbsInf s A) (Set.Ico 0 criticalCoupling) := by
  obtain ⟨T, hT⟩ := hA
  obtain rfl : A = fun S ↦ ∏ y ∈ T, spin S y := funext hT
  exact continuousOn_gibbsInf_prod_spin T

/-- The infinite-volume bond covariance is continuous in the coupling on `[0, β_c)`. -/
theorem continuousOn_bondCovInf (b₀ b : Bond) :
    ContinuousOn (fun s : ℝ ↦ bondCovInf s b₀ b) (Set.Ico 0 criticalCoupling) :=
  (continuousOn_gibbsInf_of_eq_prod (A := fun S ↦ bondSpin b₀ S * bondSpin b S)
    (exists_prod_spin_pair_mul_pair _ _ _ _)).sub
    ((continuousOn_gibbsInf_of_eq_prod (A := bondSpin b₀) (exists_prod_spin_pair _ _)).mul
      (continuousOn_gibbsInf_of_eq_prod (A := bondSpin b) (exists_prod_spin_pair _ _)))

/-- The series of bond covariances is continuous in the coupling on `[0, β₂]` for
`β₂ < β_c`. -/
theorem continuousOn_tsum_bondCovInf {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (h : β₂ < criticalCoupling)
    (b₀ : Bond) :
    ContinuousOn (fun s : ℝ ↦ ∑' b : Bond, bondCovInf s b₀ b) (Set.Icc 0 β₂) := by
  refine continuousOn_tsum (fun b ↦ (continuousOn_bondCovInf b₀ b).mono
    (Set.Icc_subset_Ico_right h))
    (summable_bondCovMajorant hβ₂ (summable_twoPoint_of_lt_criticalCoupling hβ₂ h) b₀) ?_
  intro b s hs
  rw [Real.norm_of_nonneg (bondCovInf_nonneg hs.1 b₀ b)]
  exact bondCovInf_le_majorant hs.1 hs.2 b₀ b

/-- The finite-volume `β`-derivative of a bond expectation converges to the series of
infinite-volume bond covariances. -/
theorem tendsto_sum_cubeBondCov {s β₂ : ℝ} (hs : 0 ≤ s) (hsβ₂ : s ≤ β₂)
    (hχ : Summable (twoPoint β₂)) (b₀ : Bond) :
    Tendsto (fun n ↦ ∑ b ∈ bonds (cube n), cubeBondCov n s b₀ b) atTop
      (𝓝 (∑' b : Bond, bondCovInf s b₀ b)) := by
  refine Tendsto.congr (fun n ↦ (sum_eq_tsum_indicator (fun b ↦ cubeBondCov n s b₀ b)
    (bonds (cube n))).symm) ?_
  refine tendsto_tsum_of_dominated_convergence (bound := bondCovMajorant β₂ b₀)
    (summable_bondCovMajorant (hs.trans hsβ₂) hχ b₀) (fun b ↦ ?_) ?_
  · refine (tendsto_cubeBondCov hs b₀ b).congr' ?_
    filter_upwards [eventually_mem_bonds_cube b] with n hn
    rw [Set.indicator_of_mem (Finset.mem_coe.2 hn)]
  · filter_upwards [eventually_bondEnds_subset_cube b₀] with n hn b
    by_cases hb : b ∈ bonds (cube n)
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hb),
        Real.norm_of_nonneg (cubeBondCov_nonneg hs hn hb)]
      exact cubeBondCov_le_majorant hs hsβ₂ hn hb
    · rw [Set.indicator_of_notMem (by simpa using hb), norm_zero]
      exact bondCovMajorant_nonneg (hs.trans hsβ₂) b₀ b

/-- A uniform bound for the finite-volume `β`-derivative of a bond expectation. -/
theorem abs_sum_cubeBondCov_le {n : ℕ} {s β₂ : ℝ} (hs : 0 ≤ s) (hsβ₂ : s ≤ β₂)
    (hχ : Summable (twoPoint β₂)) {b₀ : Bond} (hb₀ : bondEnds b₀ ⊆ cube n) :
    |∑ b ∈ bonds (cube n), cubeBondCov n s b₀ b| ≤ covBound (bondEnds b₀) β₂ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun b hb ↦ cubeBondCov_nonneg hs hb₀ hb)]
  have key := sum_bonds_cov_le_covBound n hs hsβ₂ hχ (bondEnds b₀) hb₀
  simp only [← bondSpin_eq_prod_ends] at key
  exact key

/-- Fundamental theorem of calculus for a finite-volume bond expectation. -/
theorem gibbs_bondSpin_sub_eq_integral (n : ℕ) (b₀ : Bond) (β₁ β' : ℝ) :
    gibbs (cube n) (fun _ ↦ β') 0 (bondSpin b₀) - gibbs (cube n) (fun _ ↦ β₁) 0 (bondSpin b₀) =
      ∫ s in β₁..β', ∑ b ∈ bonds (cube n), cubeBondCov n s b₀ b := by
  have hd : ∀ s ∈ Set.uIcc β₁ β', HasDerivAt (fun s ↦ gibbs (cube n) (fun _ ↦ s) 0 (bondSpin b₀))
      (∑ b ∈ bonds (cube n), cubeBondCov n s b₀ b) s :=
    fun s _ ↦ hasDerivAt_gibbs (cube n) (bondSpin b₀) s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_finsetSum _ fun b _ ↦ continuous_cubeBondCov n b₀ b).intervalIntegrable _ _)]

/-- Below the critical coupling a bond expectation is its value at `β = 0` plus the integral
of the series of its covariances with all bonds. -/
theorem gibbsInf_bondSpin_eq_add_integral {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (h : β₂ < criticalCoupling)
    (b₀ : Bond) {β' : ℝ} (hβ' : 0 ≤ β') (hβ'₂ : β' ≤ β₂) :
    gibbsInf β' (bondSpin b₀) =
      gibbsInf 0 (bondSpin b₀) + ∫ s in (0 : ℝ)..β', ∑' b : Bond, bondCovInf s b₀ b := by
  have hχ := summable_twoPoint_of_lt_criticalCoupling hβ₂ h
  have hA := exists_prod_spin_pair b₀.1 (b₀.1 + unitVec b₀.2)
  have t1 := tendsto_gibbs_cube_of_eq_prod (A := bondSpin b₀) β' hβ' hA
  have t0 := tendsto_gibbs_cube_of_eq_prod (A := bondSpin b₀) 0 le_rfl hA
  have hint : Tendsto
      (fun n : ℕ ↦ ∫ s in (0 : ℝ)..β', ∑ b ∈ bonds (cube n), cubeBondCov n s b₀ b) atTop
      (𝓝 (∫ s in (0 : ℝ)..β', ∑' b : Bond, bondCovInf s b₀ b)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ covBound (bondEnds b₀) β₂) (Eventually.of_forall fun n ↦ ?_) ?_
      intervalIntegrable_const ?_
    · exact (continuous_finsetSum _ fun b _ ↦
        continuous_cubeBondCov n b₀ b).aestronglyMeasurable
    · filter_upwards [eventually_bondEnds_subset_cube b₀] with n hn
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le hβ'] at hs
      rw [Real.norm_eq_abs]
      exact abs_sum_cubeBondCov_le hs.1.le (hs.2.trans hβ'₂) hχ hn
    · refine Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le hβ'] at hs
      exact tendsto_sum_cubeBondCov hs.1.le (hs.2.trans hβ'₂) hχ b₀
  have hlim := (t1.sub t0).congr fun n ↦ gibbs_bondSpin_sub_eq_integral n b₀ 0 β'
  have := tendsto_nhds_unique hlim hint
  linarith

/-- Below the critical coupling an infinite-volume bond expectation is differentiable in `β`,
with derivative the sum of its covariances with all bonds. -/
theorem hasDerivAt_gibbsInf_bondSpin {β : ℝ} (hβ : 0 < β) (h : β < criticalCoupling)
    (b₀ : Bond) :
    HasDerivAt (fun β' : ℝ ↦ gibbsInf β' (bondSpin b₀)) (∑' b : Bond, bondCovInf β b₀ b) β := by
  obtain ⟨β₂, hββ₂, hβ₂c⟩ := exists_between h
  have hβ₂ : 0 ≤ β₂ := hβ.le.trans hββ₂.le
  have hcont := continuousOn_tsum_bondCovInf hβ₂ hβ₂c b₀
  have hmem : Set.Icc 0 β₂ ∈ 𝓝 β := Icc_mem_nhds hβ hββ₂
  have hderiv : HasDerivAt
      (fun β' ↦ gibbsInf 0 (bondSpin b₀) + ∫ s in (0 : ℝ)..β', ∑' b : Bond, bondCovInf s b₀ b)
      (∑' b : Bond, bondCovInf β b₀ b) β := by
    refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_
      (hcont.continuousAt hmem)).const_add _
    · refine (hcont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hβ.le]
      exact Set.Icc_subset_Icc_right hββ₂.le
    · exact (hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo β
        ⟨hβ, hββ₂⟩
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with β' hβ'
  exact gibbsInf_bondSpin_eq_add_integral hβ₂ hβ₂c b₀ hβ'.1 hβ'.2

end Ising3D
