/- Reading edition
Converts weighted cusp bounds into logarithmic growth estimates and nonnegativity on
curves to establish effectivity of the perturbed weighted logarithmic mass difference.
-/

import P.GeometricBounds.C.CuspGrowthAndMarkedMassInterfaces

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2

open Set Filter Topology Metric
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)

namespace weighted_effectivity_of_cusp_budgets

open Hyperbolic2 (normSq2)

variable {X ι : Type}

theorem sum_norm_pow_eq_sum_sq_norm (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι) (x : X) :
    ∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)) =
      ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun (i : Fin P.card) x =>
        c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1)) x := by
  simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  rw [← Finset.sum_coe_sort P]
  rw [Equiv.sum_comp P.equivFin.symm (fun p : P => ‖c p.1 x ^ (W / wt p.1)‖ ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm]

theorem holomorphic_pow2 [TopologicalSpace X] {m : ℕ} (R : BranchedDomain X m) (hm : RegularFunctionFacts)
    (hR : R.IsFiniteCover) (f : X → ℂ) (hf : R.IsRegularFunction f) (k : ℕ) : R.IsRegularFunction fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem log_sum_norm_pow_has_bounded_derivations [TopologicalSpace X] {m : ℕ} (R : BranchedDomain X m) (hm : RegularFunctionFacts)
    (hR : R.IsFiniteCover) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.IsRegularFunction (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.IsLogSumOfSquares fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p))) := by
  refine ⟨P.card, fun i x => c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1),
    fun i => holomorphic_pow2 R hm hR _ (hc _) _, fun x hx => ?_⟩
  rw [← sum_norm_pow_eq_sum_sq_norm]
  refine ⟨?_, rfl⟩
  obtain ⟨p, hp, hNonzero⟩ := hz x hx
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨p, hp, pow_pos (norm_pos_iff.mpr hNonzero) _⟩

theorem log_order_smul_sub {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : HasLogGrowth σ φ a)
    (hχ : HasLogGrowth σ χ b) : HasLogGrowth σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, hsBound⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have hScaledLogBound : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨hLowerBound, hUpperBound⟩ := abs_le.mp hScaledLogBound
  obtain ⟨hLowerBoundTwo, hUpperBoundTwo⟩ := abs_le.mp hsBound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem norm_pow_le_of_weighted_bound (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (expo5 M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * expo5) ≤ M) :
    ‖c‖ ^ (2 * (W / w)) ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * expo5)) := by
  have hMulDivCancel : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * expo5) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * expo5)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c‖ ^ (2 * (W / w))
      ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * expo5))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * expo5) * hMulDivCancel

def size (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) : X → ℝ :=
  fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))

theorem neg_weight_mul_le_log_order (σ : ℂ → X) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) (expo5 a : ℝ)
    (hP : ∀ p ∈ P, wt p ∣ W)
    (hNonvanish21 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, c p (σ s) ≠ 0)
    (hb : ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * expo5) ≤ M)
    (ha : HasLogGrowth σ (size c wt P W) a) : -((W : ℝ) * expo5) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) with hK
  have hCoeffBound : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p ∈ P,
      ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * expo5) ≤ M p :=
    (Filter.eventually_all_finset P).mpr fun p _ => hM p
  have hLogEventually : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * expo5) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [hCoeffBound, hNonvanish21, hc0, eventually_mem_nhdsWithin] with s hs hExistsNe5 hScaled8 hs0
    have hNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hSumPowLe : ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * expo5)) := by
      calc ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p))
          ≤ ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) * ‖s‖ ^ (-(2 * (W : ℝ) * expo5)) :=
            Finset.sum_le_sum fun p hp => norm_pow_le_of_weighted_bound _ s hNormPos (wt p) W (hP p hp) expo5 _ (hs p hp)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * expo5)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg hNormPos.le _)
    have hpos : 0 < ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) := by
      obtain ⟨p, hp, hNonzero⟩ := hExistsNe5
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨p, hp, pow_pos (norm_pos_iff.mpr hNonzero) _⟩
    have hLogLe := Real.log_le_log hpos hSumPowLe
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hNormPos _).ne', Real.log_rpow hNormPos] at hLogLe
    have hc := (abs_le.mp hScaled8).1
    simp only [size] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * expo5 < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have hEventuallyLe := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * expo5)) - 1))
  obtain ⟨s, h1, h2⟩ := (hLogEventually.and hEventuallyLe).exists
  have h3 : 2 * (a + W * expo5) * ((Real.log K + c0) / (2 * (a + W * expo5)) - 1) ≤
      2 * (a + W * expo5) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * expo5) * ((Real.log K + c0) / (2 * (a + W * expo5))) = Real.log K + c0 := by
    have hNonzero : a + W * expo5 ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem eventually_mem_punctured_disk2 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem size_has_bounded_derivations [TopologicalSpace X] {m : ℕ} (R : BranchedDomain X m) (hm : RegularFunctionFacts)
    (hR : R.IsFiniteCover) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.IsRegularFunction (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.IsLogSumOfSquares (size c wt P W) :=
  log_sum_norm_pow_has_bounded_derivations R hm hR c wt W P hc hz

theorem degree_smul_sub_size_nonneg [TopologicalSpace X] (hL : BoxEstimates) (hE : FieldArithmeticInputs) {k W E : ℕ}
    (U : BranchedDomain X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.IsConnectedFiniteCover) (hψ : U.IsAdmissibleFunction ψ) (hc : ∀ p, U.IsRegularFunction (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : BranchedDomain X 1, C.IsFiniteCover → (∀ f, U.IsRegularFunction f → C.IsRegularFunction f) →
      (∀ σ, C.IsMeromorphicPuncturedDisk σ → U.IsMeromorphicPuncturedDisk σ) → HasWeightedCuspGrowthBudget C ψ c wt E)
    (approxClosure : BranchedDomain X 1) (hApprox68 : approxClosure.IsFiniteCover) (hsub : approxClosure.Ω ⊆ U.Ω)
    (hp : ∀ i, approxClosure.IsRegularFunction fun y => U.p y i) :
    0 ≤ approxClosure.degree3 (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  obtain ⟨hApproxFst, hMod, -, hPsiClosure⟩ := (hE.blocks.coverRestrict (k + 1) X U hU.1).2 1 X approxClosure id hApprox68
    continuousOn_id (fun x hx => hsub hx) hp
  have hCoeffMod : ∀ p, approxClosure.IsRegularFunction (c p) := fun p => hMod _ (hc p)
  have hPsiProp : approxClosure.IsAdmissibleFunction ψ := hPsiClosure ψ hψ
  have hBoundedIndep2 : approxClosure.IsLogSumOfSquares (size c wt P W) :=
    size_has_bounded_derivations approxClosure hL.hData27 hApprox68 c wt W P hCoeffMod (fun x hx => hz x (hsub hx))
  have hβ : approxClosure.IsAdmissibleFunction ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
    unfold BranchedDomain.IsAdmissibleFunction at hPsiProp ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hPsiProp) (Submodule.subset_span hBoundedIndep2)
  obtain ⟨m, hIndexBound, e, σ, r, hEndpoint⟩ := hL.top_and_neg_decomposition X approxClosure hApprox68
  obtain ⟨b, v, hsum, hbv⟩ :=
    hC approxClosure hApprox68 (fun f hf => hMod f hf) (fun σ hσ => hApproxFst σ hσ) m hIndexBound e σ r hEndpoint
  obtain ⟨-, -, -, hLineAux, hLineBound, -, -⟩ := hL.restrictAux X approxClosure m hIndexBound e σ r hApprox68 hEndpoint
  choose a ha using fun i => hLineAux (size c wt P W) i (Submodule.subset_span hBoundedIndep2)
  have hNegLeA : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := hEndpoint.2.2.1 i
    refine neg_weight_mul_le_log_order (σ i) c wt P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [eventually_mem_punctured_disk2 he hEndpoint.1] with s hs
    exact hz _ (hsub (hmem s hs).1)
  have hcont := ((hL.hData27 1 X approxClosure hApprox68).2.2.2.2.2.2.2.2 _ hβ).1
  have hBoundApplied := hLineBound _ (fun i => (((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => log_order_smul_sub _ (hbv i).2.1 (ha i))
  rw [(hL.degree X approxClosure hApprox68).1 _ _ hBoundApplied]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hNegLeA i
  have e1 : ∑ i, ((((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + E) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have hCastEq : (((W * (1 + E) : ℕ) : ℝ)) = W * (1 + (E : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hWNonneg : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum hWNonneg
  rw [e1, hCastEq]
  rw [e2] at h1
  nlinarith

theorem smul_sub_size_nonneg_on_restriction [TopologicalSpace X] (hL : BoxEstimates) (hE : FieldArithmeticInputs) {k W E : ℕ}
    (U : BranchedDomain X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.IsConnectedFiniteCover) (hψ : U.IsAdmissibleFunction ψ) (hc : ∀ p, U.IsRegularFunction (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : BranchedDomain X 1, C.IsFiniteCover → (∀ f, U.IsRegularFunction f → C.IsRegularFunction f) →
      (∀ σ, C.IsMeromorphicPuncturedDisk σ → U.IsMeromorphicPuncturedDisk σ) → HasWeightedCuspGrowthBudget C ψ c wt E)
    (V : BranchedDomain X (k + 1)) (J : X → ℂ) (hV : U.IsLeadingScaledAuto V J) :
    0 ≤ V.genericLineDegree (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  unfold BranchedDomain.genericLineDegree
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in genericFlagFilter k,
      (V.joinedRays L).degree3 ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, hhSpec, -⟩, hVTail, -⟩ := hV
  have hLineSpec := (hL.line k).2.2.2.2.2 X V hVs
  have := (hL.line k).1
  obtain ⟨L, hLUpper, hLAux, -, -, hLProperty, -⟩ := (hb'.and hLineSpec).exists
  rw [← hLUpper]
  have hRegularCoords : ∀ i, U.IsRegularFunction fun x => U.p x i := fun i => by
    simpa using (hL.hData27 (k + 1) X U hU.1).1 (MvPolynomial.X i)
  refine degree_smul_sub_size_nonneg hL hE U ψ c wt P hU hψ hc hP hz hC (V.joinedRays L) hLAux ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [hhSpec] at hx'
    exact hx'.1
  · intro i
    exact hLProperty _ (hVTail _ (hRegularCoords i))

theorem pairModel_property [TopologicalSpace X] (hL : BoxEstimates) {k W E : ℕ}
    (U : BranchedDomain X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.IsConnectedFiniteCover) (hψ : U.IsAdmissibleFunction ψ) (hc : ∀ p, U.IsRegularFunction (c p))
    (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) :
    U.IsAdmissibleFunction ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
  have hBoundedIndep2 := size_has_bounded_derivations U hL.hData27 hU.1 c wt W P hc hz
  unfold BranchedDomain.IsAdmissibleFunction at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span hBoundedIndep2)

end weighted_effectivity_of_cusp_budgets

theorem weighted_effectivity_of_cusp_budgets : WeightedEffectivityFromInputs := by
  intro hL hE k W E X ι _ U ψ c wt P hU hψ hc _ hP hz hC ε hε
  rw [← Nat.cast_smul_eq_nsmul ℝ (W * (1 + E)) ψ]
  exact hE.blocks.dual k X U _ hU (weighted_effectivity_of_cusp_budgets.pairModel_property (E := E) hL U ψ c wt P hU hψ hc hz)
    (Or.inr fun V J hV =>
      weighted_effectivity_of_cusp_budgets.smul_sub_size_nonneg_on_restriction hL hE U ψ c wt P hU hψ hc hP hz hC V J hV) ε hε

end ArithmeticCore.MilnorWood2.StepBounds.Size2
