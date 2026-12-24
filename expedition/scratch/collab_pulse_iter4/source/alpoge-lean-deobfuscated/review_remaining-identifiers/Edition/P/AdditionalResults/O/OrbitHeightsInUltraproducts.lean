/- Reading edition
Develops height estimates for orbits of a homogeneous polynomial self-map over ℚ̄,
including scaling laws, exponential growth dⁿ of orbit heights, and their transfer to
ultraproduct orbit points with normalized ultralimit heights.
-/

import P.AdditionalResults.U.UltralimitHeightsAndValuationTransfer
import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

theorem Scheme2.aeval_mem_of_coeffs_mem3 {ι : Type} (K : IntermediateField ℚ Qbar) (P : MvPolynomial ι Qbar)
    (y : ι → Qbar) (hP : ∀ α, P.coeff α ∈ K) (hy : ∀ i, y i ∈ K) : aeval y P ∈ K := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (by simpa using hP d) (prod_mem fun i _ => pow_mem (hy i) _)

theorem Scheme2.exists_number_field_containing_orbit (S : Scheme2 Qbar) (x : S.ι → Qbar) : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧
    (∀ n i, S.map_mem2^[n] x i ∈ K) ∧ (∀ i α, (S.F i).coeff α ∈ K) ∧
    ∃ s : Finset S.R, Ideal.span (s : Set S.R) = S.I ∧ ∀ P ∈ s, ∀ α, P.coeff α ∈ K := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.I : S.I.FG)
  set T : Set Qbar := (Set.range x ∪ ⋃ i, ((S.F i).coeffs : Set Qbar)) ∪ ⋃ P ∈ s, (P.coeffs : Set Qbar)
  have hfin : T.Finite := ((Set.finite_range x).union (Set.finite_iUnion fun i => (S.F i).coeffs.finite_toSet)).union
    (s.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet)
  have : Finite T := hfin.to_subtype
  have hcoeff : ∀ P : S.R, (P.coeffs : Set Qbar) ⊆ T → ∀ α, P.coeff α ∈ adjoin ℚ T := by
    intro P hP α
    by_cases h : P.coeff α = 0
    · rw [h]; exact zero_mem _
    · exact subset_adjoin ℚ T (hP (P.coeff_mem_coeffs α h))
  have hF : ∀ i α, (S.F i).coeff α ∈ adjoin ℚ T := fun i => hcoeff _ fun a ha =>
    Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩))
  refine ⟨adjoin ℚ T, finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
    ?_, hF, s, hs, fun P hP => hcoeff _ fun a ha => Set.mem_union_right _ (Set.mem_biUnion hP ha)⟩
  intro n
  induction n with
  | zero => exact fun i => subset_adjoin ℚ T (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact Scheme2.aeval_mem_of_coeffs_mem3 _ _ _ (hF i) ih
theorem Scheme2.eventually_abs_height_map_sub_le (S : Scheme2 Qbar) (σ : InfiniteDepthScaling) (y : σ.I → S.ι → Qbar) (hOnY : ∀ i, S.On2 (y i))
    (hy0 : ∀ i, y i ≠ 0) : ∃ C : ℝ, ∀ᶠ i in (σ.U : Filter σ.I), |algebraicTupleLogHeight (S.map_mem2 (y i)) - S.d * algebraicTupleLogHeight (y i)| ≤ C := by
  let Y : S.ι → σ.Q := fun j => ((fun i => y i j : σ.I → Qbar) : σ.Q)
  have hEventuallyRep : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (Y j) i) = y i := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.rep_coe (fun i => y i j)] with i hi
    funext j
    exact hi j
  have hRepZero : ∀ a : σ.Q, (∀ᶠ i in (σ.U : Filter σ.I), σ.rep a i = 0) → a = 0 := by
    intro a ha
    obtain ⟨i, hi, h⟩ := (ha.and (σ.eventually_rep_field_ops a 0 0 0)).exists
    exact h.2.2.2.2.2.1 hi
  have hSY : S.On2 Y := by
    intro P hP
    refine RingHom.mem_ker.2 (hRepZero _ ?_)
    filter_upwards [σ.eventually_rep_aeval3 Y P, hEventuallyRep] with i hi hi'
    rw [hi, hi']
    exact RingHom.mem_ker.1 (hOnY i hP)
  have hEventuallyMapRep : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (S.map_mem2 Y j) i) = S.map_mem2 (y i) := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.eventually_rep_aeval3 Y (S.F j), hEventuallyRep] with i hi hi'
    funext j
    rw [show S.map_mem2 Y j = aeval Y (S.F j) from rfl, hi j, hi']
    rfl
  have hY : Y ≠ 0 := by
    intro h
    obtain ⟨i, hi, hi'⟩ := ((Filter.eventually_all.2 fun j => (σ.eventually_rep_field_ops (Y j) 0 0 0)).and hEventuallyRep).exists
    apply hy0 i
    rw [← hi']
    funext j
    exact (hi j).2.2.2.2.2.2 (congrFun h j)
  have hWitness := fun (O : ValuationSubring σ.Q) (hO : Over Qbar O) => Scheme2.sup_norm_scheme_map S hSY O hO
  have hA : S.map_mem2 Y ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, Y j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hY (funext hc)
    have hO : Over Qbar (⊤ : ValuationSubring σ.Q) := fun _ => trivial
    have h1 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≤ maxValuation2 ⊤ Y :=
      Finset.le_sup (f := fun i => (⊤ : ValuationSubring σ.Q).valuation (Y i)) (Finset.mem_univ j)
    have h2 : maxValuation2 ⊤ (S.map_mem2 Y) ≤ 0 := Finset.sup_le fun i _ => by simp [h]
    rw [(hWitness ⊤ hO).1] at h2
    have h3 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≠ 0 := by simpa using hj
    have h4 : maxValuation2 ⊤ Y ≠ 0 := fun h0 => h3 (le_antisymm (h0 ▸ h1) zero_le)
    exact pow_ne_zero _ h4 (le_antisymm h2 zero_le)
  obtain ⟨C₁, h₁⟩ := σ.eventually_height_le_of_valuations (S.map_mem2 Y) Y hA 1 S.d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (hWitness O hO).1]
  obtain ⟨C₂, h₂⟩ := σ.eventually_height_le_of_valuations Y (S.map_mem2 Y) hY S.d 1 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (hWitness O hO).1]
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂, hEventuallyRep, hEventuallyMapRep] with i h₁ h₂ hY' hA'
  rw [hY', hA'] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

theorem Scheme2.abs_height_map_sub_le (S : Scheme2 Qbar) : ∃ C : ℝ, ∀ y, S.On2 y → |algebraicTupleLogHeight (S.map_mem2 y) - S.d * algebraicTupleLogHeight y| ≤ C := by
  set K₀ : ℝ := |algebraicTupleLogHeight (S.map_mem2 (0 : S.ι → Qbar)) - S.d * algebraicTupleLogHeight (0 : S.ι → Qbar)|
  by_contra hNonzero
  push Not at hNonzero
  choose y hOnY hy using fun n : ℕ => hNonzero (max (n : ℝ) K₀)
  have hy0 : ∀ n, y n ≠ 0 := by
    intro n h
    have := hy n
    rw [h] at this
    exact absurd this (not_lt.2 (le_max_right _ _))
  have first_supplement_of_conjugation : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  obtain ⟨C, hC⟩ := Scheme2.eventually_abs_height_map_sub_le S ⟨ℕ, hyperfilter ℕ, fun n => n, first_supplement_of_conjugation⟩ y hOnY hy0
  obtain ⟨n, hn, hn'⟩ := (hC.and (first_supplement_of_conjugation.eventually_ge_atTop C)).exists
  linarith [hy n, le_max_left (n : ℝ) K₀]
theorem Scheme2.map_zero12 (S : Scheme2 Qbar) : S.map_mem2 (0 : S.ι → Qbar) = 0 := by
  funext i
  have hd : S.d ≠ 0 := by have := S.two_le; omega
  change aeval (0 : S.ι → Qbar) (S.F i) = 0
  rw [aeval_zero, constantCoeff_eq, (S.mapFilt i).coeff_eq_zero (by simpa using hd.symm),
    map_zero]

theorem Scheme2.iterate_ne_zero_of_has_dense_range (S : Scheme2 Qbar) {x} (hx : S.HasDenseRange x) (n : ℕ) : S.map_mem2^[n] x ≠ 0 := by
  intro h0
  have hX : (X (Sum.inl ⟨0, S.pos⟩) : S.R) ∉ S.I := fun h =>
    X_ne_zero (R := Qbar) (⟨0, S.pos⟩ : Fin S.n) (S.indep _ (by simpa using h))
  obtain ⟨j, hj⟩ := hx.2 n 1 1 _ one_pos (isHomogeneous_X _ _) hX
  apply hj
  rw [one_mul, add_comm, Function.iterate_add_apply, h0,
    Function.iterate_fixed S.map_zero12 j, eval_X, Pi.zero_apply]
theorem Scheme2.eval_smul_of_isHomogeneous10 {R ι : Type} [CommRing R] [Fintype ι] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : R) (y : ι → R) : eval (c • y) P = c ^ m * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hIndexWeightEq : ∑ i, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hIndexWeightEq]
  ring

theorem Scheme2.map_smul10 (S : Scheme2 Qbar) (c : Qbar) (y : S.ι → Qbar) :
    S.map_mem2 (c • y) = c ^ S.d • S.map_mem2 y := by
  funext i
  simp only [PolarizedDynamicalSystem.map_mem2, Pi.smul_apply, smul_eq_mul]
  exact Scheme2.eval_smul_of_isHomogeneous10 (S.mapFilt i) c y

theorem Scheme2.iterate_map_smul (S : Scheme2 Qbar) (c : Qbar) (y : S.ι → Qbar) (k : ℕ) :
    S.map_mem2^[k] (c • y) = c ^ S.d ^ k • S.map_mem2^[k] y := by
  induction k generalizing c y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Scheme2.map_smul10, ih, pow_succ',
      pow_mul]

theorem Scheme2.iterate_mul_eq_smul_of_iterate_eq_smul (S : Scheme2 Qbar) {z : S.ι → Qbar} {p : ℕ} {t : Qbar}
    (h : S.map_mem2^[p] z = t • z) (j : ℕ) : ∃ s : Qbar, S.map_mem2^[p * j] z = s • z := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ^ S.d ^ p * t, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hs, Scheme2.iterate_map_smul, h, smul_smul]

theorem Scheme2.exists_linear_form_vanishing {n : ℕ} (hn : 1 < n) (w : Fin n → Qbar) :
    ∃ Q : MvPolynomial (Fin n) Qbar, Q ≠ 0 ∧ Q.IsHomogeneous 1 ∧ eval w Q = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hNonzero : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hw : w i₀ = 0
  · exact ⟨X i₀, X_ne_zero i₀, isHomogeneous_X Qbar i₀, by simpa using hw⟩
  · refine ⟨C (w i₁) * X i₀ - C (w i₀) * X i₁, ?_, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _),
      by simp; ring⟩
    intro hQ
    have := congrArg (eval (Pi.single i₁ 1)) hQ
    simp [hNonzero] at this
    exact hw this

theorem Scheme2.iterate_ne_smul_iterate (S : Scheme2 Qbar) {x} (hx : S.HasDenseRange x) (hn : 1 < S.n) {m n : ℕ} (h : m ≠ n) (c : Qbar) :
    S.map_mem2^[m] x ≠ c • S.map_mem2^[n] x := by
  intro hmn
  obtain ⟨a, p, t, hp, hat⟩ : ∃ a p : ℕ, ∃ t : Qbar, 0 < p ∧ S.map_mem2^[p] (S.map_mem2^[a] x) = t • S.map_mem2^[a] x := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hc : c ≠ 0 := by
        rintro rfl
        exact S.iterate_ne_zero_of_has_dense_range hx m (by simpa using hmn)
      refine ⟨m, n - m, c⁻¹, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · refine ⟨n, m - n, c, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]
  obtain ⟨Q, hQNe, hQDeg, hQz⟩ := Scheme2.exists_linear_form_vanishing hn fun i => S.map_mem2^[a] x (.inl i)
  have hP1 : (rename Sum.inl Q : S.R).IsHomogeneous 1 := hQDeg.rename_isHomogeneous
  have hNotMem58 : (rename Sum.inl Q : S.R) ∉ S.I := fun hP => hQNe (S.indep Q hP)
  obtain ⟨j, hj⟩ := hx.2 a p 1 _ hp hP1 hNotMem58
  obtain ⟨s, hs⟩ := S.iterate_mul_eq_smul_of_iterate_eq_smul hat j
  apply hj
  rw [add_comm, Function.iterate_add_apply, hs, Scheme2.eval_smul_of_isHomogeneous10 hP1, eval_rename]
  simp [Function.comp_def, hQz]
theorem Scheme2.on_iterate2 (S : Scheme2 Qbar) {x : S.ι → Qbar} (hx : S.On2 x) (n : ℕ) :
    S.On2 (S.map_mem2^[n] x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro P hP
    change aeval (fun i => aeval (S.map_mem2^[n] x) (S.F i)) P = 0
    rw [← aeval_bind₁]
    exact ih (S.maps P hP)

open Height in
theorem Scheme2.exists_proportional_of_bounded_height {ι : Type} [Fintype ι] (K : HeightElimination) (y : ℕ → ι → Qbar)
    (hK : ∀ n i, y n i ∈ K.F) (h0 : ∀ n, y n ≠ 0) (B : ℝ) (hB : ∀ n, algebraicTupleLogHeight (y n) ≤ B) :
    ∃ m n, m ≠ n ∧ ∃ c : Qbar, y m = c • y n := by
  set y' : ℕ → ι → K.F := fun n i => ⟨y n i, hK n i⟩ with hy'
  have hpos : (0 : ℝ) < Module.finrank ℚ K.F := by
    have := K.fin
    exact_mod_cast Module.finrank_pos
  have hHeightBound : ∀ n, logHeight (y' n) ≤ B * Module.finrank ℚ K.F := by
    intro n
    have h := affineHeight_comp_embedding K (y' n)
    have h' : algebraicTupleLogHeight (fun i => ((y' n i : K.F) : Qbar)) = algebraicTupleLogHeight (y n) := rfl
    have hb := hB n
    rw [← h', h, div_le_iff₀ hpos] at hb
    exact hb
  have hi : ∀ n, ∃ i, y n i ≠ 0 := fun n => Function.ne_iff.1 (h0 n)
  choose i hi using hi
  set z : ℕ → ι → K.F := fun n j => y' n j / y' n (i n) with hz
  have hzt : ∀ n, z n ∈ Set.pi Set.univ fun _ => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F} := by
    intro n j _
    change logHeight₁ (y' n j / y' n (i n)) ≤ _
    rw [logHeight₁_div_eq_logHeight]
    have hc : ![y' n j, y' n (i n)] = y' n ∘ ![j, i n] := by
      funext k
      fin_cases k <;> rfl
    rw [hc]
    exact (logHeight_comp_le _ _).trans (hHeightBound n)
  have hfin := Set.Finite.pi (t := fun (_ : ι) => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F})
    fun _ => NumberField.finite_setOfPred_logHeight₁_le K.F _
  obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hzt hfin
  refine ⟨m, n, hmn.ne, y m (i m) / y n (i n), ?_⟩
  funext j
  have hj := congrArg (fun w : ι → K.F => ((w j : K.F) : Qbar)) he
  simp only [hz, hy', IntermediateField.coe_div] at hj
  have hm := hi m
  have hn := hi n
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at hj ⊢
  linear_combination hj

theorem Scheme2.height_iterate_between_pow (S : Scheme2 Qbar) {x} (hx : S.HasDenseRange x) (hn : 1 < S.n) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, c * S.d ^ n ≤ algebraicTupleLogHeight (S.map_mem2^[n] x) ∧ algebraicTupleLogHeight (S.map_mem2^[n] x) ≤ C * S.d ^ n := by
  obtain ⟨C0, hC0⟩ := S.abs_height_map_sub_le
  have hon := S.on_iterate2 hx.1
  set h : ℕ → ℝ := fun n => algebraicTupleLogHeight (S.map_mem2^[n] x) with hh
  have hrec : ∀ n, |h (n + 1) - S.d * h n| ≤ C0 := by
    intro n
    simp only [hh, Function.iterate_succ_apply']
    exact hC0 _ (hon n)
  have hCNonneg4 : 0 ≤ C0 := (abs_nonneg _).trans (hrec 0)
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  set B : ℝ := C0 / (S.d - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg hCNonneg4 (by linarith)
  have hBC0 : ((S.d : ℝ) - 1) * B = C0 := by
    have hDegNe4 : (S.d : ℝ) - 1 ≠ 0 := by linarith
    rw [hB, mul_div_cancel₀ _ hDegNe4]
  have up : ∀ n, h n + B ≤ (S.d : ℝ) ^ n * (h 0 + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (abs_le.1 (hrec n)).2
      have hdn : (0 : ℝ) ≤ S.d := by linarith
      calc h (n + 1) + B ≤ S.d * (h n + B) := by nlinarith
        _ ≤ S.d * ((S.d : ℝ) ^ n * (h 0 + B)) := mul_le_mul_of_nonneg_left ih hdn
        _ = (S.d : ℝ) ^ (n + 1) * (h 0 + B) := by ring
  by_cases hN : ∃ N, B < h N
  · obtain ⟨N, hN⟩ := hN
    have hDPowPos : (0 : ℝ) < (S.d : ℝ) ^ N := by positivity
    refine ⟨(h N - B) / (S.d : ℝ) ^ N, h 0 + B, div_pos (by linarith) hDPowPos, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n hLe35 => ⟨?_, ?_⟩⟩
    · have low : ∀ n, N ≤ n → (S.d : ℝ) ^ (n - N) * (h N - B) ≤ h n - B := by
        intro n hLe35
        induction n, hLe35 using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have := (abs_le.1 (hrec n)).1
          have hdn : (0 : ℝ) ≤ S.d := by linarith
          calc (S.d : ℝ) ^ (n + 1 - N) * (h N - B) = S.d * ((S.d : ℝ) ^ (n - N) * (h N - B)) := by
                rw [Nat.sub_add_comm hn, pow_succ]; ring
            _ ≤ S.d * (h n - B) := mul_le_mul_of_nonneg_left ih hdn
            _ ≤ h (n + 1) - B := by nlinarith
      have hPowSplit : (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (S.d : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hLe35]
      have := low n hLe35
      change (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n ≤ h n
      have he : (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (h N - B) := by
        rw [hPowSplit]; field_simp
      linarith
    · change h n ≤ (h 0 + B) * (S.d : ℝ) ^ n
      have := up n
      nlinarith
  · simp only [not_exists, not_lt] at hN
    exfalso
    obtain ⟨K, hKf, hK, -⟩ := S.exists_number_field_containing_orbit x
    obtain ⟨m, n, hmn, c, hc⟩ := Scheme2.exists_proportional_of_bounded_height ⟨K, hKf⟩ (fun n => S.map_mem2^[n] x)
      (fun n i => hK n i) (fun n => S.iterate_ne_zero_of_has_dense_range hx n) B hN
    exact S.iterate_ne_smul_iterate hx hn hmn c hc
theorem Scheme2.logHeight_iterate_le {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] {d : ℕ} (hd : 2 ≤ d) (F : ι → MvPolynomial ι K) (hF : ∀ i, (F i).IsHomogeneous d) :
    ∃ B : ℝ, ∀ (z : ι → K) (n : ℕ), Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
  classical
  let G : Option ι → MvPolynomial (Option ι) K :=
    fun o => o.elim (MvPolynomial.X none ^ d) fun i => MvPolynomial.rename some (F i)
  have hG : ∀ o, (G o).IsHomogeneous d := by
    rintro (_ | i)
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · exact (hF i).rename_isHomogeneous
  have hEvalEq : ∀ y : ι → K, (fun o => MvPolynomial.eval (fun o : Option ι => o.elim 1 y) (G o)) =
      fun o : Option ι => o.elim 1 fun i => MvPolynomial.eval y (F i) := by
    intro y
    funext o
    rcases o with _ | i
    · simp [G]
    · simp only [G, Option.elim_some, MvPolynomial.eval_rename]
      rfl
  set B := Real.log (max (Height.mulHeightBound G) 1) with hBDef
  have hB : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨B, fun z n => ?_⟩
  have key : ∀ n : ℕ, Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) + B ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Height.logHeight_eval_le hG
        (fun o : Option ι => o.elim 1 ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      rw [hEvalEq] at h1
      rw [Function.iterate_succ_apply', pow_succ]
      have h0 := Height.logHeight_nonneg (fun o : Option ι => o.elim 1
        ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      nlinarith
  linarith [key n]

theorem Scheme2.height_coord_iterate_le (S : Scheme2 Qbar) (x : S.ι → Qbar) : ∃ C : ℝ, ∀ n j, algebraicTupleLogHeight ![1, S.map_mem2^[n] x j] ≤ C * S.d ^ n := by
  classical
  let c : S.ι ⊕ (Σ i, (S.F i).support) → Qbar := Sum.elim x fun p => (S.F p.1).coeff p.2
  let K := HeightElimination.gen c
  have hx : ∀ i, x i ∈ K.F := fun i => HeightElimination.mem_gen2 c (Sum.inl i)
  have hF : ∀ i, S.F i ∈ Set.range (MvPolynomial.map (algebraMap K.F Qbar)) := by
    intro i
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact ⟨⟨_, HeightElimination.mem_gen2 c (Sum.inr ⟨i, ⟨m, hm⟩⟩)⟩, rfl⟩
  choose forms3 hFMem using hF
  have hom : ∀ i, (forms3 i).IsHomogeneous S.d := by
    intro i m hm
    apply S.mapFilt i
    rw [← hFMem i, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K.F Qbar).injective).mpr hm
  obtain ⟨B, hB⟩ := Scheme2.logHeight_iterate_le S.two_le forms3 hom
  let z : S.ι → K.F := fun i => ⟨x i, hx i⟩
  have happ : ∀ y : S.ι → K.F, S.map_mem2 (fun i => (y i : Qbar)) =
      fun i => ((MvPolynomial.eval y (forms3 i) : K.F) : Qbar) := by
    intro y
    funext i
    show MvPolynomial.aeval _ (S.F i) = _
    rw [← hFMem i, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left (algebraMap K.F Qbar) (RingHom.id _) y (forms3 i)).symm
  have hIterEq : ∀ n, S.map_mem2^[n] x =
      fun i => (((fun y i => MvPolynomial.eval y (forms3 i))^[n] z i : K.F) : Qbar) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, happ]
  refine ⟨(Height.logHeight (fun o : Option S.ι => o.elim 1 z) + B) / Module.finrank ℚ K.F,
    fun n j => ?_⟩
  have hw : ![(1 : Qbar), S.map_mem2^[n] x j] = fun k => ((((fun o : Option S.ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (forms3 i))^[n] z)) ∘ ![none, some j]) k : K.F) : Qbar) := by
    rw [hIterEq]
    funext k
    fin_cases k <;> rfl
  rw [hw, affineHeight_comp_embedding]
  have hr : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
  calc _ ≤ _ := Height.logHeight_comp_le _ _
    _ ≤ _ := hB z n
    _ = _ := mul_comm _ _
theorem Scheme2.ne_ideal_of_isBetweenAt (S : Scheme2 Qbar) {D : Ideal S.R} (hD : S.IsPrimeDivisor D) : D ≠ S.I := by
  rintro rfl
  obtain ⟨-, -, hDProp⟩ := hD
  let y : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i))
  have hy : AlgebraicIndependent Qbar y := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (aeval y : MvPolynomial (Fin S.n) Qbar →ₐ[Qbar] S.R ⧸ S.I) =
        (Ideal.Quotient.mkₐ Qbar S.I).comp (rename Sum.inl) := by
      ext i; simp [y]
    rw [hcomp, injective_iff_map_eq_zero]
    intro P hP
    exact S.indep P (Ideal.Quotient.eq_zero_iff_mem.mp hP)
  have hle := hy.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hle
  have hfin : Algebra.trdeg Qbar (S.R ⧸ S.I) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans hDProp.le) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at hDProp hle
  norm_cast at hDProp hle
  omega

theorem Scheme2.exists_homogeneous_mem_not_mem_ideal (S : Scheme2 Qbar) {D : Ideal S.R} (hD : S.IsPrimeDivisor D) (h : S.IsExceptional D) :
    ∃ (m : ℕ) (g : S.R), g.IsHomogeneous m ∧ g ∉ S.I ∧ g ∈ D := by
  have hT : S.ShiftChainCondition := fun p hp hp0 => absurd (Nat.cast_eq_zero.mp hp0) hp.ne_zero
  have hH : Hom D := S.shiftChain_finitePreimage hT hD h
  obtain ⟨P, hPMem, hNotMem58⟩ : ∃ P ∈ D, P ∉ S.I := by
    by_contra hc
    push Not at hc
    exact S.ne_ideal_of_isBetweenAt hD (le_antisymm (fun P hP => hc P hP) hD.2.1)
  by_contra hc
  push Not at hc
  apply hNotMem58
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => ?_
  by_contra hm
  exact hc m _ (homogeneousComponent_isHomogeneous m P) hm (hH P hPMem m)

theorem Scheme2.push_iterate_le_defectIdeal (S : Scheme2 Qbar) {x : S.ι → Qbar} {D : Ideal S.R} (h : D ≤ defectIdeal Qbar x) (j : ℕ) :
    S.push^[j] D ≤ defectIdeal Qbar (S.map_mem2^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.defectIdeal_map_eq_push]
    exact Ideal.comap_mono ih

theorem Scheme2.exists_mem_eval_ne_zero (S : Scheme2 Qbar) {x} (hx : S.HasDenseRange x) {D} (hD : S.IsPrimeDivisor D) (h : S.IsExceptional D) : ∃ P ∈ D, eval x P ≠ 0 := by
  have key : ∀ (y : S.ι → Qbar) (P : S.R), (aeval y : S.R →ₐ[Qbar] Qbar) P = eval y P := fun _ _ => rfl
  by_contra hc
  push Not at hc
  have hle : D ≤ defectIdeal Qbar x := fun P hP => by
    rw [defectIdeal, RingHom.mem_ker, key]
    exact hc P hP
  obtain ⟨π, hπ, hper⟩ := (S.finitePreimages_iff hD).1 h
  have hfix : S.push^[π] D = D := (hper D hD).2 rfl
  obtain ⟨m, g, hg, hgProp, hgRest⟩ := S.exists_homogeneous_mem_not_mem_ideal hD h
  obtain ⟨j, hj⟩ := hx.2 0 π m g hπ hg hgProp
  rw [zero_add] at hj
  have hD' : D ≤ defectIdeal Qbar (S.map_mem2^[π * j] x) := by
    have hFix := S.push_iterate_le_defectIdeal hle (π * j)
    rwa [Function.iterate_mul, Function.iterate_fixed hfix] at hFix
  have hRepZero := hD' hgRest
  rw [defectIdeal, RingHom.mem_ker, key] at hRepZero
  exact hj hRepZero

namespace InfiniteDepthScaling
variable (σ : InfiniteDepthScaling) {ι : Type} [Fintype ι]
def iteratePoint (S : Scheme2 Qbar) (x : S.ι → Qbar) (n : σ.I → ℕ) : S.ι → σ.Q := fun j => ((fun i => S.map_mem2^[n i] x j : σ.I → Qbar) : σ.Q)
def IsComparableToPower (d : ℕ) (n : σ.I → ℕ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in σ.U, c * d ^ n i ≤ σ.J i ∧ σ.J i ≤ C * d ^ n i
theorem on_map_of_algebra {Ω : Type} [Field Ω] [Algebra Qbar Ω] (S : Scheme2 Qbar) {y : S.ι → Ω} (hy : S.On2 y) :
    S.On2 (S.map_mem2 y) := by
  intro P hP
  have h := hy (S.maps P hP)
  rw [defectIdeal, RingHom.mem_ker, MvPolynomial.aeval_bind₁] at h
  rw [defectIdeal, RingHom.mem_ker]
  exact h

theorem on_iterate_of_algebra {Ω : Type} [Field Ω] [Algebra Qbar Ω] (S : Scheme2 Qbar) {y : S.ι → Ω} (hy : S.On2 y)
    (m : ℕ) : S.On2 (S.map_mem2^[m] y) := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact on_map_of_algebra S ih

theorem on_ultraOrbit (S : Scheme2 Qbar) {x} (hx : S.On2 x) (n : σ.I → ℕ) : S.On2 (σ.iteratePoint S x n) := by
  intro P hP
  rw [defectIdeal, RingHom.mem_ker]
  let φ : (σ.I → Qbar) →ₐ[Qbar] σ.Q := { Germ.coeRingHom (σ.U : Filter σ.I) with commutes' := fun _ => rfl }
  have hφ : σ.iteratePoint S x n = fun j => φ (fun i => S.map_mem2^[n i] x j) := rfl
  have hP0 : aeval (fun j i => S.map_mem2^[n i] x j) P = 0 := by
    funext i
    have h := on_iterate_of_algebra S hx (n i) hP
    rw [defectIdeal, RingHom.mem_ker] at h
    have e := MvPolynomial.comp_aeval_apply (fun j i => S.map_mem2^[n i] x j) (Pi.evalAlgHom Qbar (fun _ => Qbar) i) P
    simpa using e.trans h
  rw [hφ, ← MvPolynomial.comp_aeval_apply, hP0, map_zero]
theorem map_ultraOrbit_eq_succ (S : Scheme2 Qbar) (x) (n : σ.I → ℕ) : S.map_mem2 (σ.iteratePoint S x n) = σ.iteratePoint S x fun i => n i + 1 := by
  funext j
  have key : ∀ (f : S.ι → σ.I → Qbar) (P : MvPolynomial S.ι Qbar),
      aeval (fun k => ((f k : σ.I → Qbar) : σ.Q)) P = ((fun i => aeval (fun k => f k i) P : σ.I → Qbar) : σ.Q) := by
    intro f P
    have h1 : (fun i => aeval (fun k => f k i) P) = eval₂ (Pi.constRingHom σ.I Qbar) f P := by
      funext i
      exact (MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : σ.I => Qbar) i)
        (Pi.constRingHom σ.I Qbar) f P).symm
    rw [h1]
    exact (MvPolynomial.eval₂_comp_left (Germ.coeRingHom (σ.U : Filter σ.I)) (Pi.constRingHom σ.I Qbar) f P).symm
  show aeval (fun k => ((fun i => S.map_mem2^[n i] x k : σ.I → Qbar) : σ.Q)) (S.F j) = _
  rw [key]
  congr 1
  funext i
  rw [Function.iterate_succ_apply']
  rfl
theorem IsComparableToPower.sub2 {σ : InfiniteDepthScaling} {d : ℕ} {n : σ.I → ℕ} (h : σ.IsComparableToPower d n) (hd : 0 < d) (u : ℕ) :
    (∀ᶠ i in σ.U, u ≤ n i) ∧ σ.IsComparableToPower d fun i => n i - u := by
  obtain ⟨c, C, hc, homogeneousEvaluation⟩ := h
  have hDegNe4 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdu : (0 : ℝ) < (d : ℝ) ^ u := pow_pos (by exact_mod_cast hd) u
  have hIndexJ : ∀ᶠ i in σ.U, |C| * (d : ℝ) ^ u < σ.J i := σ.first_supplement_of_conjugation.eventually (eventually_gt_atTop _)
  have hu : ∀ᶠ i in σ.U, u ≤ n i := by
    filter_upwards [homogeneousEvaluation, hIndexJ] with i hi hJi
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (d : ℝ) ^ n i ≤ (d : ℝ) ^ u := pow_le_pow_right₀ hDegNe4 hlt.le
    have h2 : C * (d : ℝ) ^ n i ≤ |C| * (d : ℝ) ^ u :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    linarith [hi.2]
  refine ⟨hu, c * (d : ℝ) ^ u, C * (d : ℝ) ^ u, mul_pos hc hdu, ?_⟩
  filter_upwards [homogeneousEvaluation, hu] with i hi hui
  have e : (d : ℝ) ^ n i = (d : ℝ) ^ u * (d : ℝ) ^ (n i - u) := by
    rw [← pow_add, Nat.add_sub_cancel' hui]
  rw [e] at hi
  exact ⟨by rw [mul_assoc]; exact hi.1, by rw [mul_assoc]; exact hi.2⟩
theorem ultraOrbit_small (S : Scheme2 Qbar) (x) (n : σ.I → ℕ) (h : σ.IsComparableToPower S.d n) (j) : σ.Small2 (σ.iteratePoint S x n j) := by
  obtain ⟨K, hK, hmem, -⟩ := S.exists_number_field_containing_orbit x
  have hrep : ∀ᶠ i in σ.U, σ.rep (σ.iteratePoint S x n j) i = S.map_mem2^[n i] x j :=
    σ.rep_coe fun i => S.map_mem2^[n i] x j
  refine ⟨⟨Module.finrank ℚ K, hrep.mono fun i hi => ?_⟩, ?_, ?_⟩
  · rw [hi]
    have hIndexWeightEq := minpoly.natDegree_le (A := ℚ) (⟨_, hmem (n i) j⟩ : K)
    rwa [IntermediateField.minpoly_eq] at hIndexWeightEq
  · obtain ⟨C, hC⟩ := badPlaceMass_bounded_on_field K
    refine le_antisymm ?_ bot_le
    rw [scaledBadPlaceMass, ultralimit_eq_scaled_ultralimit_of_real]
    calc σ.scaledUltralimit (fun i => ENNReal.ofReal (badPlaceMass (σ.rep (σ.iteratePoint S x n j) i)))
        ≤ σ.scaledUltralimit (fun _ => ENNReal.ofReal C) := σ.scaled_ultralimit_le_of_eventually (hrep.mono fun i hi => by
          rw [hi]; exact ENNReal.ofReal_le_ofReal (hC _ (hmem _ _)))
      _ = 0 := σ.scaled_ultralimit_const_eq_zero ENNReal.ofReal_ne_top
  · obtain ⟨c, _, hc, hIndexJ⟩ := h
    obtain ⟨C, hC⟩ := S.height_coord_iterate_le x
    have hRepOne : ∀ᶠ i in σ.U, σ.rep 1 i = 1 :=
      (σ.eventually_rep_field_ops 1 1 1 0).mono fun i hi => by simpa using hi.2.2.2.2.1
    have hf : ∀ᶠ i in σ.U, (fun l => σ.rep (![1, σ.iteratePoint S x n j] l) i) = ![1, S.map_mem2^[n i] x j] :=
      (hRepOne.and hrep).mono fun i hi => by
        funext l; fin_cases l <;> simp [hi.1, hi.2]
    have hle : ∀ᶠ i in σ.U,
        c * algebraicTupleLogHeight (fun l => σ.rep (![1, σ.iteratePoint S x n j] l) i) ≤ max C 0 * σ.J i + 0 :=
      (hf.and hIndexJ).mono fun i hi' => by
        obtain ⟨hi, hJi, -⟩ := hi'
        rw [hi, add_zero]
        have hd : (0 : ℝ) ≤ (S.d : ℝ) ^ n i := by positivity
        calc c * algebraicTupleLogHeight ![1, S.map_mem2^[n i] x j] ≤ c * (max C 0 * S.d ^ n i) := by
              gcongr; exact (hC _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
          _ = max C 0 * (c * S.d ^ n i) := by ring
          _ ≤ max C 0 * σ.J i := by gcongr
    have hlim := σ.mul_ultralimit_le_of_eventually_le_add hc.le (le_max_right C 0) hle
    rw [σ.ultralimit_scale_eq_one, mul_one] at hlim
    intro htop
    change σ.ultralimitFiltration _ = ⊤ at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlim
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hlim)
theorem ultraHeight_ultraOrbit_eq (S : Scheme2 Qbar) (x : S.ι → Qbar) (n : σ.I → ℕ) :
    σ.indicatorWeight (σ.iteratePoint S x n) = σ.ultralimitFiltration fun i => algebraicTupleLogHeight (S.map_mem2^[n i] x) := by
  have h : ∀ᶠ i in σ.U, ∀ j, σ.rep (σ.iteratePoint S x n j) i = S.map_mem2^[n i] x j :=
    Filter.eventually_all.2 fun j => σ.rep_coe (fun i => S.map_mem2^[n i] x j)
  unfold indicatorWeight ultralimitFiltration
  refine Filter.limsup_congr (h.mono fun i hi => ?_)
  dsimp only
  rw [show (fun j => σ.rep (σ.iteratePoint S x n j) i) = S.map_mem2^[n i] x from funext hi]
theorem abs_height_iterate_sub_le (S : Scheme2 Qbar) (u : ℕ) : ∃ B : ℝ, ∀ y : S.ι → Qbar, S.On2 y →
    |algebraicTupleLogHeight (S.map_mem2^[u] y) - (S.d : ℝ) ^ u * algebraicTupleLogHeight y| ≤ B := by
  obtain ⟨C, hC⟩ := S.abs_height_map_sub_le
  induction u with
  | zero => exact ⟨0, fun y _ => by simp⟩
  | succ u ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨C + S.d * B, fun y hy => ?_⟩
    have hon : ∀ m : ℕ, S.On2 (S.map_mem2^[m] y) := by
      intro m
      induction m with
      | zero => exact hy
      | succ m hm => rw [Function.iterate_succ_apply']; exact PolarizedDynamicalSystem.On2.map_mem2 hm
    have h1 := hC _ (hon u)
    have h2 := hB y hy
    have hd : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
    rw [Function.iterate_succ_apply']
    calc |algebraicTupleLogHeight (S.map_mem2 (S.map_mem2^[u] y)) - (S.d : ℝ) ^ (u + 1) * algebraicTupleLogHeight y|
        = |(algebraicTupleLogHeight (S.map_mem2 (S.map_mem2^[u] y)) - S.d * algebraicTupleLogHeight (S.map_mem2^[u] y)) +
            S.d * (algebraicTupleLogHeight (S.map_mem2^[u] y) - (S.d : ℝ) ^ u * algebraicTupleLogHeight y)| := by ring_nf
      _ ≤ |algebraicTupleLogHeight (S.map_mem2 (S.map_mem2^[u] y)) - S.d * algebraicTupleLogHeight (S.map_mem2^[u] y)| +
            |(S.d : ℝ) * (algebraicTupleLogHeight (S.map_mem2^[u] y) - (S.d : ℝ) ^ u * algebraicTupleLogHeight y)| := abs_add_le _ _
      _ ≤ C + S.d * B := by
        rw [abs_mul, abs_of_nonneg hd]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd)
theorem height_iterate_comparable_scale (S : Scheme2 Qbar) {x} (hx : S.HasDenseRange x) (hn : 1 < S.n) (n : σ.I → ℕ)
    (h : σ.IsComparableToPower S.d n) : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ᶠ i in σ.U, a * σ.J i ≤ algebraicTupleLogHeight (S.map_mem2^[n i] x) ∧ algebraicTupleLogHeight (S.map_mem2^[n i] x) ≤ b * σ.J i := by
  obtain ⟨c, C, hc, hHeight⟩ := h
  obtain ⟨c', C', hc', hHeightIter⟩ := S.height_iterate_between_pow hx hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hHeightIter
  have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
  have hnN : ∀ᶠ i in σ.U, N ≤ n i := (IsComparableToPower.sub2 ⟨c, C, hc, hHeight⟩ hd N).1
  refine ⟨c' / max C 1, max (C' / c) 0, div_pos hc' (lt_of_lt_of_le one_pos (le_max_right _ _)),
    le_max_right _ _, (hHeight.and hnN).mono fun i ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := hN (n i) h3
  have hp : (0 : ℝ) < (S.d : ℝ) ^ n i := pow_pos (Nat.cast_pos.2 hd) _
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc c' * σ.J i ≤ c' * (max C 1 * (S.d : ℝ) ^ n i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) hc'.le
      _ = c' * (S.d : ℝ) ^ n i * max C 1 := by ring
      _ ≤ algebraicTupleLogHeight (S.map_mem2^[n i] x) * max C 1 := mul_le_mul_of_nonneg_right h4 hM.le
  · calc algebraicTupleLogHeight (S.map_mem2^[n i] x) ≤ C' * (S.d : ℝ) ^ n i := h5
      _ = C' / c * (c * (S.d : ℝ) ^ n i) := by field_simp
      _ ≤ max (C' / c) 0 * σ.J i := by
        apply mul_le_mul (le_max_left _ _) h1 (mul_pos hc hp).le (le_max_right _ _)
theorem ultraHeight_ultraOrbit_finite_scaling (S : Scheme2 Qbar) {x} (hx : S.HasDenseRange x) (hn : 1 < S.n) (n : σ.I → ℕ) (h : σ.IsComparableToPower S.d n) :
    σ.indicatorWeight (σ.iteratePoint S x n) ≠ 0 ∧ σ.indicatorWeight (σ.iteratePoint S x n) ≠ ⊤ ∧
      ∀ u : ℕ, (S.d : ℝ≥0∞) ^ u * σ.indicatorWeight (σ.iteratePoint S x fun i => n i - u) = σ.indicatorWeight (σ.iteratePoint S x n) := by
  obtain ⟨a, b, ha, hb, hab⟩ := σ.height_iterate_comparable_scale S hx hn n h
  rw [σ.ultraHeight_ultraOrbit_eq]
  refine ⟨?_, ?_, fun u => ?_⟩
  · intro h0
    have := σ.mul_ultralimit_le_of_eventually_le_add (f := σ.J) (g := fun i => algebraicTupleLogHeight (S.map_mem2^[n i] x)) (C := 0) ha.le zero_le_one
      (hab.mono fun i hi => by simpa using hi.1)
    rw [h0, σ.ultralimit_scale_eq_one, mul_zero, mul_one] at this
    exact (ENNReal.ofReal_pos.2 ha).ne' (nonpos_iff_eq_zero.1 this)
  · have := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => algebraicTupleLogHeight (S.map_mem2^[n i] x)) (g := σ.J) (C := 0) zero_le_one hb
      (hab.mono fun i hi => by simpa using hi.2)
    rw [σ.ultralimit_scale_eq_one, mul_one, ENNReal.ofReal_one, one_mul] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  · rw [σ.ultraHeight_ultraOrbit_eq]
    obtain ⟨B, hB⟩ := abs_height_iterate_sub_le S u
    have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
    have hon : ∀ m : ℕ, S.On2 (S.map_mem2^[m] x) := by
      intro m
      induction m with
      | zero => exact hx.1
      | succ m hm => rw [Function.iterate_succ_apply']; exact PolarizedDynamicalSystem.On2.map_mem2 hm
    have homogeneousEvaluation : ∀ᶠ i in σ.U, |algebraicTupleLogHeight (S.map_mem2^[n i] x) - (S.d : ℝ) ^ u * algebraicTupleLogHeight (S.map_mem2^[n i - u] x)| ≤ B :=
      (IsComparableToPower.sub2 h hd u).1.mono fun i hi => by
        have := hB _ (hon (n i - u))
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hi] at this
    have hdu : (0 : ℝ) ≤ (S.d : ℝ) ^ u := pow_nonneg (Nat.cast_nonneg _) _
    have e : ENNReal.ofReal ((S.d : ℝ) ^ u) = (S.d : ℝ≥0∞) ^ u := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h1 := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => algebraicTupleLogHeight (S.map_mem2^[n i] x)) (g := fun i => algebraicTupleLogHeight (S.map_mem2^[n i - u] x))
      (C := B) zero_le_one hdu (homogeneousEvaluation.mono fun i hi => by linarith [(abs_le.1 hi).2])
    have h2 := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => algebraicTupleLogHeight (S.map_mem2^[n i - u] x)) (g := fun i => algebraicTupleLogHeight (S.map_mem2^[n i] x))
      (C := B) hdu zero_le_one (homogeneousEvaluation.mono fun i hi => by linarith [(abs_le.1 hi).1])
    rw [ENNReal.ofReal_one, one_mul, e] at h1 h2
    exact le_antisymm h2 h1
theorem finrank_gen_le_prod_degree (y : ι → Qbar) :
    Module.finrank ℚ (HeightElimination.gen y).F ≤ ∏ j, (minpoly ℚ (y j)).natDegree := by
  classical
  have key : ∀ s : Finset ι, Module.finrank ℚ (IntermediateField.adjoin ℚ (y '' s)) ≤
      ∏ j ∈ s, (minpoly ℚ (y j)).natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      exact le_of_eq Finset.prod_empty.symm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
        IntermediateField.adjoin_union]
      refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (y a)).isIntegral
  have hu := key Finset.univ
  rw [Finset.coe_univ, Set.image_univ] at hu
  exact hu

theorem ultraLimit_sum_eq_zero (f : ι → σ.I → ℝ) (hf : ∀ j, σ.ultralimitFiltration (f j) = 0) :
    (σ.ultralimitFiltration fun i => ∑ j, f j i) = 0 := by
  classical
  have key : ∀ s : Finset ι, (σ.ultralimitFiltration fun i => ∑ j ∈ s, f j i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [σ.ultralimit_eq_scaled_ultralimit_of_real] using σ.scaled_ultralimit_const_eq_zero (c := 0) ENNReal.zero_ne_top
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_antisymm ((σ.ultralimit_add_le _ _).trans (by rw [hf a, ih, zero_add])) (by simp)
  exact key Finset.univ

theorem ultraHeight_le_of_coords_subset {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0)
    (h : ∀ j, ∃ k, a j = b k) : σ.indicatorWeight a ≤ σ.indicatorWeight b := by
  have key := σ.mul_height_le_of_valuation_bound2 a b ha 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    unfold maxValuation2
    refine Finset.sup_le fun j _ => ?_
    obtain ⟨k, hk⟩ := h j
    rw [hk]
    exact Finset.le_sup (f := fun k => O.valuation (b k)) (Finset.mem_univ k)
  simpa using key

theorem ultraHeight_ne_top_of_coords (x : ι → σ.Q) (h : ∀ j, σ.indicatorWeight ![1, x j] ≠ ⊤) :
    σ.indicatorWeight (fun o : Option ι => o.elim 1 x) ≠ ⊤ := by
  classical
  have key : ∀ s : Finset ι,
      σ.indicatorWeight (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun o : Option ι => o.elim 1 fun j => if j ∈ (∅ : Finset ι) then x j else 1) = fun _ => 1 := by
        funext o
        cases o <;> simp
      rw [h1, σ.ultralimit_height_const]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have hz : (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ 0 := fun h0 => by
        simpa using congrFun h0 none
      have hWitness : (![1, x a] : Fin 2 → σ.Q) ≠ 0 := fun h0 => by
        simpa using congrFun h0 0
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h a⟩) ?_
      rw [← σ.ultralimit_height_outer_mul hz hWitness]
      refine σ.ultraHeight_le_of_coords_subset (fun h0 => by simpa using congrFun h0 none) ?_
      rintro (_ | j)
      · exact ⟨(none, 0), by simp⟩
      · by_cases hj : j = a
        · subst hj
          exact ⟨(none, 1), by simp⟩
        · by_cases hs : j ∈ s
          · exact ⟨(some j, 0), by simp [hj, hs]⟩
          · exact ⟨(none, 0), by simp [hj, hs]⟩
  simpa using key Finset.univ

theorem degree_and_height_bounds_of_small (x : ι → σ.Q) (h : ∀ j, σ.Small2 (x j)) : (∃ d, ∀ᶠ i in σ.U,
    Module.finrank ℚ (HeightElimination.gen fun j => σ.rep (x j) i).F = d) ∧ (σ.ultralimitFiltration fun i => ∑ j, badPlaceMass (σ.rep (x j) i)) = 0 ∧
    (σ.ultralimitFiltration fun i => Real.log |(NumberField.discr (HeightElimination.gen fun j => σ.rep (x j) i).F : ℝ)|) = 0 ∧ σ.indicatorWeight x ≠ ⊤ := by
  have hSumZero : (σ.ultralimitFiltration fun i => ∑ j, badPlaceMass (σ.rep (x j) i)) = 0 :=
    σ.ultraLimit_sum_eq_zero (fun j i => badPlaceMass (σ.rep (x j) i)) fun j => (h j).2.1
  obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ i in σ.U, Module.finrank ℚ (HeightElimination.gen fun j => σ.rep (x j) i).F = d := by
    choose D hD using fun j => (h j).1
    have hB : ∀ᶠ i in σ.U, ∃ a : Fin (∏ j, D j + 1),
        Module.finrank ℚ (HeightElimination.gen fun j => σ.rep (x j) i).F = a := by
      filter_upwards [Filter.eventually_all.2 hD] with i hi
      refine ⟨⟨_, Nat.lt_succ_of_le ((finrank_gen_le_prod_degree _).trans ?_)⟩, rfl⟩
      exact Finset.prod_le_prod fun j _ => hi j
    obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 hB
    exact ⟨a, ha⟩
  refine ⟨⟨d, hd⟩, hSumZero, ?_, ?_⟩
  · have key := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => Real.log |(NumberField.discr (HeightElimination.gen fun j => σ.rep (x j) i).F : ℝ)|)
      (g := fun i => ∑ j, badPlaceMass (σ.rep (x j) i)) (p := 1) (q := (d : ℝ) ^ 3) (C := 0) zero_le_one
      (by positivity) (by
        filter_upwards [hd] with i hi
        have hle := log_discr_gen_le fun j => σ.rep (x j) i
        rw [hi] at hle
        linarith)
    rw [hSumZero, mul_zero, ENNReal.ofReal_one, one_mul] at key
    exact le_antisymm key (by simp)
  · by_cases hx : x = 0
    · rw [hx, show (0 : ι → σ.Q) = fun _ => 0 from rfl, σ.ultralimit_height_const]
      exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top (σ.ultraHeight_ne_top_of_coords x fun j => (h j).2.2)
        (σ.ultraHeight_le_of_coords_subset hx fun j => ⟨some j, rfl⟩)
theorem minpoly_degree_le_mul_of_mem_sup {x y z : Qbar} (hz : z ∈ ℚ⟮x⟯ ⊔ ℚ⟮y⟯) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz⟩ : ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) := minpoly.natDegree_le _
    _ ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ := finrank_sup_le _ _
    _ = _ := by rw [adjoin.finrank hx, adjoin.finrank hy]

theorem max_one_mul_max_one_le {M : Type} [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]
    {x y s : M} (h1 : 1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hxy : x * y ≤ s) : max 1 x * max 1 y ≤ s := by
  rcases le_total 1 x with h | h <;> rcases le_total 1 y with h' | h'
  · rwa [max_eq_right h, max_eq_right h']
  · rwa [max_eq_right h, max_eq_left h', mul_one]
  · rwa [max_eq_left h, max_eq_right h', one_mul]
  · rwa [max_eq_left h, max_eq_left h', one_mul]

theorem ultraHeight_le_add_of_valuation_bound {a b c g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over Qbar O →
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) :
    σ.indicatorWeight ![1, c] ≤ σ.indicatorWeight ![1, a] + σ.indicatorWeight ![1, b] := by
  have hNonzero : ∀ t : σ.Q, (![1, t] : Fin 2 → σ.Q) ≠ 0 := fun t ht => by
    simpa using congr_fun ht 0
  rw [← σ.ultralimit_height_outer_mul (hNonzero a) (hNonzero b)]
  have key := σ.mul_height_le_of_valuation_bound2 ![1, c] (fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2) (hNonzero c) 1 1 hg
    (fun O hO => by
      have hWitness : ∀ t : σ.Q, maxValuation2 O ![1, t] = max 1 (O.valuation t) := fun t => by
        simp [maxValuation2, Fin.univ_succ]
      have hle : ∀ p : Fin 2 × Fin 2, O.valuation (![1, a] p.1 * ![1, b] p.2) ≤
          maxValuation2 O fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2 := fun p =>
        Finset.le_sup (f := fun p : Fin 2 × Fin 2 => O.valuation (![1, a] p.1 * ![1, b] p.2))
          (Finset.mem_univ p)
      rw [pow_one, pow_one, hWitness]
      refine (h O hO).trans (max_one_mul_max_one_le ?_ ?_ ?_ ?_)
      · simpa using hle (0, 0)
      · simpa using hle (1, 0)
      · simpa using hle (0, 1)
      · simpa using hle (1, 1))
  simpa using key

theorem small_algebraMap (c : Qbar) : σ.Small2 (algebraMap Qbar σ.Q c) := by
  have hrep : ∀ᶠ i in σ.U, σ.rep (algebraMap Qbar σ.Q c) i = c :=
    (σ.eventually_rep_field_ops 0 0 c 0).mono fun i h => h.2.2.2.2.1
  refine ⟨⟨(minpoly ℚ c).natDegree, hrep.mono fun i hi => by rw [hi]⟩, ?_, ?_⟩
  · have hle := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => badPlaceMass (σ.rep (algebraMap Qbar σ.Q c) i)) (g := fun _ => 0)
      (p := 1) (q := 1) (C := badPlaceMass c) zero_le_one zero_le_one (hrep.mono fun i hi => by simp [hi])
    have h0 : σ.ultralimitFiltration (fun _ => (0 : ℝ)) = 0 := by
      rw [ultralimit_eq_scaled_ultralimit_of_real]; exact σ.scaled_ultralimit_const_eq_zero ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_one, one_mul, h0] at hle
    exact le_antisymm hle zero_le
  · have key := σ.mul_height_le_of_valuation_bound2 ![1, algebraMap Qbar σ.Q c] (fun _ : Fin 1 => (1 : σ.Q))
      (fun h => by simpa using congr_fun h 0) 1 1 one_ne_zero (fun O hO => by
        have hc : O.valuation (algebraMap Qbar σ.Q c) ≤ 1 := O.valuation_le_one ⟨_, hO c⟩
        simp [maxValuation2, Fin.univ_succ, hc])
    rw [σ.ultralimit_height_const] at key
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top (by simpa using key)

theorem small_of_closure_height_le {a b c : σ.Q} (ha : σ.Small2 a) (hb : σ.Small2 b)
    (hc : ∀ᶠ i in σ.U, ∀ E : Subfield Qbar, σ.rep a i ∈ E → σ.rep b i ∈ E → σ.rep c i ∈ E)
    (hg : σ.indicatorWeight ![1, c] ≤ σ.indicatorWeight ![1, a] + σ.indicatorWeight ![1, b]) : σ.Small2 c := by
  obtain ⟨⟨D, hD⟩, hra, hga⟩ := ha
  obtain ⟨⟨D', hD'⟩, hDProp2, hgb⟩ := hb
  refine ⟨⟨D * D', ?_⟩, ?_, ?_⟩
  · filter_upwards [hc, hD, hD'] with i hi h1 h2
    refine (minpoly_degree_le_mul_of_mem_sup ?_).trans (Nat.mul_le_mul h1 h2)
    exact hi (ℚ⟮σ.rep a i⟯ ⊔ ℚ⟮σ.rep b i⟯).toSubfield
      ((le_sup_left : ℚ⟮σ.rep a i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
      ((le_sup_right : ℚ⟮σ.rep b i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
  · have hle := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => badPlaceMass (σ.rep c i)) (g := fun i => badPlaceMass (σ.rep a i) + badPlaceMass (σ.rep b i))
      (p := 1) (q := 1) (C := 0) zero_le_one zero_le_one (hc.mono fun i hi => by
        have := badPlaceMass_le_sum_generators ![σ.rep a i, σ.rep b i] (a := σ.rep c i) fun E hE => hi E (hE 0) (hE 1)
        simpa [Fin.sum_univ_two] using this)
    simp only [ENNReal.ofReal_one, one_mul] at hle
    have := hle.trans (σ.ultralimit_add_le _ _)
    unfold scaledBadPlaceMass at hra hDProp2 ⊢
    rw [hra, hDProp2, add_zero] at this
    exact le_antisymm this zero_le
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hga, hgb⟩) hg

theorem exists_restriction : ∃ E : IntermediateField Qbar σ.Q, ∀ a, a ∈ E ↔ σ.Small2 a := by
  refine ⟨{ carrier := {a | σ.Small2 a}
            mul_mem' := fun {a b} ha hb => σ.small_of_closure_height_le ha hb
              ((σ.eventually_rep_field_ops a b 0 0).mono fun i hi E h1 h2 => by rw [hi.2.1]; exact mul_mem h1 h2)
              (σ.ultraHeight_le_add_of_valuation_bound one_ne_zero fun O _ => by
                rw [map_one, one_mul, O.valuation.map_mul]
                exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))
            one_mem' := by simpa using σ.small_algebraMap 1
            add_mem' := fun {a b} ha hb => σ.small_of_closure_height_le ha hb
              ((σ.eventually_rep_field_ops a b 0 0).mono fun i hi E h1 h2 => by rw [hi.1]; exact add_mem h1 h2)
              (σ.ultraHeight_le_add_of_valuation_bound one_ne_zero fun O _ => by
                rw [map_one, one_mul]
                refine max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  ((O.valuation.map_add a b).trans (max_le ?_ ?_))
                · exact le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)
                · exact le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))
            zero_mem' := by simpa using σ.small_algebraMap 0
            algebraMap_mem' := σ.small_algebraMap
            inv_mem' := fun a ha => by
              by_cases h0 : a = 0
              · simpa [h0] using σ.small_algebraMap 0
              refine σ.small_of_closure_height_le (b := a) ha ha
                ((σ.eventually_rep_field_ops a a 0 0).mono fun i hi E h1 _ => by rw [hi.2.2.1]; exact inv_mem h1)
                (σ.ultraHeight_le_add_of_valuation_bound h0 fun O _ => ?_)
              have hWitness : O.valuation a ≠ 0 := by simpa using h0
              rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ hWitness, max_comm]
              exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _) }, fun _ => Iff.rfl⟩
theorem maxValuation_root_le_coeffs {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {χ : Polynomial Ω}
    (hm : χ.Monic) {a : Ω} (h : χ.eval a = 0) :
    maxValuation2 O ![1, a] ≤ maxValuation2 O fun k : Fin (χ.natDegree + 1) => χ.coeff k := by
  set M := maxValuation2 O fun k : Fin (χ.natDegree + 1) => χ.coeff k
  have hc : ∀ k, k ≤ χ.natDegree → O.valuation (χ.coeff k) ≤ M := fun k hk =>
    Finset.le_sup (f := fun k : Fin (χ.natDegree + 1) => O.valuation (χ.coeff k)) (Finset.mem_univ ⟨k, by omega⟩)
  have h1 : 1 ≤ M := by simpa [hm.coeff_natDegree] using hc _ le_rfl
  have ha : O.valuation a ≤ M := by
    by_contra hlt
    push Not at hlt
    have ha0 : O.valuation a ≠ 0 := (lt_of_lt_of_le zero_lt_one (h1.trans hlt.le)).ne'
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at h
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hlead : χ.coeff (n + 1) = 1 := hn' ▸ hm.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, hn', Finset.sum_range_succ, hlead, one_mul, add_eq_zero_iff_eq_neg] at h
    have hlt' : O.valuation (∑ i ∈ Finset.range (n + 1), χ.coeff i * a ^ i) < O.valuation (a ^ (n + 1)) := by
      refine Valuation.map_sum_lt _ (by simpa using ha0) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, map_pow, pow_succ]
      calc O.valuation (χ.coeff i) * O.valuation a ^ i ≤ M * O.valuation a ^ n :=
            mul_le_mul' (hc i (by omega)) (pow_le_pow_right₀ (h1.trans hlt.le) (by omega))
        _ < O.valuation a ^ n * O.valuation a := by
            rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt (pow_pos (zero_lt_iff.2 ha0) n)
    rw [h, Valuation.map_neg] at hlt'
    exact lt_irrefl _ hlt'
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · simpa using h1
  · simpa using ha

theorem minpoly_degree_le_of_root (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {p : Polynomial Qbar} (hp : p ≠ 0) (hc : ∀ k, p.coeff k ∈ F) {x : Qbar} (hx : p.eval x = 0) :
    (minpoly ℚ x).natDegree ≤ p.natDegree * Module.finrank ℚ F := by
  obtain ⟨q, hq⟩ : p ∈ Polynomial.lifts (algebraMap F Qbar) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩
  replace hq : q.map (algebraMap F Qbar) = p := hq
  have hNeBot9 : q ≠ 0 := by rintro rfl; exact hp (by simpa using hq.symm)
  have hAevalZero20 : Polynomial.aeval x q = 0 := by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hx]
  have hint : IsIntegral F x := IsAlgebraic.isIntegral ⟨q, hNeBot9, hAevalZero20⟩
  have hIndexWeightEq : (minpoly F x).natDegree ≤ p.natDegree := by
    rw [← hq, Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F x hAevalZero20) hNeBot9
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮x⟯ := FiniteDimensional.trans ℚ F F⟮x⟯
  have h1 := minpoly.natDegree_le (A := ℚ) (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  rw [← Module.finrank_mul_finrank ℚ F F⟮x⟯, IntermediateField.adjoin.finrank hint] at h1
  have h2 : minpoly ℚ x = minpoly ℚ (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) := by
    convert (minpoly.algebraMap_eq (A := ℚ) (algebraMap F⟮x⟯ Qbar).injective
      ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩) using 2
    rfl
  rw [h2]
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hIndexWeightEq

theorem small_of_isAlgebraic_of_badMass_zero (s : Set σ.Q) (hs : ∀ b ∈ s, σ.Small2 b) {a : σ.Q} (ha : IsAlgebraic (adjoin Qbar s) a)
    (h : σ.scaledBadPlaceMass a = 0) : σ.Small2 a := by
  obtain ⟨E, hE⟩ := σ.exists_restriction
  have hAdjoinLe : adjoin Qbar s ≤ E := IntermediateField.adjoin_le_iff.2 fun b hb => (hE b).2 (hs b hb)
  set χ : Polynomial σ.Q := (minpoly (adjoin Qbar s) a).map (algebraMap (adjoin Qbar s) σ.Q) with hχ
  have hm : χ.Monic := (minpoly.monic ha.isIntegral).map _
  have hChiEval : χ.eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have hCoeffMem : ∀ n, χ.coeff n ∈ adjoin Qbar s := fun n => by
    rw [hχ, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  have hCoeffProp : ∀ k : Fin (χ.natDegree + 1), σ.Small2 (χ.coeff k) := fun k => (hE _).1 (hAdjoinLe (hCoeffMem k))
  obtain ⟨⟨d, hd⟩, -, -, hfin⟩ := σ.degree_and_height_bounds_of_small (fun k : Fin (χ.natDegree + 1) => χ.coeff k) hCoeffProp
  refine ⟨⟨χ.natDegree * d, ?_⟩, h, ?_⟩
  · obtain ⟨P, hP, hPe⟩ := σ.exists_polynomial_rep χ
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at hChiEval
    filter_upwards [hP, hd, hPe a, σ.eventually_rep_field_ops 0 0 0 0] with i hPi hdi hSumEq43 h0
    have hNonzero : P i ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have := (HeightElimination.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).fin
    refine (minpoly_degree_le_of_root
      (HeightElimination.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).F hNonzero (fun k => ?_) ?_).trans
      (by rw [hPi.1, hdi])
    · rcases hPi.2 k with ⟨hk, -⟩ | ⟨hk, hk'⟩
      · rw [hk]
        exact zero_mem _
      · rw [hk']
        have := Polynomial.le_natDegree_of_mem_supp k hk
        exact HeightElimination.mem_gen2 (fun j : Fin (χ.natDegree + 1) => σ.rep (χ.coeff j) i) ⟨k, by omega⟩
    · rw [← hSumEq43.1, hChiEval]
      exact h0.2.2.2.2.2.2 rfl
  · have := σ.mul_height_le_of_valuation_bound2 ![1, a] (fun k : Fin (χ.natDegree + 1) => χ.coeff k) (by simp) 1 1 one_ne_zero
      fun O _ => by simpa using maxValuation_root_le_coeffs O hm hChiEval
    simp only [Nat.cast_one, one_mul] at this
    exact ne_top_of_le_ne_top hfin this
theorem minpoly_degree_le_of_sum_root {D : ℕ} (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K]
    (c : ℕ → Qbar) (hc : ∀ n ≤ D, c n ∈ K) (h0 : ∃ n ≤ D, c n ≠ 0) {x : Qbar}
    (hx : ∑ n ∈ Finset.range (D + 1), c n * x ^ n = 0) :
    (minpoly ℚ x).natDegree ≤ D * Module.finrank ℚ K := by
  classical
  set c' : ℕ → K := fun n => if h : n ≤ D then ⟨c n, hc n h⟩ else 0 with hc'
  set q : Polynomial K := ∑ n ∈ Finset.range (D + 1), Polynomial.C (c' n) * Polynomial.X ^ n with hq
  have hcoeff : ∀ m, q.coeff m = if m ∈ Finset.range (D + 1) then c' m else 0 := by
    intro m
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  obtain ⟨n₀, hn₀, hWitness20⟩ := h0
  have hNeBot9 : q ≠ 0 := by
    intro h
    have := hcoeff n₀
    rw [h, Polynomial.coeff_zero] at this
    have h' := congrArg (fun y : K => (y : Qbar)) this
    exact hWitness20 (by simpa [hc', hn₀, Nat.lt_succ_of_le hn₀] using h'.symm)
  have hAevalZero20 : Polynomial.aeval x q = 0 := by
    rw [← hx, hq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hNLe : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    simp [hc', hNLe]
  have hQDegLe : q.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hint : IsIntegral K x := (show IsAlgebraic K x from ⟨q, hNeBot9, hAevalZero20⟩).isIntegral
  have hK : (minpoly K x).natDegree ≤ D := by
    have := minpoly.degree_le_of_ne_zero K x hNeBot9 hAevalZero20
    exact (Polynomial.natDegree_le_natDegree this).trans hQDegLe
  set L : IntermediateField ℚ Qbar := (IntermediateField.adjoin K {x}).restrictScalars ℚ
  have hxL : x ∈ L := (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.mem_adjoin_simple_self K x)
  have hL : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K (IntermediateField.adjoin K {x}) :=
    (Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {x})).symm
  have hFinDim : FiniteDimensional ℚ L := by
    refine Module.finite_of_finrank_pos ?_
    rw [hL, IntermediateField.adjoin.finrank hint]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  have hMinpolyDeg := minpoly.natDegree_le (A := ℚ) (⟨x, hxL⟩ : L)
  rw [IntermediateField.minpoly_eq] at hMinpolyDeg
  calc (minpoly ℚ x).natDegree ≤ Module.finrank ℚ L := hMinpolyDeg
    _ = Module.finrank ℚ K * (minpoly K x).natDegree := by rw [hL, IntermediateField.adjoin.finrank hint]
    _ ≤ Module.finrank ℚ K * D := Nat.mul_le_mul_left _ hK
    _ = D * Module.finrank ℚ K := Nat.mul_comm _ _
theorem degreeAtMost_of_root {D : ℕ} (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (χ : Polynomial σ.Q) (h0 : χ ≠ 0)
    (hc : ∀ n, ∀ᶠ i in σ.U, σ.rep (χ.coeff n) i ∈ K) (hD : χ.natDegree ≤ D) {a : σ.Q} (h : χ.eval a = 0) :
    σ.HasDegreeBound2 a (D * Module.finrank ℚ K) := by
  classical
  have hrep : ∀ b : σ.Q, ((σ.rep b : σ.I → Qbar) : σ.Q) = b := fun b => Quotient.out_eq b
  have hK : ∀ᶠ i in σ.U, ∀ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i ∈ K :=
    (Filter.eventually_all_finset _).2 fun n _ => hc n
  have hlead : ∀ᶠ i in σ.U, σ.rep (χ.coeff χ.natDegree) i ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun hz => ?_
    apply Polynomial.leadingCoeff_ne_zero.2 h0
    rw [Polynomial.leadingCoeff, ← hrep (χ.coeff χ.natDegree)]
    exact Filter.Germ.coe_eq.2 hz
  have hsum : ((fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n :
      σ.I → Qbar) : σ.Q) = ((0 : σ.I → Qbar) : σ.Q) := by
    have e : (fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n) =
        ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n := by
      ext i
      simp [Finset.sum_apply]
    have h2 : ((∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → Qbar) : σ.Q) =
        ∑ n ∈ Finset.range (D + 1), ((σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → Qbar) : σ.Q) :=
      map_sum (Filter.Germ.coeRingHom (σ.U : Filter σ.I)) _ _
    rw [e, h2]
    simp only [Filter.Germ.coe_mul, Filter.Germ.coe_pow, hrep]
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), h]
    rfl
  filter_upwards [hK, hlead, Filter.Germ.coe_eq.1 hsum] with i hBound91 hli hSumEq43
  refine minpoly_degree_le_of_sum_root K (fun n => σ.rep (χ.coeff n) i)
    (fun n hn => hBound91 n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) ⟨_, hD, hli⟩ hSumEq43

end InfiniteDepthScaling

end
end BoundContext
