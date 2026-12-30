module

public import AbcConjecture.Foundations.JetTheory.Bands.GradingCells.SummandFibers
public import AbcConjecture.Foundations.JetTheory.Bands.GradingCells.Level

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
open Set

private def carry (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem measurableSet_carry (J i : ℕ) : MeasurableSet (carry J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem exists_of_mem_carry {J i : ℕ} (hJ : 0 < J) {q : ℝ × ℝ} (h : q ∈ carry J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have ey : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, ey]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem disjoint_carry {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => carry J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := exists_of_mem_carry i.pos h
  obtain ⟨k', h₃, h₄⟩ := exists_of_mem_carry i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem level_eq {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ carry J i) {m : ℤ}
    (hm : m = cutFloor R' (Q * J * (a + b) + 0)) :
    cutFloor R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      cutFloor R (Q * -b + (i : ℕ) / J) := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos hJ, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, cutFloor_eq hV] at hm
  rw [cutFloor_eq (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    cutFloor_eq (bound (by rwa [abs_neg]) (by positivity) ((div_le_one hJ).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] {Λ : Lev K} {α α' β β' : M.F}

omit [Infinite K] in
theorem Comm₂.opp_box (H : Comm₂ α α' β β') : Fil.Opp (α ⊞₂ β) (α' ⊞₂ β') ∧ Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') α ∧
    Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.opp₂.keeps_swap H.opp₁ H.keeps.1 H.keeps.2
  have k₁ := (H.opp₂.keeps_iff _).1 k.1
  have k₂ := (H.opp₂.keeps_iff _).1 k.2
  obtain ⟨o, par⟩ := HCone.opp_box H.opp₂ H.opp₁ k₁ k₂
  exact ⟨o, (Fil.Opp.keeps_iff o _).2 (par _ k₁ ((H.opp₁.keeps_iff _).1 H.opp₁.keeps_left)),
    (Fil.Opp.keeps_iff o _).2 (par _ k₂ ((H.opp₁.keeps_iff _).1 H.opp₁.keeps_right))⟩

omit [Infinite K] in
theorem Comm₂.keeps_cells_of_isCellular_box (H : Comm₂ α α' β β') {κ θ R e} (he : IsCellular (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    Fil.Keeps e.z e.z' (cell₃ p H.opp₁ j τ ϱ).z ∧ Fil.Keeps e.z e.z' (cell₃ p H.opp₁ j τ ϱ).z' :=
  (isCellular_cells p H.opp₁ j τ ϱ).kept_of_keeps e.opp (he.keeps H.opp_box.2.1) (he.keeps H.opp_box.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Fil.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def out (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem measurableSet_out (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (out a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem tendsto_out (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (out a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (out a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (measurableSet_out ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, out a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem d1_gradedFiber_mixture_le (H : Comm₂ α α' β β') (hβ : Fil.Opp β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : CurveFiltration Λ M)
    (hξ : ∀ t, Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') (ξ.fib t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : HarderNarasimhan.Cells M} (he : IsCellular (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : IsMix e c fun m => cell₃ p H.opp₁ j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    ValLat.d1 ((ξ.curveFiltrationGradedFiber j s c).step t) ((ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (out a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' carry J i) := by
  have ma := Φ.meas ha
  have mb := Φ.meas hb
  let k : ℤ → ℤ := fun m => if m ∈ rng e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := exists_isMix (R := ϱ * p ^ j + (rng e).sup fun m => (k m).natAbs) e
    (fun m => shiftCells (cell₃ p H.opp₁ j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (isCellular_cells p H.opp₁ j _ ϱ).range.le (by
      by_cases hm : m ∈ rng e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => keeps_shiftCells (H.keeps_cells_of_isCellular_box he j _ ϱ) _
  rw [← gradedFiber_eq_of_shift j s hc hc' ξ (fun t => he.keeps (hξ t)) fun m => H.keeps_cells_of_isCellular_box he j _ ϱ]
  have lvl := he.lvl (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, cutFloor (2 * J * (ϱ * p ^ j)) x ∈ rng e := fun x => by
    rw [rng, he.range]
    exact cutFloor_mem _ x
  refine (hc'.lvl lvl (fun ω => mem _) fun m => ((isCellular_cells p H.opp₁ j _ ϱ).lvl ha ha').shift (k m)).d1_gradedFiber_step_le
    ((isCellular_cells p hβ j _ ϱ).lvl hb' (by simpa only [neg_neg] using hb))
    ((measurableSet_out ma mb ϱ).union ((measurableSet_carry J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [out, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact level_eq (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem sqrt_le {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem exists_near_isMix (hM : M.mass = 1) (H : Comm₂ α α' β β') (hβ : Fil.Opp β' β) (ξ : CurveFiltration Λ M)
    (hξ : ∀ t, Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') (ξ.fib t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϱ₀ J : ℕ, 0 < J ∧ ∀ ϱ ≥ ϱ₀, ∀ j, ∃ (e : HarderNarasimhan.Cells M) (c : Fin J → HarderNarasimhan.Cells M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      IsCellular (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, IsMix e (c i) fun m => cell₃ p H.opp₁ j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.curveFiltrationGradedFiber j s (c i)) (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.opp₂.keeps_swap H.opp₁ H.keeps.1 H.keeps.2
  have comm : Fil.Comm (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.opp₂, H.opp₁], fun i j => by
      cases i <;> cases j
      exacts [⟨H.opp₂.keeps_left, H.opp₂.keeps_right⟩, swap, H.keeps, ⟨H.opp₁.keeps_left, H.opp₁.keeps_right⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.exists_flat_neg
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((Fil.tendsto_dist_clip ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, hAτ⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, hJ⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  obtain ⟨ϱ₀, hϱ₀⟩ := eventually_atTop.1
    ((tendsto_out (ν := ν) (Φ.meas ha) (Φ.meas hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨ϱ₀, J, Nat.cast_pos.1 hJ₀, fun ϱ hϱ j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_isCellular H.opp_box.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => exists_isMix e
    (fun m => cell₃ p H.opp₁ j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (isCellular_cells p H.opp₁ j _ ϱ).range.le)
    fun m => H.keeps_cells_of_isCellular_box he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' carry J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have ma := Φ.meas ha
    have mb := Φ.meas hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (measurableSet_carry J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (disjoint_carry ne).preimage _
    rwa [Φ.real_univ, show mass (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.curveFiltrationGradedFiber j s (c i)) (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := Fil.dist_le_dist_clip_add_of_d1_step_le (d1_gradedFiber_mixture_le H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [Fil.dist_clip_eq_of_law_eq₂ (ξ.gradedFiber_law j s _), Fil.dist_clip_eq_of_law_eq₂ (ξ.gradedFiber_law j s _), ← hB] at h₁
    have h₂ : ν.real (out (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (hϱ₀ ϱ hϱ) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := sqrt_le (measureReal_nonneg (μ := ν) (s := out (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at hJ
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left hAτ hJ₀.le]

end AbcFoundations.JetTheory
