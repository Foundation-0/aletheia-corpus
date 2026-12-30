module

public import AbcConjecture.Foundations.Heights.ShearDivision.JointLaw
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ShearDivision
open Regime

section Index
variable {σ : Type} [Fintype σ]

theorem residue_prob_mono {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : pr A ≤ pr B := measureReal_mono fun ω => h ω

theorem residue_prob_nonneg (A : NameSampleSpace → Prop) : 0 ≤ pr A := measureReal_nonneg

theorem totalVariation_residues_le_add {Z : σ → NameSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    tv (UniformNameMeasure.map fun ω α => Z α ω % Q α) (Measure.pi fun α => resLaw (Q α)) ≤
      tv (UniformNameMeasure.map fun ω α => Z α ω) p + tv (p.map fun x α => x α % Q α) (Measure.pi fun α => resLaw (Q α)) := by
  have := fun α => resLaw_prob (hQ α)
  exact (totalVariation_triangle _ _ _).trans (add_le_add (totalVariation_comp_le (JetTheory.Loc.pi l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem unif_map_val {E : NameSampleSpace → σ → ZMod q} (h : Unif E) :
    UniformNameMeasure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => resLaw q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := resLaw_prob (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (loc_measurable l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _), hc]
  by_cases hin : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hin α).1 (hin α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hin]
  · obtain ⟨α, hα⟩ := not_forall.1 hin
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem totalVariation_residues_le_prob_ne {Z : σ → NameSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → NameSampleSpace → ZMod q} (h : Unif fun ω α => E α ω) :
    tv (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => resLaw q) ≤
      pr fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← unif_map_val h]
  refine (totalVariation_le_prob_ne ((JetTheory.Loc.pi l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun hne => hcon ⟨α, hne⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem exists_hat_index {Z : σ → NameSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → NameSampleSpace → ZMod q,
    (Unif fun ω α => E α ω) ∧ (pr fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      tv (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => resLaw q) := by
  obtain ⟨E₀, -, -, hE₀, -⟩ := JetTheory.exists_fresh (σ → ZMod q) ∅
  have lZ : Loc fun ω α => (Z α ω : ZMod q) := (JetTheory.Loc.pi l).comp fun x α => (x α : ZMod q)
  have lr : Loc fun ω α => Z α ω % (q : ℤ) := (JetTheory.Loc.pi l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := hE₀.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := hE₀.1
  obtain ⟨I', hI'⟩ := lZ
  obtain ⟨g, -, hg⟩ := JetTheory.conj_near (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := tv (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => resLaw q)) fun A => by
      rw [← unif_map_val hE₀, totalVariation_comm]
      have h := (abs_sub_le_iff.1 (abs_sub_le_totalVariation (UniformNameMeasure.map fun ω α => ((E₀ ω α).val : ℤ))
        (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (loc_measurable lv) MeasurableSet.of_discrete,
        map_measureReal_apply (loc_measurable lr) MeasurableSet.of_discrete] at h
      simpa [pr] using h
  exact ⟨fun α ω => variableMap₂ g E₀ ω α, hE₀.variableMap₃ g, (residue_prob_mono fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def shearHom [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem shearHom_surjective [DecidableEq σ] {α γ : σ} (hne : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (shearHom α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [shearHom, hδ, hne.symm, ← mul_assoc, hb']
  · simp [shearHom, hδ]

end Hom

variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem most_prime : ∀ᶠ p in R.most, p.2.Prime := by
  filter_upwards [R.most_mem_window, R.most_fst.eventually (tendsto_J.eventually_ge_atTop 1)] with p h hJ
  exact (R.prime_and_bounds_of_mem_window h hJ).1

theorem isBigO_most_iff {f g : ℕ × ℕ → ℝ} :
    f =O[R.most] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.mostP] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.eventually_mostPrimes₂]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, most_prime] with p hp hP using hp hP

theorem indepRes_iff {Z : σ → IntVariableSeq} : R.IndepRes Z ↔
    (fun p : ℕ × Nat.Primes => tv (UniformNameMeasure.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => resLaw (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.mostP] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact isBigO_most_iff

theorem mostPrimes_mul_pow_le_exp : ∀ᶠ p in R.mostP, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.LogScaleSq p.1) := by
  rw [R.eventually_mostPrimes₂]
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_J (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.most_mem_window, R.most_fst.eventually (tendsto_J.eventually_ge_atTop 2), R.most_fst.eventually hlog]
    with p h hJ hl _
  have hP := (R.prime_and_bounds_of_mem_window h (by linarith)).2.2.1
  have hJ0 : 0 < R.J p.1 := by linarith
  have h11 : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have hl0 : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log hJ0]
        ring
    _ ≤ Real.exp (R.LogScaleSq p.1) := by
        rw [LogScaleSq, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hl0)

theorem mul_le_exp_of_sz_lt {z : ℕ → ℝ} (hz : R.IsSize z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.Exp (cst Q))
    (h : R.sz (fun i => Real.log (Q i)) < R.sz z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have hlog : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_J
  have h₁ := hlog.add hQ.tendsto_log.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendsto h, eventually_J_pos] with i hi hJ
  have hQ0 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJ, ← Real.log_mul hJ.ne' hQ0.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJ hQ0)).1 hi).le

theorem mostPrimes_isUnit {u : IntegerSeq} (hu : R.Exp u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.mostP, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.mostPrimes_not_dvd u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem hat_map [DecidableEq σ] [DecidableEq τ] {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) {Z' : τ → IntVariableSeq}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.mostP, Function.Surjective (Φ p))
    (hZ : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.Hat Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, isBigO_of_nonneg_of_le h.2 (fun _ => residue_prob_nonneg _) (Eventually.of_forall fun p => residue_prob_mono fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (JetTheory.balanced_hom _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun hne => hcon ⟨α, hne⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (hZ p ω)) β)

end AbcFoundations.Heights.ShearDivision
