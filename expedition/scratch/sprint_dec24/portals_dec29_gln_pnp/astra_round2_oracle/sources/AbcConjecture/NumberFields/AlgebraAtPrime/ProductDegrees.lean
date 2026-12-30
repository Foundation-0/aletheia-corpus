import AbcConjecture.NumberFields.AlgebraAtPrime.Statement
import AbcConjecture.NumberFields.UniformInequality.Gaps
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weightedDegreeLE (ω : ι → ℝ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω 0)) 0

theorem mem_weightedDegreeLE_of_le {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) :
    Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem prod_mem_weightedDegreeLE {σ : Type} (s : Finset σ) (f : σ → O K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ weightedDegreeLE p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ weightedDegreeLE p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using one_mem_weightedDegreeLE (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact dLe_mul (h a (Finset.mem_insert_self a s)) (ih fun i binFormAt => h i (Finset.mem_insert_of_mem binFormAt))

theorem map_mem_weightedDegreeLE_of_isHomogeneous {σ : Type} (φ : MvPolynomial σ K →ₐ[K] O K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weightedDegreeLE p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ weightedDegreeLE p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hdeg : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hdeg, Finset.sum_mul]
  exact prod_mem_weightedDegreeLE _ _ _ fun i _ => by rw [map_pow]; exact dLe_pow (hX i) (e i)

omit [Fact p.Prime] in
theorem deg_single_eq_mul (ω : ι → ℝ) (v : Var dep) (k : ℕ) :
    deg p ω (Finsupp.single v k) = k * (ω v.1.1 * dv p v) := by
  rw [deg, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem bar_X_mem_weightedDegreeLE (ω : ι → ℝ) (l : ι) :
    bar p (fun _ : ι => m + 1) K (X l) ∈ weightedDegreeLE p (fun _ : ι => m + 1) K ω (ω l) := by
  have hv : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : bar p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), hv⟩ : Var (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [bar, aeval_X, WittTaylor.uni_coeff_mkVar (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) hv]
    rfl
  rw [e]
  refine mem_dLe.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (deg_single_eq_mul (p := p) ω _ _).trans ?_
  simp only [dv, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem bar_binFormAt_mem_weightedDegreeLE (ω : FieldLetter r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (FieldLetter.a, i) ≤ M) (hc : ω (FieldLetter.c, i) ≤ M) :
    bar p (depEmb d r m) K (binFormAt K d r h i) ∈ weightedDegreeLE p (depEmb d r m) K ω (δ * M) := by
  refine map_mem_weightedDegreeLE_of_isHomogeneous ((bar p (depEmb d r m) K).comp (aeval ![X (FieldLetter.a, i), X (FieldLetter.c, i) - X (FieldLetter.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using mem_weightedDegreeLE_of_le ha (bar_X_mem_weightedDegreeLE (p := p) (K := K) (m := m) ω (FieldLetter.a, i))
  · simpa using Submodule.sub_mem _ (mem_weightedDegreeLE_of_le hc (bar_X_mem_weightedDegreeLE (p := p) (K := K) (m := m) ω (FieldLetter.c, i)))
      (mem_weightedDegreeLE_of_le ha (bar_X_mem_weightedDegreeLE (p := p) (K := K) (m := m) ω (FieldLetter.a, i)))

theorem bar_stepFactor_mem_weightedDegreeLE (ω : FieldLetter r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    bar p (depEmb d r m) K (stepFactor K d r κ δ i) ∈ weightedDegreeLE p (depEmb d r m) K ω
      (δ * ω (FieldLetter.c, i) + (stepExp d κ i : ℝ) * (ω (FieldLetter.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (FieldLetter.c, i'))) := by
  simp only [stepFactor, map_mul, map_pow, map_prod]
  have hP := prod_mem_weightedDegreeLE (p := p) (Finset.univ.erase i) (fun i' => bar p (depEmb d r m) K (X (FieldLetter.c, i')))
    (fun i' => ω (FieldLetter.c, i')) fun i' _ => bar_X_mem_weightedDegreeLE (p := p) (K := K) (m := m) ω (FieldLetter.c, i')
  have := dLe_mul (dLe_mul (dLe_pow (bar_X_mem_weightedDegreeLE (p := p) (K := K) (m := m) ω (FieldLetter.c, i)) δ)
    (dLe_pow (bar_X_mem_weightedDegreeLE (p := p) (K := K) (m := m) ω (FieldLetter.m, i)) (stepExp d κ i))) (dLe_pow hP (stepExp d κ i))
  convert this using 2
  ring

theorem sum_filter_lt_eq_sum_range {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_erase_const {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem sum_filter_le_add_sum_filter_lt {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem bar_stageForm_mem_weightedDegreeLE (ω : FieldLetter r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (FieldLetter.a, i) ≤ M) (hc : ∀ i, ω (FieldLetter.c, i) ≤ M)
    (hE : ∀ i, ω (FieldLetter.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (FieldLetter.c, i') ≤ E) (j : ℕ) :
    bar p (depEmb d r m) K (stageForm K d r h κ δ j) ∈ weightedDegreeLE p (depEmb d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (stepExp d κ i : ℝ)) := by
  rw [stageForm, map_mul, map_prod, map_prod]
  have h1 := prod_mem_weightedDegreeLE (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => bar p (depEmb d r m) K (binFormAt K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => bar_binFormAt_mem_weightedDegreeLE ω h hh i (ha i) (hc i)
  have h2 := prod_mem_weightedDegreeLE (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => bar p (depEmb d r m) K (stepFactor K d r κ δ i)) (fun i => (δ : ℝ) * M + (stepExp d κ i : ℝ) * E)
    fun i _ => mem_weightedDegreeLE_of_le (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (bar_stepFactor_mem_weightedDegreeLE ω κ δ i)
  refine mem_weightedDegreeLE_of_le (le_of_eq ?_) (dLe_mul h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, sum_filter_le_add_sum_filter_lt, ← Finset.sum_mul]
  ring

end F

theorem stageFormDeg : StageFormDeg := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 hjd
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (stepExp d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (GG d κ (k + 1) : ℝ) :=
    sum_filter_lt_eq_sum_range hjd (fun k => (GG d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := bar_stageForm_mem_weightedDegreeLE (p := p) (K := AbcFoundations.JetTheory.Kb p) (r := r) (m := m) (1 : FieldLetter r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [sum_erase_const hd]; linarith) (j + 1)
    refine mem_weightedDegreeLE_of_le ?_ H
    rw [hsum]
    have h1 := mul_sum_gap_le_gap_succ hd κ (j + 1)
    have h2 := gap_mono₂ hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := mul_le_gap_succ hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * GG d κ (d + 1) ≤ kA d r s l m κ := by
      have h6 : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (TT m * (l + s + 1) + GG d κ (d + 1)) h6
      unfold kA
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), GG d κ (k + 1) ≤ kA d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), GG d κ (k + 1) : ℕ) : ℝ) ≤ (kA d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ FieldLetter.a) (max (τ FieldLetter.b) (τ FieldLetter.c)) := (hτ _).trans (le_max_left _ _)
    have H := bar_stageForm_mem_weightedDegreeLE (p := p) (K := AbcFoundations.JetTheory.Kb p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ FieldLetter.a) (max (τ FieldLetter.b) (τ FieldLetter.c))) (E := ((d : ℝ) - 1) * τ FieldLetter.c + τ FieldLetter.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [sum_erase_const hd i]; linarith) (j + 1)
    refine mem_weightedDegreeLE_of_le ?_ H
    simp only [gam]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ FieldLetter.a) (max (τ FieldLetter.b) (τ FieldLetter.c)) ≤ d * κ * max (τ FieldLetter.a) (max (τ FieldLetter.b) (τ FieldLetter.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end AbcNumberFields.A
