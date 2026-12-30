module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WronskianStep

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.Elimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem DI_le_DI_of_le {c c' : ℝ} (h : c ≤ c') (Q : O K dep) : DerivativeIdeal₂ p c Q ≤ DerivativeIdeal₂ p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem D_mem {c : ℝ} {I : Mon dep} (h : deg p 1 I ≤ c) (Q : O K dep) : D p K I Q ∈ DerivativeIdeal₂ p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem deg_zero (ω : ι → ℝ) : deg p ω (0 : Mon dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem deg_single (v : Var dep) (k : ℕ) : deg p 1 (Finsupp.single v k) = k * dv p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem self_mem {c : ℝ} (h : 0 ≤ c) (Q : O K dep) : Q ∈ DerivativeIdeal₂ p c Q := by
  have h0 : D p K (0 : Mon dep) Q ∈ DerivativeIdeal₂ p c Q := D_mem (by rw [deg_zero]; exact h) Q
  rwa [D_zero] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem deg_one_nonneg (a : Mon dep) : 0 ≤ deg p 1 a := deg_nonneg (fun _ => zero_le_one) a

theorem deg_of_tw_add {I J L : Mon dep} (h : tw p L = tw p I + tw p J) : deg p 1 L = deg p 1 I + deg p 1 J := by
  rw [deg_eq_tw, deg_eq_tw, deg_eq_tw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem D_D_mem (I J : Mon dep) (Q : O K dep) : D p K I (D p K J Q) ∈ DerivativeIdeal₂ p (deg p 1 J + deg p 1 I) Q := by
  rw [← Module.End.mul_apply, D_comp, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (D_mem (by rw [deg_of_tw_add hL, add_comm]) Q)

theorem D_mem_of_mem {c : ℝ} {Q R : O K dep} (h : R ∈ DerivativeIdeal₂ p c Q) (I : Mon dep) :
    D p K I R ∈ DerivativeIdeal₂ p (c + deg p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    exact DI_le_DI_of_le (by linarith) Q (D_D_mem I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, D_mul]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (DI_le_DI_of_le ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, deg_add]
    linarith [deg_one_nonneg (p := p) q.1]

theorem D_pow_mem_derivativeIdeal (I : Mon dep) (k : ℕ) (Q : O K dep) : (D p K I ^ k) Q ∈ DerivativeIdeal₂ p (k * deg p 1 I) Q := by
  induction k with
  | zero => simpa using self_mem le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact D_mem_of_mem ih I

theorem D_pow_dEq (I : Mon dep) (k : ℕ) {Q : O K dep} {γ : ℝ} (h : Q ∈ dEq p dep K 1 γ) :
    (D p K I ^ k) Q ∈ dEq p dep K 1 (γ - k * deg p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact D_dEq I ih

omit [Fintype ι] [DecidableEq ι] in
theorem nonneg_of_dEq {Q : O K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ dEq p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← mem_dEq.1 h a ha]
  exact deg_one_nonneg a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_dEq (ω : ι → ℝ) (a : Mon dep) (c : K) : monomial a c ∈ dEq p dep K ω (deg p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section graded
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : O K dep →ₗ[K] O K dep :=
  weightedHomogeneousComponent (fun v : Var dep => (1 : ι → ℝ) v.1.1 * dv p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem isWeightedHomogeneous {Q : O K dep} {γ : ℝ} (h : Q ∈ dEq p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : Var dep => (1 : ι → ℝ) v.1.1 * dv p v) Q γ :=
  fun a ha => mem_dEq.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem comp_self {Q : O K dep} {γ : ℝ} (h : Q ∈ dEq p dep K 1 γ) : comp p dep K γ Q = Q :=
  (isWeightedHomogeneous h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem comp_of_ne {Q : O K dep} {γ δ : ℝ} (h : Q ∈ dEq p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (isWeightedHomogeneous h).weightedHomogeneousComponent_ne δ hδ

theorem comp_mem_span {c γ δ : ℝ} {Q R : O K dep} (hQ : Q ∈ dEq p dep K 1 γ) (h : R ∈ DerivativeIdeal₂ p c Q) (B : O K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : Mon dep, deg p 1 I ≤ c ∧ ∃ A ∈ weightedDegreeLE p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := D_dEq I hQ
      have hx := dEq_mul hD (monomial_mem_dEq 1 a b)
      by_cases hδ : δ = γ - deg p 1 I + deg p 1 a
      · rw [← hδ] at hx
        rw [comp_self hx]
        refine Submodule.subset_span ⟨I, hI, _, mem_dLe.2 fun a' ha' => ?_, rfl⟩
        linarith [mem_dEq.1 (monomial_mem_dEq (p := p) 1 a b) a' ha', nonneg_of_dEq h0 hD]
      · rw [comp_of_ne hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end graded

end AbcFoundations.WittJets.WittPolynomials.Elimination
