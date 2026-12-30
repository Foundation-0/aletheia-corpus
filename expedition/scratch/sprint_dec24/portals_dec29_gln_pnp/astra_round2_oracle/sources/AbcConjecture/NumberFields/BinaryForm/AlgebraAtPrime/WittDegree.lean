module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion
public import AbcConjecture.NumberFields.SharpDiscriminant.ExplicitBounds.WittHenselJets

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace WittDegree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem dLe_mono {γ γ' : ℝ} (h : γ ≤ γ') {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem C_mem_dLe (c : K) : (C c : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  classical
  refine mem_dLe.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : Var dep => ω v.1.1 * dv p v)).le
  · exact absurd rfl ha

theorem prod_pow_mem_dLe {σ : Type} (s : Finset σ) (f : σ → O K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weightedDegreeLE p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ weightedDegreeLE p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C_mem_dLe (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact dLe_mul (dLe_pow (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem aeval_mem_dLe {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → O K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ weightedDegreeLE p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ weightedDegreeLE p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (dLe_mono (hP a ha) (prod_pow_mem_dLe _ _ _ _ fun v hv => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, hv⟩

theorem weight_cast {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem peval_mem_dLe (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (O K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightedDegreeLE p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightedDegreeLE p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ weightedDegreeLE p dep K ω γ := by
  refine aeval_mem_dLe φ _ _ γ (fun v hv => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ hv)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem sum_pairWeight (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.pairWeight p δ ε) a : ℝ) := by
  rw [weight_cast]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.pairWeight]
  push_cast
  ring

theorem wittSub_isWeightedHomogeneous (n : ℕ) :
    IsWeightedHomogeneous (AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.pairWeight p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.isWeightedHomogeneous_of_bind₁_wittPolynomial p (AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.pairWeight p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.isWeightedHomogeneous_rename_wittPolynomial p 1 1 0 n
    have h1 := AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.isWeightedHomogeneous_rename_wittPolynomial p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem isobaric_bound (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.pairWeight p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := sum_pairWeight (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

theorem mul_coeff_mem (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (O K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightedDegreeLE p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightedDegreeLE p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ weightedDegreeLE p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine peval_mem_dLe m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := sum_pairWeight (p := p) 1 0 a
  have e1 := sum_pairWeight (p := p) 0 1 a
  rw [AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.wittMul_isWeightedHomogeneous p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.wittMul_isWeightedHomogeneous p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem add_coeff_mem (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (O K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightedDegreeLE p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightedDegreeLE p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ weightedDegreeLE p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact peval_mem_dLe m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    isobaric_bound m j a (AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc.wittAdd_isWeightedHomogeneous p 1 j (mem_support_iff.1 ha)) lam mu

theorem sub_coeff_mem (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (O K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightedDegreeLE p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightedDegreeLE p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ weightedDegreeLE p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact peval_mem_dLe m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    isobaric_bound m j a (wittSub_isWeightedHomogeneous j (mem_support_iff.1 ha)) lam mu

theorem teichmuller_coeff_mem (m : ℕ) (c : O K dep) (lam : ℝ) (hc : c ∈ weightedDegreeLE p dep K ω (lam / p ^ m)) (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ weightedDegreeLE p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem map_C_coeff_mem (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* O K dep) c).coeff j ∈ weightedDegreeLE p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact C_mem_dLe _

theorem X_mem_dLe (v : Var dep) : (X v : O K dep) ∈ weightedDegreeLE p dep K ω (ω v.1.1 * dv p v) := by
  classical
  refine mem_dLe.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [deg, Finsupp.weight_apply]

theorem uni_coeff_mem (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (uni p dep K l).coeff j ∈ weightedDegreeLE p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (uni p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : O K dep) := by
    simp only [uni, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine dLe_mono (le_of_eq ?_) (X_mem_dLe _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end WittDegree

open WittDegree in
theorem wittDegree : WittDegree := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨mul_coeff_mem m j hj x y lam mu hx hy, add_coeff_mem m j hj x y lam mu hx hy,
        sub_coeff_mem m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => teichmuller_coeff_mem m c lam hc j,
    fun c j => map_C_coeff_mem c j,
    fun l hl j hj => uni_coeff_mem m l hl j hj⟩

end AbcNumberFields.BinaryForm.AlgebraAtPrime
