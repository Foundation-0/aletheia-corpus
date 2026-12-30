module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.PowerLocus
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {dep' : κ → ℕ} {K : Type} [CommRing K]

def vmap (φ : κ → ι) (h : ∀ k, dep' k = dep (φ k)) (v : Var dep') : Var dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, dep' k = dep (φ k))

omit [Fact p.Prime] in
theorem ev_uni_comp : ev K dep' (fun k => uni p dep K (φ k)) = rename (vmap φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have hv : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [ev_X, rename_X, uni, WittVector.coeff_mk, dite_eq_left hv]
  rfl

theorem map_rename_uni (k : κ) :
    WittVector.map (rename (vmap φ h) : O K dep' →ₐ[K] O K dep).toRingHom (uni p dep' K k) = uni p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, uni, uni, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < dep' k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem deg_mapDomain (ω : ι → ℝ) (a : Mon dep') :
    deg p ω (Finsupp.mapDomain (vmap φ h) a) = deg p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb => rw [Finsupp.mapDomain_add, deg, deg, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, deg, deg, Finsupp.weight_single, Finsupp.weight_single]
    simp only [vmap, dv, h]

omit [Fact p.Prime] in
theorem rename_dLe {ω : ι → ℝ} {γ : ℝ} {Q : O K dep'} (hQ : Q ∈ weightedDegreeLE p dep' K (fun k => ω (φ k)) γ) :
    rename (vmap φ h) Q ∈ weightedDegreeLE p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show deg p ω _ ≤ γ
  rw [deg_mapDomain]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : O K dep}

omit [Fact p.Prime] in
theorem deg_single (v : Var dep) (k : ℕ) : deg p ω (Finsupp.single v k) = k * (ω v.1.1 * dv p v) := by
  rw [deg, Finsupp.weight_single, nsmul_eq_mul]

theorem X_pow_dEq (v : Var dep) (k : ℕ) : (X v ^ k : O K dep) ∈ dEq p dep K ω (k * (ω v.1.1 * dv p v)) := by
  classical
  rw [mem_dEq, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_single]

theorem dLe_of_dEq (hQ : Q ∈ dEq p dep K ω γ) : Q ∈ weightedDegreeLE p dep K ω γ :=
  mem_dLe.2 fun a ha => (mem_dEq.1 hQ a ha).le

theorem dGe_of_dEq (hQ : Q ∈ dEq p dep K ω γ) : Q ∈ weightedDegreeGE p dep K ω γ :=
  mem_dGe.2 fun a ha => (mem_dEq.1 hQ a ha).ge

theorem dGt_of_dGe (hQ : Q ∈ weightedDegreeGE p dep K ω γ) (hγ : γ' < γ) : Q ∈ weightedDegreeGT p dep K ω γ' :=
  mem_dGt.2 fun a ha => hγ.trans_le (mem_dGe.1 hQ a ha)

theorem dLt_of_dLe (hQ : Q ∈ weightedDegreeLE p dep K ω γ) (hγ : γ < γ') : Q ∈ weightedDegreeLT p dep K ω γ' :=
  mem_dLt.2 fun a ha => (mem_dLe.1 hQ a ha).trans_lt hγ

theorem dGt_mul (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weightedDegreeGT p dep K ω γ) (R : O K dep) : Q * R ∈ weightedDegreeGT p dep K ω γ := by
  simpa using dGt_mul_dGe hQ (mem_dGe.2 fun a _ => deg_nonneg hω a : R ∈ weightedDegreeGE p dep K ω 0)

theorem dLt_of_X_pow_mul {v : Var dep} {k : ℕ} (hQ : X v ^ k * Q ∈ weightedDegreeLT p dep K ω γ) :
    Q ∈ weightedDegreeLT p dep K ω (γ - k * (ω v.1.1 * dv p v)) := by
  refine mem_dLt.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_dLt.1 hQ _ hm
  rw [deg_add, deg_single] at this
  linarith

theorem X_pow_dvd {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem zero_le_towerIndicator [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ towerIndicator T l := by
  unfold towerIndicator; split_ifs <;> norm_num

theorem towerIndicator_finset_univ [Fintype ι] [DecidableEq ι] : towerIndicator (Finset.univ : Finset ι) = 1 := by
  funext l; simp [towerIndicator]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem degFil_mono : Monotone (degFil p dep K n T).F := WittJetsTheory.filLe_mono _

omit [Fact p.Prime] in
theorem degFil_C (c : K) : algebraMap K (O K dep) c ∈ (degFil p dep K n T).F 0 := WittJetsTheory.C_mem_filLe _ c

theorem indFil_mono (y : Pt p ι K) : Monotone (indFil dep K n T y).F :=
  fun _ _ hx _ hQ => WittJetsTheory.filLe_mono (R := K) (fun v : Var dep => -(wtN p n T v : ℤ)) hx hQ

theorem indFil_C (y : Pt p ι K) (c : K) : algebraMap K (O K dep) c ∈ (indFil dep K n T y).F 0 := by
  show tr dep K y (algebraMap K (O K dep) c) ∈ (WittJetsTheory.filLe K fun v : Var dep => -(wtN p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WittJetsTheory.C_mem_filLe _ c

theorem dLe_of_degFil (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (degFil p dep K n T).F x) :
    Q ∈ weightedDegreeLE p dep K (towerIndicator T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_dLe.2 fun a ha => ?_
  have h1 := WittJetsTheory.mem_filLe.1 hQ a ha
  rw [WittJetsTheory.weight_cast] at h1
  have h2 : ((Finsupp.weight (wtN p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← weight_natWeight_mul_eq_deg hn]
  gcongr

theorem dGe_of_indFil (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ} (hQ : Q ∈ (indFil dep K n T y).F (-s)) :
    tr dep K y Q ∈ weightedDegreeGE p dep K (towerIndicator T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_dGe.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (wtN p n T) a := WittJetsTheory.mem_filLe_iff_weightGe.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (wtN p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← weight_natWeight_mul_eq_deg hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem deg_one_eq (a : Mon fun _ : κ => m + 1) :
    deg p 1 a = (∑ l, tw p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [deg_eq_tw, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem ev_dLe (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : Pt p κ (O K dep)}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p dep K (m + 1) Finset.univ) c m (z l)) {A : O K fun _ : κ => m + 1}
    (hA : A ∈ weightedDegreeLE p _ K 1 γ) : ev K _ z A ∈ weightedDegreeLE p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := ev_mem_fil (Q := A) (degFil p dep K (m + 1) Finset.univ) degFil_mono degFil_C (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_dLe.1 hA a ha
      rw [deg_one_eq, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := dLe_of_degFil hn h1
  rw [towerIndicator_finset_univ] at h3
  refine mem_dLe.2 fun a ha => (mem_dLe.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem ev_monomial_dGe (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (O K dep)}
    (hη : ∀ l, WittJetsTheory.ComponentsInFiltration (indFil dep K (m + 1) T y) (-1) m (η l)) (I : Mon fun _ : κ => m + 1) :
    tr dep K y (ev K _ η (monomial I 1)) ∈ weightedDegreeGE p dep K (towerIndicator T) (deg p 1 I) := by
  classical
  rw [deg_one_eq]
  refine dGe_of_indFil hn (ev_mem_fil _ (indFil_mono y) (indFil_C y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end AbcFoundations.WittJets.WittPolynomials.PowerLocus
