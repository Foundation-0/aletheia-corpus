module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.IndexSplitting

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.DiagonalLocus
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : O K dep}

theorem dLe_of_le (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weightedDegreeLE p dep K ω' γ) : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => ((deg_mono hω a).trans (mem_dLe.1 h a ha)).trans hγ

theorem dLt_of_le (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weightedDegreeLT p dep K ω' γ) : Q ∈ weightedDegreeLT p dep K ω γ' :=
  mem_dLt.2 fun a ha => ((deg_mono hω a).trans_lt (mem_dLt.1 h a ha)).trans_le hγ

theorem dLe_of_dLt (h : Q ∈ weightedDegreeLT p dep K ω γ) : Q ∈ weightedDegreeLE p dep K ω γ :=
  mem_dLe.2 fun a ha => (mem_dLt.1 h a ha).le

theorem dLe_of_dEq (h : Q ∈ dEq p dep K ω γ) : Q ∈ weightedDegreeLE p dep K ω γ :=
  mem_dLe.2 fun a ha => (mem_dEq.1 h a ha).le

theorem dGe_of_dEq (h : Q ∈ dEq p dep K ω γ) : Q ∈ weightedDegreeGE p dep K ω γ :=
  mem_dGe.2 fun a ha => (mem_dEq.1 h a ha).ge

theorem dGt_of_dGe (hγ : γ' < γ) (h : Q ∈ weightedDegreeGE p dep K ω γ) : Q ∈ weightedDegreeGT p dep K ω γ' :=
  mem_dGt.2 fun a ha => hγ.trans_le (mem_dGe.1 h a ha)

theorem mem_dGe_zero (hω : ∀ l, 0 ≤ ω l) (Q : O K dep) : Q ∈ weightedDegreeGE p dep K ω 0 :=
  mem_dGe.2 fun a _ => deg_nonneg hω a

theorem X_mem_dEq (ω : ι → ℝ) (v : Var dep) : (X v : O K dep) ∈ dEq p dep K ω (ω v.1.1 * dv p v) :=
  mem_dEq.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, deg, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem deg_const (τ : ℝ) (a : Mon dep) : deg p (fun _ => τ) a = τ * deg p 1 a := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem towerIndicator_nonneg (T : Finset ι) (l : ι) : 0 ≤ towerIndicator T l := by
  unfold towerIndicator; split_ifs <;> norm_num

theorem towerIndicator_le_one (T : Finset ι) (l : ι) : towerIndicator T l ≤ (1 : ι → ℝ) l := by
  unfold towerIndicator; split_ifs <;> norm_num

theorem towerIndicator_univ [Fintype ι] : towerIndicator (Finset.univ : Finset ι) = 1 := by
  funext l; simp [towerIndicator]

omit [Fact p.Prime] in
private theorem weight_cast (n : ℕ) (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fun v => (wtN p n T v : ℤ)) a = (Finsupp.weight (wtN p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem weight_neg_cast (n : ℕ) (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fun v => -(wtN p n T v : ℤ)) a = -(Finsupp.weight (wtN p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem dLe_of_degFil {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (degFil p dep K n T).F k) :
    Q ∈ weightedDegreeLE p dep K (towerIndicator T) (k * p / (p : ℝ) ^ n) := mem_dLe.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittJetsTheory.mem_filLe.1 h a ha
  rw [weight_cast] at h1
  have h2 : ((Finsupp.weight (wtN p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← weight_natWeight_mul_eq_deg hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem dGe_of_indFil {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : Pt p ι K} {k : ℤ}
    (h : Q ∈ (indFil dep K n T y).F (-k)) :
    tr dep K y Q ∈ weightedDegreeGE p dep K (towerIndicator T) (k * p / (p : ℝ) ^ n) := mem_dGe.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittJetsTheory.mem_filLe.1 h a ha
  rw [weight_neg_cast, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (wtN p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← weight_natWeight_mul_eq_deg hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem ev_monomial_mem {S : Type} [CommRing S] [Algebra K S] {Φ : WittJetsTheory.Fil S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ} (hz : ∀ l, WittJetsTheory.ComponentsInFiltration Φ g m (z l))
    (I : Mon (constDepth d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (tw p I l : ℤ)) :=
  ev_mem_fil Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem cast_tw (g : ℤ) (I : Mon (constDepth d (m + 1))) :
    ((g * ∑ l, (tw p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * deg p 1 I := by
  rw [deg_eq_tw]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem ev_monomial_dLe (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (O K dep)} {g : ℤ}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p dep K (m + 1) T) g m (z l)) (I : Mon (constDepth d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ weightedDegreeLE p dep K (towerIndicator T) (g * deg p 1 I) := by
  rw [← cast_tw]
  exact dLe_of_degFil hn (ev_monomial_mem (Φ := degFil p dep K (m + 1) T) (WittJetsTheory.filLe_mono _)
    (fun c => WittJetsTheory.C_mem_filLe _ c) hz I c)

theorem ev_dLe (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (O K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p dep K (m + 1) T) g m (z l)) {A : O K (constDepth d (m + 1))}
    (hA : A ∈ weightedDegreeLE p _ K 1 γ) : ev K _ z A ∈ weightedDegreeLE p dep K (towerIndicator T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => dLe_of_le (fun _ => le_rfl) ?_ (ev_monomial_dLe hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_dLe.1 hA a ha) (by exact_mod_cast hg)

theorem ev_monomial_indGt (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (O K dep)}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (indFil dep K (m + 1) T y) (-1) m (z l)) {I : Mon (constDepth d (m + 1))} (hI : γ < deg p 1 I) :
    ev K _ z (monomial I 1) ∈ indGt dep K y (towerIndicator T) γ := by
  have h := ev_monomial_mem (K := K) (Φ := indFil dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittJetsTheory.filLe_mono _ hxy hP)
    (fun c => by
      show tr dep K y (algebraMap K _ c) ∈ (WittJetsTheory.filLe K _).F 0
      rw [AlgHom.commutes]
      exact WittJetsTheory.C_mem_filLe _ c) hz I 1
  rw [neg_mul] at h
  have h' := dGe_of_indFil hn h
  rw [cast_tw, Int.cast_one, one_mul] at h'
  exact dGt_of_dGe hI h'
end point

end AbcFoundations.WittJets.WittPolynomials.DiagonalLocus
