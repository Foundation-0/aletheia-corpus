import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem natWeight_single_homogenisingVar (m : ℕ) :
    wtN (φ := φ) (s := s) p n k τ (Finsupp.single (t0 n hn) m) = m := by
  unfold wtN
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [t0, tT, omN]

theorem natWeight_add (a b : Mon (fun _ : Tw' ι φ s => n)) :
    wtN p n k τ (a + b) = wtN p n k τ a + wtN p n k τ b := by
  unfold wtN
  exact map_add _ a b

theorem homogenise_eq_sum_of_subset (F : O K (fun _ : Tw' ι φ s => n)) (S : Finset (Mon (fun _ : Tw' ι φ s => n)))
    (hS : F.support ⊆ S) :
    WeightHomogenisation p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (t0 n hn) (N - wtN p n k τ a)) (F.coeff a) := by
  unfold WeightHomogenisation
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem weightHomogenisation_add (F G : O K (fun _ : Tw' ι φ s => n)) :
    WeightHomogenisation p K n k hn τ N (F + G) = WeightHomogenisation p K n k hn τ N F + WeightHomogenisation p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [homogenise_eq_sum_of_subset p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    homogenise_eq_sum_of_subset p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    homogenise_eq_sum_of_subset p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem homogenise_smul (c : K) (F : O K (fun _ : Tw' ι φ s => n)) :
    WeightHomogenisation p K n k hn τ N (c • F) = c • WeightHomogenisation p K n k hn τ N F := by
  rw [homogenise_eq_sum_of_subset p K n k hn τ N (c • F) F.support support_smul, WeightHomogenisation, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def WeightHomogenisation.toLinearMap : O K (fun _ : Tw' ι φ s => n) →ₗ[K] O K (fun _ : Tw' ι φ s => n) where
  toFun := WeightHomogenisation p K n k hn τ N
  map_add' := weightHomogenisation_add p K n k hn τ N
  map_smul' := homogenise_smul p K n k hn τ N

theorem weightHomogenisation_sum {α : Type*} (S : Finset α) (f : α → O K (fun _ : Tw' ι φ s => n)) :
    WeightHomogenisation p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, WeightHomogenisation p K n k hn τ N (f i) :=
  map_sum (WeightHomogenisation.toLinearMap p K n k hn τ N) f S

theorem homogenise_monomial (b : Mon (fun _ : Tw' ι φ s => n)) (c : K) :
    WeightHomogenisation p K n k hn τ N (monomial b c) = monomial (b + Finsupp.single (t0 n hn) (N - wtN p n k τ b)) c := by
  classical
  rw [homogenise_eq_sum_of_subset p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem homogenise_mem_restrictSupport (F : O K (fun _ : Tw' ι φ s => n)) (S : Set (Mon (fun _ : Tw' ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (t0 n hn) (N - wtN p n k τ a) ∈ S) :
    WeightHomogenisation p K n k hn τ N F ∈ restrictSupport K S := by
  unfold WeightHomogenisation
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem natWeight_le_of_mem_weightLeSubmodule {F : O K (fun _ : Tw' ι φ s => n)} (hF : F ∈ weightLeSubmodule p K n k τ N)
    {a : Mon (fun _ : Tw' ι φ s => n)} (ha : a ∈ F.support) : wtN p n k τ a ≤ N := by
  unfold weightLeSubmodule at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem weightHomogenisation_mul (N' : ℕ) {F G : O K (fun _ : Tw' ι φ s => n)} (hF : F ∈ weightLeSubmodule p K n k τ N)
    (hG : G ∈ weightLeSubmodule p K n k τ N') :
    WeightHomogenisation p K n k hn τ (N + N') (F * G) = WeightHomogenisation p K n k hn τ N F * WeightHomogenisation p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, homogenise_eq_sum_of_subset p K n k hn τ N F F.support subset_rfl,
    homogenise_eq_sum_of_subset p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [weightHomogenisation_sum, homogenise_monomial]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := natWeight_le_of_mem_weightLeSubmodule p K n k τ N hF ha
  have h2 := natWeight_le_of_mem_weightLeSubmodule p K n k τ N' hG hb
  rw [monomial_mul, natWeight_add,
    show N + N' - (wtN p n k τ a + wtN p n k τ b) = (N - wtN p n k τ a) + (N' - wtN p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem weightHomogenisation_one : WeightHomogenisation (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (t0 n hn) ^ N := by
  rw [← C_1, C_apply, homogenise_monomial, X_pow_eq_monomial]
  congr 1
  simp [wtN]

theorem weightHomogenisation_mem_homogeneous {F : O K (fun _ : Tw' ι φ s => n)} (hF : F ∈ weightLeSubmodule p K n k τ N) :
    WeightHomogenisation p K n k hn τ N F ∈ wEq p K n k τ N := by
  unfold wEq
  refine homogenise_mem_restrictSupport p K n k hn τ N F _ fun a ha => ?_
  show wtN p n k τ (a + Finsupp.single (t0 n hn) (N - wtN p n k τ a)) = N
  rw [natWeight_add, natWeight_single_homogenisingVar]
  have := natWeight_le_of_mem_weightLeSubmodule p K n k τ N hF ha
  omega

theorem deg_add_single_t0 (ω : Tw' ι φ s → ℝ) (a : Mon (fun _ : Tw' ι φ s => n)) (m : ℕ) :
    deg p ω (a + Finsupp.single (t0 n hn) m) = deg p ω a + m * (ω tT * dv p (t0 (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold deg
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem normedDegree_homogenisingVar : dv p (t0 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [dv, t0, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem weightHomogenisation_mem_weightedDegreeLE {F : O K (fun _ : Tw' ι φ s => n)} (d : ℝ) (hF : F ∈ weightedDegreeLE p _ K 1 d) :
    WeightHomogenisation p K n k hn τ N F ∈ weightedDegreeLE p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold weightedDegreeLE at hF ⊢
  refine homogenise_mem_restrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : deg p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show deg p 1 (a + Finsupp.single (t0 n hn) (N - wtN p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [deg_add_single_t0, normedDegree_homogenisingVar p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - wtN p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - wtN p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem homogenise_mem_degreeLe_places {F : O K (fun _ : Tw' ι φ s => n)} (d : ℝ)
    (hF : F ∈ weightedDegreeLE p _ K (placeTowerIndicator (ι := ι) (φ := φ) (s := s)) d) :
    WeightHomogenisation p K n k hn τ N F ∈ weightedDegreeLE p _ K (placeTowerIndicator (ι := ι) (φ := φ) (s := s)) d := by
  unfold weightedDegreeLE at hF ⊢
  refine homogenise_mem_restrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : deg p placeTowerIndicator a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show deg p placeTowerIndicator (a + Finsupp.single (t0 n hn) (N - wtN p n k τ a)) ≤ d
  have h0 : placeTowerIndicator (ι := ι) (φ := φ) (s := s) tT = 0 := rfl
  rw [deg_add_single_t0, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem deg_omega_eq_natWeight_div (a : Mon (fun _ : Tw' ι φ s => n)) :
    deg p (omH n k τ) a = (wtN p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [deg, wtN, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : omH n k τ l = (omN n k τ l : ℝ) := by rcases l with l | u | q <;> simp [omH, omN]
  simp only [dv, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem mem_weightedDegreeLE_iff_mem_weightLeSubmodule (F : O K (fun _ : Tw' ι φ s => n)) (E : ℕ) :
    F ∈ weightedDegreeLE p _ K (omH n k τ) E ↔ F ∈ weightLeSubmodule p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hset : {a : Mon (fun _ : Tw' ι φ s => n) | deg p (omH n k τ) a ≤ (E : ℝ)} =
      {a | wtN p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, deg_omega_eq_natWeight_div p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold weightedDegreeLE weightLeSubmodule
  rw [hset]

theorem dehom_monomial_add_single (e : Mon (fun _ : Tw' ι φ s => n)) (he : e (t0 n hn) = 0) (m : ℕ) (c : K) :
    dehom K n hn (monomial (e + Finsupp.single (t0 n hn) m) c) = monomial e c := by
  have h1 : dehom K n hn (X (t0 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [dehom]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold dehom
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hv => ?_
  have hv' : v ≠ t0 n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hv) he
  simp [hv']

theorem homogenise_dehomogenise {G : O K (fun _ : Tw' ι φ s => n)} (hG : G ∈ wEq p K n k τ N) :
    WeightHomogenisation p K n k hn τ N (dehom K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, wtN p n k τ b = N := fun b hb => by
    unfold wEq at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, weightHomogenisation_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := natWeight_add p n k τ (b.erase (t0 n hn)) (Finsupp.single (t0 n hn) (b (t0 n hn)))
  rw [Finsupp.erase_add_single, natWeight_single_homogenisingVar, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (t0 n hn) + Finsupp.single (t0 n hn) (b (t0 n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [dehom_monomial_add_single K n hn _ Finsupp.erase_same, homogenise_monomial,
    show N - wtN p n k τ (b.erase (t0 n hn)) = b (t0 n hn) by omega]

end

theorem homLaws : HomLaws := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_, fun E => ?_,
    fun hG => ?_⟩
  · exact weightHomogenisation_mul p K n k hn τ N N' hF hG
  · exact weightHomogenisation_one p K n k hn τ N'
  · exact weightHomogenisation_add p K n k hn τ N F G
  · exact homogenise_smul p K n k hn τ N c F
  · exact weightHomogenisation_mem_homogeneous p K n k hn τ N hF
  · exact weightHomogenisation_mem_weightedDegreeLE p K n k hn τ N d hF
  · exact homogenise_mem_degreeLe_places p K n k hn τ N d hF
  · exact mem_weightedDegreeLE_iff_mem_weightLeSubmodule p K n k hn τ F E
  · exact homogenise_dehomogenise p K n k hn τ N hG

end AbcNumberFields.E.Homog
