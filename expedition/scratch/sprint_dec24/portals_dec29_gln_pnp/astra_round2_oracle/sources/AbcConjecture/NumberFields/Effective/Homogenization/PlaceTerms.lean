import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

private theorem weight_mapDomain {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem weight_const_mul {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem weight_up {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Elimination.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [Elimination.up_single, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem weight_mono {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact Nat.mul_le_mul_left _ (h u)

private theorem monomial_mem_restrictSupport {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)} {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section bar
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev barExp : (Tw' ι φ s →₀ ℕ) →+ Mon (fun _ : Tw' ι φ s => n) :=
  Elimination.up (Elimination.bot (dep := fun _ : Tw' ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem bar_X_eq (K : Type) [Field K] (l : Tw' ι φ s) :
    bar p (fun _ : Tw' ι φ s => n) K (X l) =
      X (Elimination.bot (dep := fun _ : Tw' ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [bar, aeval_X]
  simp only [uni, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem bar_monomial (K : Type) [Field K] (b : Tw' ι φ s →₀ ℕ) (c : K) :
    bar p (fun _ : Tw' ι φ s => n) K (monomial b c) = monomial (barExp p hn b) c :=
  Elimination.map_monomial_up (bar_X_eq p hn K) b c

private theorem bar_map_sum (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → Tw' ι φ s →₀ ℕ) (c : α → ℤ) :
    bar p (fun _ : Tw' ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (barExp p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, bar_monomial]

private theorem rename_inl_eq_sum (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → Tw' ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → Tw' ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem natWeight_barExp_inl (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    wtN p n k τ (barExp (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (kap n k τ) a := by
  rw [wtN, weight_up, weight_mapDomain, ← weight_const_mul]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [Elimination.bot, pow_zero, mul_one]
  rfl

end bar

section laws
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ} [Fact p.Prime]
  {K : Type} [Field K]

private theorem HomLaws.weightHomogenisation_mul₂ (hHL : HomLaws) {N N' : ℕ} {F G : O K (fun _ : Tw' ι φ s => n)}
    (hF : F ∈ weightLeSubmodule p K n k τ N) (hG : G ∈ weightLeSubmodule p K n k τ N') :
    WeightHomogenisation p K n k hn τ (N + N') (F * G) = WeightHomogenisation p K n k hn τ N F * WeightHomogenisation p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem HomLaws.weightHomogenisation_one₂ (hHL : HomLaws) (N : ℕ) :
    WeightHomogenisation (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (t0 n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem HomLaws.weightHomogenisation_add₂ (hHL : HomLaws) (N : ℕ) (F G : O K (fun _ : Tw' ι φ s => n)) :
    WeightHomogenisation p K n k hn τ N (F + G) = WeightHomogenisation p K n k hn τ N F + WeightHomogenisation p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem HomLaws.weightHomogenisation_mem_weightedDegreeLE₂ (hHL : HomLaws) (N : ℕ) {F : O K (fun _ : Tw' ι φ s => n)} {d : ℝ}
    (hF : F ∈ weightedDegreeLE p _ K 1 d) : WeightHomogenisation p K n k hn τ N F ∈ weightedDegreeLE p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem HomLaws.mem_weightedDegreeLE_iff_mem_weightLeSubmodule₂ (hHL : HomLaws) (E : ℕ) (F : O K (fun _ : Tw' ι φ s => n)) :
    F ∈ weightedDegreeLE p _ K (omH n k τ) E ↔ F ∈ weightLeSubmodule p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem homogenise_monomial (N : ℕ) (m : Mon (fun _ : Tw' ι φ s => n)) (c : K) :
    WeightHomogenisation p K n k hn τ N (monomial m c) = monomial (m + Finsupp.single (t0 n hn) (N - wtN p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [WeightHomogenisation, hc]
  · rw [WeightHomogenisation, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem HomLaws.weightHomogenisation_sum₂ (hHL : HomLaws) (N : ℕ) {α : Type} (S : Finset α) (F : α → O K (fun _ : Tw' ι φ s => n)) :
    WeightHomogenisation p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, WeightHomogenisation p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [WeightHomogenisation]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.weightHomogenisation_add₂ hn τ, ih]

private theorem HomLaws.homogenise_pow (hHL : HomLaws) {B : O K (fun _ : Tw' ι φ s => n)} {E : ℕ}
    (hB : B ∈ weightedDegreeLE p _ K (omH n k τ) E) (m : ℕ) :
    WeightHomogenisation p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = WeightHomogenisation p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.weightHomogenisation_one₂ hn τ, pow_zero]
  | succ m ih =>
    have hBm : B ^ m ∈ weightLeSubmodule p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := dLe_pow hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.mem_weightedDegreeLE_iff_mem_weightLeSubmodule₂ hn τ _ _).1 h
    have hBw : B ∈ weightLeSubmodule p K n k τ (p ^ (n - 1) * E) := (hHL.mem_weightedDegreeLE_iff_mem_weightLeSubmodule₂ hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.weightHomogenisation_mul₂ hn τ hBm hBw]
    congr 1
    ring

end laws

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]

private theorem HomLaws.homogenise_bar_rename (hHL : HomLaws) (U : MvPolynomial ι ℤ) :
    WeightHomogenisation p (JetTheory.Kb p) n k hn τ (p ^ (n - 1) * MaxSupportWeight (kap n k τ) U)
                          (bar p _ (JetTheory.Kb p) (map (Int.castRingHom _) (rename (Sum.inl : ι → Tw' ι φ s) U))) =
      bar p _ (JetTheory.Kb p) (map (Int.castRingHom _) (hom (s := s) (φ := φ) (kap n k τ) (MaxSupportWeight (kap n k τ) U) U)) := by
  rw [rename_inl_eq_sum, hom, bar_map_sum p hn, bar_map_sum p hn, hHL.weightHomogenisation_sum₂ hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [homogenise_monomial, natWeight_barExp_inl, map_add, Elimination.up_single, ← mul_tsub]
  rfl

include hn in
private theorem bar_rename_mem_wLe (U : MvPolynomial ι ℤ) :
    bar p _ (JetTheory.Kb p) (map (Int.castRingHom _) (rename (Sum.inl : ι → Tw' ι φ s) U)) ∈
      weightLeSubmodule p (JetTheory.Kb p) n k τ (p ^ (n - 1) * MaxSupportWeight (kap n k τ) U) := by
  rw [rename_inl_eq_sum, bar_map_sum p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_mem_restrictSupport ?_ _
  show wtN p n k τ _ ≤ _
  rw [natWeight_barExp_inl]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (kap n k τ) a) ha)

include hn in
private theorem bar_rename_mem_dLe_one {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    bar p _ (JetTheory.Kb p) (map (Int.castRingHom _) (rename (Sum.inl : ι → Tw' ι φ s) U)) ∈
      weightedDegreeLE p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) 1 d := by
  rw [rename_inl_eq_sum, bar_map_sum p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_mem_restrictSupport ?_ _
  show deg p 1 _ ≤ (d : ℝ)
  rw [Elimination.deg_up_bot (fun _ => hn), weight_mapDomain]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem place_numbers {n k G c0 EU : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k) (hc0 : c0 = (n + 1) * k ^ 2)
    (hEU : EU ≤ c0 * k) :
    G * EU + c0 * k + n * k ≤ LargeWeight n k ∧ G * k + 2 * G + n * k ≤ LargeWeight n k := by
  have hE : LargeWeight n k = 12 * (c0 * k ^ 3) := by rw [LargeWeight, homogenizationDegree, hc0]; ring
  have hk3 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hk2 : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hkk : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * EU ≤ c0 * k ^ 3 :=
    calc G * EU ≤ k * (c0 * k) := Nat.mul_le_mul hG hEU
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ hk3
  have e3 : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := hk2
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have e4 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have e5 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem placeTransfer_of_laws : PlaceTransferOf := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f hdeg hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hkap : ∀ l, kap n k τ l ≤ c0 := fun l => by
    rw [kap, Nat.ceil_le, hc0, homogenizationDegree]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2 (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have hEU : MaxSupportWeight (kap n k τ) (u j f) ≤ c0 * k := by
    unfold MaxSupportWeight
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hdeg
    calc Finsupp.weight (kap n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          weight_mono (fun l => by rw [mul_one]; exact hkap l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := weight_const_mul c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hnum1, hnum2⟩ := place_numbers hk hnk hg hc0 hEU
  have hGE : g j f * MaxSupportWeight (kap n k τ) (u j f) ≤ LargeWeight n k := by omega
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, hP3, hP4⟩ := hPL ι φ n s k hn τ p (JetTheory.Kb p) A
  have hAκ : A ∈ weightedDegreeLE p _ (JetTheory.Kb p) (fun l => (kap n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine DiagonalLocus.dLe_of_le (ω' := fun _ => (c0 : ℝ)) (fun l => by exact_mod_cast hkap l) le_rfl ?_
    refine mem_dLe.2 fun a ha => ?_
    rw [DiagonalLocus.deg_const]
    exact mul_le_mul_of_nonneg_left (mem_dLe.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hφA1⟩ := hP3 k ((c0 : ℝ) * k) hA hAκ
  have hφ : homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ (PlacePowers p n u g j f * A) =
      bar p _ (JetTheory.Kb p) (map (Int.castRingHom _) (rename (Sum.inl : ι → Tw' ι φ s) (u j f))) ^ g j f *
        homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ A := by
    rw [map_mul, show PlacePowers p n u g j f = bar p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, hP4]
  have hBw := bar_rename_mem_wLe (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have hBom := (hHL.mem_weightedDegreeLE_iff_mem_weightLeSubmodule₂ hn τ _ _).2 hBw
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine DiagonalLocus.dLe_of_le (fun _ => le_rfl) ?_ (dLe_mul (dLe_pow hBom (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 hnum1
    push_cast at h
    linarith
  have hA2 : homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ A ∈
      weightedDegreeLE p _ (JetTheory.Kb p) (omH n k τ) ((LargeWeight n k - g j f * MaxSupportWeight (kap n k τ) (u j f) : ℕ) : ℝ) := by
    refine DiagonalLocus.dLe_of_le (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 hnum1
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have hAw := (hHL.mem_weightedDegreeLE_iff_mem_weightLeSubmodule₂ hn τ _ _).1 hA2
  have hBgw : bar p _ (JetTheory.Kb p) (map (Int.castRingHom _) (rename (Sum.inl : ι → Tw' ι φ s) (u j f))) ^ g j f ∈
      weightLeSubmodule p (JetTheory.Kb p) n k τ (p ^ (n - 1) * (g j f * MaxSupportWeight (kap n k τ) (u j f))) := by
    have h := dLe_pow hBom (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.mem_weightedDegreeLE_iff_mem_weightLeSubmodule₂ hn τ _ _).1 h
  have hsplit := hHL.weightHomogenisation_mul₂ hn τ hBgw hAw
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ (LargeWeight n k) = WeightHomogenisation p (JetTheory.Kb p) n k hn τ (p ^ (n - 1) * LargeWeight n k) from rfl,
    hsplit, hHL.homogenise_pow hn τ hBom, hHL.homogenise_bar_rename hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hdiv : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.weightHomogenisation_mem_weightedDegreeLE₂ (k := k) hn τ (p ^ (n - 1) * (LargeWeight n k - g j f * MaxSupportWeight (kap n k τ) (u j f))) hφA1
  rw [hdiv] at hH
  have hY1 := hHL.weightHomogenisation_mem_weightedDegreeLE₂ (k := k) hn τ (p ^ (n - 1) * MaxSupportWeight (kap n k τ) (u j f))
    (bar_rename_mem_dLe_one (φ := φ) (s := s) hn p (u j f) hdeg)
  rw [hdiv, hHL.homogenise_bar_rename hn τ p] at hY1
  have hX1 : ∀ l : Tw' ι φ s, bar p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) (X l) ∈
      weightedDegreeLE p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) 1 1 := fun l => by
    have h := bar_mem_dEq (p := p) (dep := fun _ : Tw' ι φ s => n) (fun _ => hn) (isHomogeneous_X (JetTheory.Kb p) l)
    rw [Nat.cast_one] at h
    exact DiagonalLocus.dLe_of_dEq h
  obtain ⟨hbc1, hbc2⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have hrho : rho' n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (kap n k τ) (MaxSupportWeight (kap n k τ) (u j f)) (u j f) - X (qT ⟨j, hj⟩ f 0) * X (qT ⟨j, hj⟩ f 1) := rfl
  rw [hbc1, hrho] at hbc2
  simp only [map_sub, map_mul, map_X] at hbc2
  have hHomogenisedPlaces : HomogenisedPlaces (s := s) p n g j f = bar p _ (JetTheory.Kb p) (X (qT (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [HomogenisedPlaces, pl', dif_pos hj, map_X]
  rw [hHomogenisedPlaces]
  generalize bar p _ (JetTheory.Kb p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (kap n k τ) (MaxSupportWeight (kap n k τ) (u j f)) (u j f))) = Y at hY1 hbc2 ⊢
  generalize WeightHomogenisation p (JetTheory.Kb p) n k hn τ (p ^ (n - 1) * (LargeWeight n k - g j f * MaxSupportWeight (kap n k τ) (u j f)))
    (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (qT ⟨j, hj⟩ f 0)
  have he1 := hX1 (qT ⟨j, hj⟩ f 1)
  generalize bar p _ (JetTheory.Kb p) (X (qT (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 hbc2 ⊢
  generalize bar p _ (JetTheory.Kb p) (X (qT (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = bx at he1 hbc2 ⊢
  have hD0 : (0 : ℝ) ≤ k + MaxSupportWeight (kap n k τ) (u j f) + 2 := by positivity
  have hYD := DiagonalLocus.dLe_of_le (fun _ => le_rfl) (by linarith) hY1 (γ' := k + MaxSupportWeight (kap n k τ) (u j f) + 2)
  have hxD := DiagonalLocus.dLe_of_le (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (MaxSupportWeight (kap n k τ) (u j f))]) (dLe_mul hv1 he1)
    (γ' := k + MaxSupportWeight (kap n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * bx) ^ (g j f - 1 - i)) ∈
      weightedDegreeLE p _ (JetTheory.Kb p) 1 (g j f * (k + MaxSupportWeight (kap n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine DiagonalLocus.dLe_of_le (fun _ => le_rfl) ?_ (dLe_mul (dLe_pow hYD i) (dLe_pow hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have hgeom := geom_sum₂_mul Y (bv * bx) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (bx ^ g j f * H) +
      (Y - bv * bx) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * bx) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * hgeom
  have hcs : ((LargeWeight n k - g j f * MaxSupportWeight (kap n k τ) (u j f) : ℕ) : ℝ) =
      LargeWeight n k - (g j f : ℝ) * MaxSupportWeight (kap n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 hnum2
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have hgE : (0 : ℝ) ≤ (g j f : ℝ) * MaxSupportWeight (kap n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hbc2) ?_)
  · refine DiagonalLocus.dLe_of_le (fun _ => le_rfl) ?_ (dLe_mul (dLe_pow he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine DiagonalLocus.dLe_of_le (fun _ => le_rfl) ?_ (dLe_mul hQ hH)
    rw [hcs]
    linarith

end AbcNumberFields.E.Homog
