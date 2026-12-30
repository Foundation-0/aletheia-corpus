module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.Points

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.PowerLocus
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def vU : Var (sevenTowerDepth (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def rho : O K (sevenTowerDepth (m + 1)) := X (vU m) ^ p ^ m - X (vO (m + 1))

theorem pow_mul_varDegree_vU : ((p ^ m : ℕ) : ℝ) * dv p (vU m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : dv p (vU m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem varDegree_vO : dv p (vO (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : dv p (vO (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem rho_dEq {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6 : ω 6 = 1) : rho p K m ∈ dEq p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := X_pow_dEq (p := p) (K := K) (ω := ω) (vU m) (p ^ m)
    rwa [show ω (vU m).1.1 = 1 from h4, one_mul, pow_mul_varDegree_vU] at this
  · have := X_pow_dEq (p := p) (K := K) (ω := ω) (vO (m + 1)) 1
    rwa [show ω (vO (m + 1)).1.1 = 1 from h6, varDegree_vO, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem X_vO_pow_mem_dEq {ω : Fin 7 → ℝ} (h6 : ω 6 = 1) (k : ℕ) :
    (X (vO (m + 1)) ^ k : O K (sevenTowerDepth (m + 1))) ∈ dEq p _ K ω k := by
  have := X_pow_dEq (p := p) (K := K) (ω := ω) (vO (m + 1)) k
  rwa [show ω (vO (m + 1)).1.1 = 1 from h6, varDegree_vO, mul_one, mul_one] at this

theorem tr_X_zero {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : Var dep) (h : w.1.2 = 0) :
    tr dep K (auxiliaryPoint p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (uni p dep K w.1.1).coeff w.1.2 = X w := by rw [← ev_X (K := K), ev_uni]
  rw [tr, ev_X, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, coeff_zero_integerPoint]

theorem tr_rho [CharP K p] (z : Fin 3 → ℤ) : tr _ K (auxiliaryPoint p K (sig v e z)) (rho p K m) = rho p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : tr _ K (auxiliaryPoint p K (sig v e z)) (X (vU m)) = C (z 1 : K) + X (vU m) := tr_X_zero (sig v e z) _ rfl
  have h6 : tr _ K (auxiliaryPoint p K (sig v e z)) (X (vO (m + 1))) = C (z 1 : K) + X (vO (m + 1)) :=
    tr_X_zero (sig v e z) _ rfl
  rw [rho, map_sub, map_pow, h4, h6, add_pow_char_pow, ← map_pow, hz]
  ring

theorem rho_pow_indGt [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    rho p K m ^ i ∈ indGt _ K (auxiliaryPoint p K (sig v e z)) (towerIndicator one) θ := by
  show tr _ K (auxiliaryPoint p K (sig v e z)) (rho p K m ^ i) ∈ weightedDegreeGT p _ K (towerIndicator one) θ
  rw [map_pow, tr_rho]
  have h := rho_dEq (p := p) (K := K) (m := m) (ω := towerIndicator one) (by simp [towerIndicator, one]) (by simp [towerIndicator, one])
  exact dGt_of_dGe (dGe_of_dEq (dEq_pow h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : O K (sevenTowerDepth (m + 1))}
    (hB : X (vU m) ^ (p ^ m * k) * B ∈ PolynomialsDegreeLT p _ K N) :
    X (vU m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, indGt _ K (auxiliaryPoint p K (sig v e z)) (towerIndicator one) θ) ⊓ PolynomialsDegreeLT p _ K N) ⊔
      (weightedDegreeGT p _ K (towerIndicator {6}) g ⊓ PolynomialsDegreeLT p _ K N) := by
  have hB' : B ∈ weightedDegreeLT p _ K 1 (N - k) := by
    have := dLt_of_X_pow_mul hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, pow_mul_varDegree_vU, one_mul] at this
  have hx : (X (vU m) ^ p ^ m : O K (sevenTowerDepth (m + 1))) = rho p K m + X (vO (m + 1)) := by rw [rho, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : rho p K m ^ i * X (vO (m + 1)) ^ (k - i) * B ∈ PolynomialsDegreeLT p _ K N := by
    have h := dEq_mul (dEq_pow (rho_dEq (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (X_vO_pow_mem_dEq rfl (k - i))
    convert dLe_mul_dLt (dLe_of_dEq h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact indGt_mul (zero_le_towerIndicator _) (rho_pow_indGt v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (rho p K m ^ i), mul_assoc]
    refine dGt_mul (zero_le_towerIndicator _) (dGt_of_dGe (dGe_of_dEq (X_vO_pow_mem_dEq (by simp [towerIndicator]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem jv_X_u0_eq_X_vU : renameIntoSevenTower K m v (X (u0 m)) = X (vU m) := rename_X _ _

theorem dvd_of_ordGe {A : O K (constDepth 3 (m + 1))} {s : ℝ} (hA : A ∈ ordGe p K m s) :
    X (vU m) ^ (p ^ m * ⌊s⌋₊) ∣ renameIntoSevenTower K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← jv_X_u0_eq_X_vU v, ← map_pow]
  refine map_dvd _ (X_pow_dvd fun a ha => ?_)
  have h1 : s ≤ (a (u0 m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (u0 m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end AbcFoundations.WittJets.WittPolynomials.PowerLocus
