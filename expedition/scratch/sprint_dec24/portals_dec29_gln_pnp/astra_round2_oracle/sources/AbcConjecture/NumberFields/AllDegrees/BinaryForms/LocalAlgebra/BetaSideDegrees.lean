import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.FirstStageStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (coLinear)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (InverseTower WittDegree LowSumDegree lowSum twist)

namespace BetaSideDegrees

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def CoeffLe (ω : Letter r → ℝ) (lam : ℝ) (x : WittVector p (O K (depOne r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weightedDegreeLE p (depOne r m) K ω (lam * p ^ j / p ^ m)

theorem dLe_mono {ω : Letter r → ℝ} {γ γ' : ℝ} {Q : O K (depOne r m)} (h : Q ∈ weightedDegreeLE p (depOne r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weightedDegreeLE p (depOne r m) K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hγ

theorem CoeffLe.mono {ω : Letter r → ℝ} {lam lam' : ℝ} {x : WittVector p (O K (depOne r m))}
    (h : CoeffLe p K r m ω lam x) (hle : lam ≤ lam') : CoeffLe p K r m ω lam' x := fun j hj =>
  dLe_mono (h j hj) (by gcongr)

variable {ω : Letter r → ℝ}

theorem CoeffLe.mul (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (O K (depOne r m))}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hx : CoeffLe p K r m ω lam x) (hy : CoeffLe p K r m ω mu y) :
    CoeffLe p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (depOne r m) m ω hω).1 x y lam mu hlam hmu hx hy j hj).1

theorem CoeffLe.add (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (O K (depOne r m))}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hx : CoeffLe p K r m ω lam x) (hy : CoeffLe p K r m ω mu y) :
    CoeffLe p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (depOne r m) m ω hω).1 x y lam mu hlam hmu hx hy j hj).2.1

theorem CoeffLe.sub (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (O K (depOne r m))}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hx : CoeffLe p K r m ω lam x) (hy : CoeffLe p K r m ω mu y) :
    CoeffLe p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (depOne r m) m ω hω).1 x y lam mu hlam hmu hx hy j hj).2.2

theorem CoeffLe.const (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffLe p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (depOne r m) m ω hω).2.2.1 c j

theorem CoeffLe.uni (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) (l : Letter r) :
    CoeffLe p K r m ω (ω l) (uni p (depOne r m) K l) :=
  (hW p K (depOne r m) m ω hω).2.2.2 l rfl

theorem CoeffLe.teich (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {c : O K (depOne r m)}
    (hc : c ∈ weightedDegreeLE p (depOne r m) K ω (lam / p ^ m)) : CoeffLe p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (depOne r m) m ω hω).2.1 c lam hlam hc

omit [Fact p.Prime] in
theorem CoeffLe.coeff_zero {lam : ℝ} {x : WittVector p (O K (depOne r m))} (h : CoeffLe p K r m ω lam x) :
    x.coeff 0 ∈ weightedDegreeLE p (depOne r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem CoeffLe.pow (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (O K (depOne r m))} (hx : CoeffLe p K r m ω lam x) (n : ℕ) :
    CoeffLe p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffLe.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx

theorem CoeffLe.prod (hW : WittDegree) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (O K (depOne r m))) (hf : ∀ i ∈ s, CoeffLe p K r m ω lam (f i)) :
    CoeffLe p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffLe.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hlam (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev betaBottom : Var (depOne r m) := ⟨(Letter.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def BetaBottomFree : Subring (WittVector p (O K (depOne r m))) :=
  (WittVector.map (supported K {v : Var (depOne r m) | v ≠ betaBottom r m}).val.toRingHom).range

theorem mem_betaBottomFree {x : WittVector p (O K (depOne r m))} :
    x ∈ BetaBottomFree p K r m ↔ ∀ j, x.coeff j ∈ supported K {v : Var (depOne r m) | v ≠ betaBottom r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem notMem_vars_of_mem_betaBottomFree {x : WittVector p (O K (depOne r m))} (hx : x ∈ BetaBottomFree p K r m) (j : ℕ) :
    betaBottom r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_betaBottomFree.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem const_mem_betaBottomFree (c : WittVector p K) : WittVector.map (C : K →+* O K (depOne r m)) c ∈ BetaBottomFree p K r m :=
  mem_betaBottomFree.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem universalPoint_mem_betaBottomFree {l : Letter r} (hl : l ≠ Letter.beta) : uni p (depOne r m) K l ∈ BetaBottomFree p K r m :=
  mem_betaBottomFree.2 fun j => by
    simp only [uni, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (congrArg (fun v : Var (depOne r m) => v.1.1) he)
    · exact zero_mem _

theorem teichmuller_mem_betaBottomFree {c : O K (depOne r m)}
    (hc : c ∈ supported K {v : Var (depOne r m) | v ≠ betaBottom r m}) :
    WittVector.teichmuller p c ∈ BetaBottomFree p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem exists_tower [CharP K p] (hInv : InverseTower) (y : WittVector p (O K (depOne r m))) :
    ∃ w : WittVector p (O K (depOne r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : Letter r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffLe p K r m ω lam y →
        CoeffLe p K r m ω (m * lam) w) ∧
      (y ∈ BetaBottomFree p K r m → w ∈ BetaBottomFree p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (depOne r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1) (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam hlam hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam hlam hω hy j hj
  · intro hy
    refine mem_betaBottomFree.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hv => ?_
      rintro rfl
      exact h3 (betaBottom r m) (fun i _ => notMem_vars_of_mem_betaBottomFree hy i) j hj hv
    · exact zero_mem _

theorem formWitt_eq {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (uni p (depOne r m) K Letter.denom -
        WittVector.map C (θ u) * uni p (depOne r m) K Letter.numer) := by
  simp [formWitt, pointAB, eval₂_prod]

theorem relPointOne_zero {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    relPointOne p K r m (oneRelations p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        uni p (depOne r m) K Letter.beta ^ r * uni p (depOne r m) K Letter.core := by
  rw [formWitt_eq]
  simp [relPointOne, oneRelations, formRelation, eval₂_prod]

theorem bar_coLinear [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom]
        (coLinear (twist p K m g₀) (fun w => twist p K m (θ w)) v)) =
      (coLinearWitt p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (O K (depOne r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (O K (depOne r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, coLinearWitt, map_mul, map_prod]
  simp [coLinear, twist, iterateFrobenius_def, bar, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (O K (depOne r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : Letter r → ℝ}

theorem pointWeight_nonneg (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ pointWeight q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem numer_le_pointWeight : τ Letter.numer ≤ pointWeight q r τ := le_max_left _ _

theorem denom_le_pointWeight : τ Letter.denom ≤ pointWeight q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem core_le_pointWeight (hq : 1 ≤ q) :
    r * τ Letter.beta + τ Letter.core ≤ q * pointWeight q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ Letter.beta + τ Letter.core) / q ≤ pointWeight q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem linear_coeffLe (hW : WittDegree) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    CoeffLe p K r m τ (pointWeight q r τ) (uni p (depOne r m) K Letter.denom -
      WittVector.map C θ * uni p (depOne r m) K Letter.numer) := by
  have h := (CoeffLe.uni (p := p) (K := K) (m := m) hW hτ Letter.denom).sub hW hτ (hτ _)
    (by simpa using hτ Letter.numer) ((CoeffLe.const hW hτ θ).mul hW hτ le_rfl (hτ _) (CoeffLe.uni hW hτ Letter.numer))
  refine h.mono (max_le denom_le_pointWeight ?_)
  simpa using numer_le_pointWeight

theorem coLinearWitt_coeffLe (hW : WittDegree) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    CoeffLe p K r m τ (((q : ℝ) - 1) * pointWeight q r τ) (coLinearWitt p K r m g₀ θ v) := by
  have hχ := pointWeight_nonneg (q := q) hτ
  have h := (CoeffLe.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffLe.prod hW hτ hχ (Finset.univ.erase v) _ fun u _ => linear_coeffLe hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem formWitt_coeffLe (hW : WittDegree) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    CoeffLe p K r m τ (q * pointWeight q r τ) (formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := pointWeight_nonneg (q := q) hτ
  have h := (CoeffLe.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffLe.prod hW hτ hχ Finset.univ _ fun u _ => linear_coeffLe hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [formWitt_eq]
  exact h

theorem core_coeffLe (hW : WittDegree) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    CoeffLe p K r m τ (q * pointWeight q r τ)
      (WittVector.map C c * uni p (depOne r m) K Letter.beta ^ r * uni p (depOne r m) K Letter.core) := by
  have hb : 0 ≤ (r : ℝ) * τ Letter.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((CoeffLe.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((CoeffLe.uni hW hτ Letter.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (CoeffLe.uni hW hτ Letter.core)
  exact h.mono (by linarith [core_le_pointWeight (τ := τ) hq])

theorem relPointOne_coeffLe (hW : WittDegree) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ) (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    CoeffLe p K r m τ (q * pointWeight q r τ)
      (WittVector.map C c * relPointOne p K r m (oneRelations p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * pointWeight q r τ := mul_nonneg (Nat.cast_nonneg _) (pointWeight_nonneg hτ)
  have hb : 0 ≤ (r : ℝ) * τ Letter.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [relPointOne_zero, ← map_pow]
  have h1 := (CoeffLe.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (formWitt_coeffLe hW hτ g₀ θ)
  have h2 := ((CoeffLe.uni (p := p) (K := K) (m := m) hW hτ Letter.beta).pow hW hτ (hτ _) r).mul hW hτ
    hb (hτ _) (CoeffLe.uni hW hτ Letter.core)
  have h3 := h1.sub hW hτ (by linarith) (by linarith [hτ Letter.core]) h2
  have h4 := (CoeffLe.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (core_le_pointWeight hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : Letter r → ℝ}

theorem point_coeffLe (hW : WittDegree) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (O K (depOne r m))} (θ : WittVector p K)
    (hy : CoeffLe p K r m τ (((q : ℝ) - 1) * pointWeight q r τ) y)
    (hw : CoeffLe p K r m τ (m * (((q : ℝ) - 1) * pointWeight q r τ)) w)
    (hY : CoeffLe p K r m τ (q * pointWeight q r τ) Y) (hZ : CoeffLe p K r m τ (q * pointWeight q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ weightedDegreeLE p (depOne r m) K τ ((m + 1) * (((q : ℝ) - 1) * pointWeight q r τ) / p ^ m) ∧
    CoeffLe p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer) ∧
    CoeffLe p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer) +
        Y * w) ∧
    CoeffLe p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r τ) (Z * w) := by
  have hχ : 0 ≤ pointWeight q r τ := pointWeight_nonneg hτ
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * pointWeight q r τ := mul_nonneg hq1 hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * pointWeight q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * pointWeight q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * pointWeight q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ weightedDegreeLE p (depOne r m) K τ ((m + 1) * (((q : ℝ) - 1) * pointWeight q r τ) / p ^ m) := by
    have := dLe_pow hy.coeff_zero (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (CoeffLe.teich hW hτ h1 hc).mul hW hτ h1 (hτ _) (CoeffLe.uni hW hτ Letter.numer)
  have hL' : CoeffLe p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer) :=
    hL.mono (by nlinarith [numer_le_pointWeight (q := q) (τ := τ)])
  have hYw := hY.mul hW hτ h3 h2 hw
  have hZw := hZ.mul hW hτ h3 h2 hw
  have hθL := (CoeffLe.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, hZw.mono (le_of_eq (by ring))⟩
  refine (hθL.add hW hτ (by linarith) (by linarith) hYw).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem root_degree (hW : WittDegree) (hLSD : LowSumDegree) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (O K (depOne r m))} (θ : WittVector p K)
    (hy : CoeffLe p K r m τ (((q : ℝ) - 1) * pointWeight q r τ) y)
    (hw : CoeffLe p K r m τ (m * (((q : ℝ) - 1) * pointWeight q r τ)) w)
    (hY : CoeffLe p K r m τ (q * pointWeight q r τ) Y) (hZ : CoeffLe p K r m τ (q * pointWeight q r τ) Z)
    (P : O K (constDepth 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ weightedDegreeLE p _ K 1 ((N₀ : ℝ) / p ^ m)) (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        lowSum p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer) +
              Y * w]
          ![0, Z * w] ∈
      weightedDegreeLE p (depOne r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * pointWeight q r τ) := by
  obtain ⟨hc, hL, hx1, hZw⟩ := point_coeffLe hW hτ hq θ hy hw hY hZ
  have hχ : 0 ≤ pointWeight q r τ := pointWeight_nonneg hτ
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r τ := mul_nonneg (by nlinarith) hχ
  have hlow := hLSD p K (depOne r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * uni p (depOne r m) K Letter.numer) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine dLe_mono (dLe_mul (dLe_pow hc (p ^ m * D - N₀)) hlow) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * pointWeight q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * pointWeight q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * pointWeight q r τ * (N₀ / p ^ m)) =
        pointWeight q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, hZw j hj⟩

end Root

end BetaSideDegrees
end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
