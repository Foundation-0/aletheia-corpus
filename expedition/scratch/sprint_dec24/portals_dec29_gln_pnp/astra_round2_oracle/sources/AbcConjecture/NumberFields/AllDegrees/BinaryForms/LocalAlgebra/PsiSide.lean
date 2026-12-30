import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BetaSide
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BarRelationMembership
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.EvaluationDegree
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorLowPartDegree

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (formClass aExp betaExp leadExp leadPow degBound sizeBound clearExp stageExp frameOrd PartialFractions)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (InverseTower WittDegree LowSumDegree EvalDegree levelWeight oneCap lowSum twist
  lowSumDegree evalDegree)
open AbcFoundations.WittJets.PrimeClasses (ex ex_mem)

namespace PsiSide
open BetaSideDegrees BetaSide

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def FreeOf (u : Var (depOne r m)) : Subring (WittVector p (O K (depOne r m))) :=
  (WittVector.map (supported K {v : Var (depOne r m) | v ≠ u}).val.toRingHom).range

theorem mem_freeOf {u : Var (depOne r m)} {x : WittVector p (O K (depOne r m))} :
    x ∈ FreeOf p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : Var (depOne r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem notMem_vars_of_freeOf {u : Var (depOne r m)} {x : WittVector p (O K (depOne r m))}
    (hx : x ∈ FreeOf p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_freeOf.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem freeOf_const (u : Var (depOne r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* O K (depOne r m)) c ∈ FreeOf p K r m u :=
  mem_freeOf.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem freeOf_uni {u : Var (depOne r m)} {l : Letter r} (hl : l ≠ u.1.1) :
    uni p (depOne r m) K l ∈ FreeOf p K r m u :=
  mem_freeOf.2 fun j => by
    simp only [uni, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem freeOf_teich {u : Var (depOne r m)} {c : O K (depOne r m)}
    (hc : c ∈ supported K {v : Var (depOne r m) | v ≠ u}) : WittVector.teichmuller p c ∈ FreeOf p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem exists_tower_free [CharP K p] (hInv : InverseTower) (y : WittVector p (O K (depOne r m))) :
    ∃ w : WittVector p (O K (depOne r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → CoeffLe p K r m 1 lam y → CoeffLe p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ FreeOf p K r m u → w ∈ FreeOf p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (depOne r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1) (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam hlam hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam hlam (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine mem_freeOf.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hv => ?_
      intro he
      exact h3 u (fun i _ => notMem_vars_of_freeOf hy i) j hj (he ▸ hv)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem C_mem_dLe_zero (c : K) : (C c : O K (depOne r m)) ∈ weightedDegreeLE p (depOne r m) K 1 0 := by
  classical
  refine mem_dLe.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : Var (depOne r m) => (1 : Letter r → ℝ) v.1.1 * dv p v)).le
  · exact absurd rfl ha

theorem relPointOne_one {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    relPointOne p K r m (oneRelations p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, uni p (depOne r m) K (Letter.part j) ^ ex r j) * uni p (depOne r m) K Letter.rest := by
  rw [formWitt_eq]
  simp [relPointOne, oneRelations, formRelation, eval₂_prod]

omit [Fact p.Prime] in
theorem bar_partGain_pow (G : ℕ) :
    bar p (depOne r m) K (partGain K r) ^ G = ∏ j, barVar p K r m (Letter.part j) ^ ((ex r j - 1) * G) := by
  rw [partGain, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem bar_bezout [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    bar p (depOne r m) K (map (twist p K m) (oneRelations p K r K' g₀ θ s₀ n₀ M 4)) =
      barVar p K r m Letter.bezoutA * barVar p K r m Letter.numer +
        barVar p K r m Letter.bezoutB * barVar p K r m Letter.denom - C (twist p K m M) := by
  simp [oneRelations, formRelation, barVar, MvPolynomial.algebraMap_eq]

theorem bar_form_dLe_one {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] h) ∈ weightedDegreeLE p (depOne r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine dLe_mono (dLe_mul (dLe_pow (barVar_dLe 1 Letter.numer) (d 0))
    (dLe_pow (barVar_dLe 1 Letter.denom) (d 1))) ?_
  rw [← hw]
  simp

theorem dLe_of_prod_mul {n : ℕ} (y : Fin n → Letter r) (N : Fin n → ℕ) (S : Finset (Fin n)) {γ : ℝ} :
    ∀ {Q R : O K (depOne r m)}, Q ∈ weightedDegreeLE p (depOne r m) K 1 γ →
      Q = (∏ j ∈ S, barVar p K r m (y j) ^ N j) * R → R ∈ weightedDegreeLE p (depOne r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := barDivDegree p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (dLe_mono h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

section Numbers

theorem lead_le_order {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * leadExp s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold leadExp TT
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 = e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)), mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem cap_le {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * aExp q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * clearExp s l m ≤ oneCap q r s l m κ := by
  unfold oneCap
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold sizeBound
  have h16 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have hr2 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q h16
  have hr4 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : clearExp s l m + aExp q s l m ≤
      leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1) := by omega
  calc (2 * aExp q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * clearExp s l m) * 16
      = 32 * aExp q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * clearExp s l m := by ring
    _ ≤ 100 * q * r ^ 4 * aExp q s l m + 100 * q * r ^ 4 * clearExp s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (clearExp s l m + aExp q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1)) := by
        ring

def pointBound (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end Numbers

end PsiSide

open PsiSide BetaSide BetaSideDegrees in
theorem psiSide : PsiSide := by
  intro hInv hW hRoot hLow hPartsDef24 hPF q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : Letter r, (0 : ℝ) ≤ (1 : Letter r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : Letter r, CoeffLe p K r m 1 1 (uni p (depOne r m) K l) := fun l => CoeffLe.uni hW hω l
  have hPdeg : P ∈ weightedDegreeLE p _ K 1 ((degBound s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((degBound s l m : ℕ) : ℝ) := by
      unfold degBound TT
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ frameOrd p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * degBound s l m := (weight_bounds hhom).2 _ hP0 hPdeg
  have hDk' := degBound_le hq hr hk
  have hDk : (degBound s l m : ℝ) ≤ k := by exact_mod_cast hDk'
  have hD1 : 1 ≤ degBound s l m := by
    unfold degBound TT
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have hk1 : 1 ≤ k := hD1.trans hDk'
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ degBound s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have hΛ0 : 0 ≤ pointBound q r m := by unfold pointBound; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨Pp, hPp⟩ : ∃ Pp : WittVector p (O K (depOne r m)),
      Pp = ∏ j, uni p (depOne r m) K (Letter.part j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (O K (depOne r m)),
      Y = WittVector.map C c' * Pp * uni p (depOne r m) K Letter.rest := ⟨_, rfl⟩
  have hsplit : formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * relPointOne p K r m (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* O K (depOne r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [relPointOne_one, hY, hPp]
    linear_combination (-formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have hlin : ∀ t : WittVector p K, CoeffLe p K r m 1 1
      (uni p (depOne r m) K Letter.denom - WittVector.map C t * uni p (depOne r m) K Letter.numer) := fun t => by
    have h := (hU Letter.denom).sub hW hω zero_le_one (by norm_num)
      ((CoeffLe.const hW hω t).mul hW hω le_rfl zero_le_one (hU Letter.numer))
    exact h.mono (by norm_num)
  have hy : ∀ v, CoeffLe p K r m 1 q (coLinearWitt p K r m g₀ θ v) := fun v => by
    have h := (CoeffLe.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffLe.prod hW hω zero_le_one (Finset.univ.erase v) (fun w => uni p (depOne r m) K Letter.denom -
        WittVector.map C (θ w) * uni p (depOne r m) K Letter.numer) fun w _ => hlin (θ w))
    unfold coLinearWitt
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have hfW : CoeffLe p K r m 1 q (formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [formWitt_eq]
    refine ((CoeffLe.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffLe.prod hW hω zero_le_one Finset.univ (fun u => uni p (depOne r m) K Letter.denom -
        WittVector.map C (θ u) * uni p (depOne r m) K Letter.numer) fun u _ => hlin (θ u))).mono (le_of_eq ?_)
    simp
  have hPpc : CoeffLe p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) Pp := by
    rw [hPp]
    have h := CoeffLe.prod (p := p) (K := K) (r := r) (m := m) hW hω (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => uni p (depOne r m) K (Letter.part j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (ex_mem (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have hYc : CoeffLe p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((CoeffLe.const hW hω c').mul hW hω le_rfl hS0 hPpc).mul hW hω (by positivity) zero_le_one
      (hU Letter.rest)).mono (le_of_eq ?_)
    ring
  have hrel : CoeffLe p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (relPointOne p K r m (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 1) := by
    rw [relPointOne_one, ← hPp]
    refine (((CoeffLe.const hW hω n₀).mul hW hω le_rfl hq0 hfW).sub hW hω (by positivity) (by positivity)
      (hPpc.mul hW hω hS0 zero_le_one (hU Letter.rest))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 hw2 hw3 using fun v => exists_tower_free (r := r) (m := m) hInv (coLinearWitt p K r m g₀ θ v)
  have hyfree : ∀ v j, coLinearWitt p K r m g₀ θ v ∈ FreeOf p K r m (BarDivDegree.bottom r m (Letter.part j)) :=
    fun v j => Subring.mul_mem _ (freeOf_const _ g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (freeOf_uni (by intro h; cases h)) (Subring.mul_mem _ (freeOf_const _ _) (freeOf_uni (by intro h; cases h))))
  have hroot : ∀ v, ∃ R, R ∈ weightedDegreeLE p (depOne r m) K 1 ((((m : ℝ) + 1) * q + pointBound q r m) * degBound s l m) ∧
      (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * degBound s l m)) * ev K _ (pointAB p K r m) P -
          bar p (depOne r m) K (partGain K r) ^ leadExp s l m * R ∈
        relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) *
          weightedDegreeLE p (depOne r m) K 1 ((pointBound q r m + m * q + (m + 1) * q) * degBound s l m) := by
    intro v
    have hlam0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        weightedDegreeLE p (depOne r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := dLe_pow (hy v).coeff_zero (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((CoeffLe.teich hW hω hlam0 hc).mul hW hω hlam0 zero_le_one (hU Letter.numer)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ pointBound q r m by unfold pointBound; nlinarith)
    have hwc : CoeffLe p K r m 1 (m * q) (w v) := hw2 v q hq0 (hy v)
    have hYw := hYc.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((CoeffLe.const hW hω (θ v)).mul hW hω le_rfl hΛ0 hL).add hW hω (by linarith) (by positivity)
      hYw).mono (max_le (by linarith) (by unfold pointBound; nlinarith))
    have hE2 := (((CoeffLe.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤ pointBound q r m by
        unfold pointBound; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 1 c' Y (w v) P N₀
      (degBound s l m) (pointBound q r m) (m * q) (hw1 v) hsplit hhom hN hDk hΛ0 (by positivity) hL hX2 hwc
    have hcF : ∀ j, (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : Var (depOne r m) | x ≠ BarDivDegree.bottom r m (Letter.part j)} := fun j =>
      Subalgebra.pow_mem _ (mem_freeOf.1 (hyfree v j) 0) _
    have hLF : ∀ j, WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        uni p (depOne r m) K Letter.numer ∈ FreeOf p K r m (BarDivDegree.bottom r m (Letter.part j)) := fun j =>
      Subring.mul_mem _ (freeOf_teich (hcF j)) (freeOf_uni (by intro h; cases h))
    generalize WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      uni p (depOne r m) K Letter.numer = L at h1 hL hX2 hLF
    generalize WittVector.map C c' * relPointOne p K r m (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 hE2
    have hlow := lowSumDegree p K (depOne r m) m 1 P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (pointBound q r m) (degBound s l m) hΛ0 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, hE2 j hj⟩) hPdeg
    have hdiv : ∀ j, ∃ R, lowSum p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        barVar p K r m (Letter.part j) ^ ((ex r j - 1) * leadExp s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have hYw' : Y * w v = uni p (depOne r m) K (Letter.part j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j, uni p (depOne r m) K (Letter.part j') ^ ex r j') *
            uni p (depOne r m) K Letter.rest * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [hYw']
      have hUF : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j, uni p (depOne r m) K (Letter.part j') ^ ex r j') *
          uni p (depOne r m) K Letter.rest * w v ∈ FreeOf p K r m (BarDivDegree.bottom r m (Letter.part j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (freeOf_const _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (freeOf_uni (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (freeOf_uni (by intro h; cases h))) (hw3 v _ (hyfree v j))
      exact hLow p K r m (θ v) (ex r j) _ P (Letter.part j) _ _ _ _
        (hframe v (ex r j) (ex_mem (by omega) j).1 (ex_mem (by omega) j).2) (lead_le_order he hl)
        fun i _ => ⟨notMem_vars_of_freeOf (hLF j) i, notMem_vars_of_freeOf hUF i⟩
    generalize lowSum p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 hlow hdiv
    obtain ⟨R', hR'⟩ := hPartsDef24 p K r m (r ^ 2 + 1) (fun j => Letter.part j) (fun j => (ex r j - 1) * leadExp s l m)
      Q (fun a b h => Sum.inr_injective h) hdiv
    have hR'deg := dLe_of_prod_mul _ _ Finset.univ hlow hR'
    refine ⟨((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * degBound s l m - N₀) * R',
      dLe_mono (dLe_mul (dLe_pow hc _) hR'deg) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * degBound s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * degBound s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * degBound s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * degBound s l m :=
        calc _ ≤ ((p : ℝ) ^ m * degBound s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * degBound s l m := by field_simp
      nlinarith
    · rw [show bar p (depOne r m) K (partGain K r) ^ leadExp s l m *
          (((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * degBound s l m - N₀) * R') =
          ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * degBound s l m - N₀) * Q by
        rw [hR', bar_partGain_pow]
        ring]
      exact h1
  choose R hRdeg hRmem using hroot
  have hg' : twist p K m g₀ ≠ 0 := (hg₀.map (twist p K m)).ne_zero
  have hθ' : Function.Injective fun v => twist p K m (θ v) := fun a b h => hθ (iterateFrobenius_inj K p m h)
  have hcapR : 2 * (aExp q s l m : ℝ) + 2 * (pointBound q r m + (m + 1) * q) * degBound s l m ≤
      oneCap q r s l m κ := by
    have h : ((2 * aExp q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * clearExp s l m : ℕ) : ℝ) ≤
        oneCap q r s l m κ := by exact_mod_cast cap_le (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (clearExp s l m : ℝ) = (m + 1) * degBound s l m := by
      unfold clearExp
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold pointBound
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg hq0 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have hΛ1 : 1 ≤ pointBound q r m := by
    unfold pointBound
    nlinarith [mul_nonneg hm0 hq0]
  have hK0 : (0 : ℝ) ≤ aExp q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {bar p (depOne r m) K (partGain K r) ^ leadExp s l m} ⊔
    relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M)) *
      weightedDegreeLE p (depOne r m) K 1 (oneCap q r s l m κ : ℝ) with hZ
  have hIZ : ∀ {x : O K (depOne r m)} {γ : ℝ}, γ ≤ oneCap q r s l m κ →
      x ∈ relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) * weightedDegreeLE p (depOne r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => dLe_mono hy hγ) hx
  have hψZ : ∀ {x : O K (depOne r m)} {γ : ℝ}, γ ≤ oneCap q r s l m κ → x ∈ weightedDegreeLE p (depOne r m) K 1 γ →
      bar p (depOne r m) K (partGain K r) ^ leadExp s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (dLe_mono hx hγ)
  have hPab : ev K _ (pointAB p K r m) P ∈ weightedDegreeLE p (depOne r m) K 1 (degBound s l m) := by
    have h := evalDegree p K (depOne r m) m 1 2 (pointAB p K r m) 1 (degBound s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [pointAB] using hU Letter.numer j hj
        · simpa [pointAB] using hU Letter.denom j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ aExp q s l m, (barVar p K r m Letter.bezoutA ^ i *
      barVar p K r m Letter.bezoutB ^ (aExp q s l m - i)) *
        (barVar p K r m Letter.numer ^ i * barVar p K r m Letter.denom ^ (aExp q s l m - i)) *
          ev K _ (pointAB p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, hhh, hsum⟩ := hPF K q (clearExp s l m) (aExp q s l m) (twist p K m g₀)
      (fun v => twist p K m (θ v)) hq hg' hθ' (clear_le_aExp hl) (X 0 ^ i * X 1 ^ (aExp q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow (1 : Fin 2) (aExp q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have hbar : barVar p K r m Letter.numer ^ i * barVar p K r m Letter.denom ^ (aExp q s l m - i) =
        ∑ v, bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
          (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * degBound s l m)) := by
      have h := congrArg (fun f => bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, bar_coLinear] at h
      rw [barVar, barVar, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, clearExp]
    have hμ : barVar p K r m Letter.bezoutA ^ i * barVar p K r m Letter.bezoutB ^ (aExp q s l m - i) ∈
        weightedDegreeLE p (depOne r m) K 1 (aExp q s l m) := by
      refine dLe_mono (dLe_mul (dLe_pow (barVar_dLe 1 Letter.bezoutA) i)
        (dLe_pow (barVar_dLe 1 Letter.bezoutB) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [hbar, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have hhv := bar_form_dLe_one (p := p) (r := r) (m := m) (hhh v)
    have hhv' : bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) ∈
        weightedDegreeLE p (depOne r m) K 1 (aExp q s l m) :=
      dLe_mono hhv (by exact_mod_cast Nat.sub_le _ _)
    rw [show (barVar p K r m Letter.bezoutA ^ i * barVar p K r m Letter.bezoutB ^ (aExp q s l m - i)) *
        (bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
          (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * degBound s l m))) *
            ev K _ (pointAB p K r m) P =
        bar p (depOne r m) K (partGain K r) ^ leadExp s l m *
          ((barVar p K r m Letter.bezoutA ^ i * barVar p K r m Letter.bezoutB ^ (aExp q s l m - i)) *
            bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) * R v) +
        (bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (hh v)) *
          (barVar p K r m Letter.bezoutA ^ i * barVar p K r m Letter.bezoutB ^ (aExp q s l m - i))) *
          ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * degBound s l m)) *
              ev K _ (pointAB p K r m) P -
            bar p (depOne r m) K (partGain K r) ^ leadExp s l m * R v) by ring]
    refine Z.add_mem (hψZ ?_ (dLe_mul (dLe_mul hμ hhv') (hRdeg v))) (hIZ ?_ (mul_mem_rel (hRmem v) (dLe_mul hhv' hμ)))
    · nlinarith [mul_nonneg (add_nonneg hΛ0 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg hΛ0 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold pointBound; nlinarith : (0 : ℝ) ≤ pointBound q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨Lb, hLb⟩ : ∃ Lb : O K (depOne r m), Lb = barVar p K r m Letter.bezoutA * barVar p K r m Letter.numer +
      barVar p K r m Letter.bezoutB * barVar p K r m Letter.denom := ⟨_, rfl⟩
  have hLK : Lb ^ aExp q s l m * ev K _ (pointAB p K r m) P ∈ Z := by
    rw [hLb, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ aExp q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (barVar p K r m Letter.bezoutA * barVar p K r m Letter.numer) ^ i *
        (barVar p K r m Letter.bezoutB * barVar p K r m Letter.denom) ^ (aExp q s l m - i) *
          ((aExp q s l m).choose i : O K (depOne r m)) * ev K _ (pointAB p K r m) P =
        (aExp q s l m).choose i • ((barVar p K r m Letter.bezoutA ^ i *
          barVar p K r m Letter.bezoutB ^ (aExp q s l m - i)) *
            (barVar p K r m Letter.numer ^ i * barVar p K r m Letter.denom ^ (aExp q s l m - i)) *
              ev K _ (pointAB p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : Lb - C (twist p K m M) ∈ relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) := by
    rw [hLb, ← bar_bezout]
    exact barRelMem p K r m k _ 4 hk1
  have hLbdeg : Lb ∈ weightedDegreeLE p (depOne r m) K 1 2 := by
    rw [hLb]
    refine add_mem (dLe_mono (dLe_mul (barVar_dLe 1 _) (barVar_dLe 1 _)) ?_)
      (dLe_mono (dLe_mul (barVar_dLe 1 _) (barVar_dLe 1 _)) ?_) <;> norm_num
  have hgeom : (∑ i ∈ Finset.range (aExp q s l m), Lb ^ i * C (twist p K m M) ^ (aExp q s l m - 1 - i)) ∈
      weightedDegreeLE p (depOne r m) K 1 (2 * aExp q s l m) := by
    refine Submodule.sum_mem _ fun i hi => dLe_mono (dLe_mul (dLe_pow hLbdeg i) (dLe_pow (C_mem_dLe_zero _) _)) ?_
    have : (i : ℝ) ≤ aExp q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have hCt : C (twist p K m M) ^ aExp q s l m * ev K _ (pointAB p K r m) P ∈ Z := by
    rw [show C (twist p K m M) ^ aExp q s l m * ev K _ (pointAB p K r m) P =
        Lb ^ aExp q s l m * ev K _ (pointAB p K r m) P - (Lb - C (twist p K m M)) *
          ((∑ i ∈ Finset.range (aExp q s l m), Lb ^ i * C (twist p K m M) ^ (aExp q s l m - 1 - i)) *
            ev K _ (pointAB p K r m) P) by
      linear_combination (ev K _ (pointAB p K r m) P) * (geom_sum₂_mul Lb (C (twist p K m M)) (aExp q s l m))]
    refine Z.sub_mem hLK (hIZ ?_ (Submodule.mul_mem_mul h4 (dLe_mul hgeom hPab)))
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (pointBound q r m + (m + 1) * q) by nlinarith) hD0]
  have htM : twist p K m M ^ aExp q s l m ≠ 0 := pow_ne_zero _ (hM.map (twist p K m)).ne_zero
  rw [show ev K _ (pointAB p K r m) P = (twist p K m M ^ aExp q s l m)⁻¹ •
      (C (twist p K m M) ^ aExp q s l m * ev K _ (pointAB p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ htM]]
  exact Z.smul_mem _ hCt

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
