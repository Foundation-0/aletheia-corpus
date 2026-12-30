module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.Lengths

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace BundleJets
open PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type}

def cols (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem mulBy_mul_cols (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    mulBy p n n' * cols f n = cols (fun j => p * f j) n' := by
  ext i j
  simp only [Matrix.mul_apply, mulBy, cols]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem natDegree_mul_X_pow_le (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem mulBy_mul_mulBy (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    mulBy p' e' e'' * mulBy p e e' = mulBy (p' * p) e e'' := by
  refine (mulBy_mul_cols p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := natDegree_mul_X_pow_le p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem trunc_eq (q e : ℕ) : trunc K q e = mulBy 1 e q := by
  ext i j
  simp [trunc, mulBy, coeff_X_pow]

theorem mulBy_one (e : ℕ) : mulBy (1 : K[X]) e e = 1 := by
  ext i j
  simp [mulBy, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_cols {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * cols f n = cols f q := by
  simp only [trunc_eq, mulBy_mul_cols 1 hf, one_mul]

theorem trunc_mul_mulBy {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * mulBy p e e' = mulBy p e q := by
  rw [trunc_eq, mulBy_mul_mulBy 1 hp, one_mul]

theorem mulBy_mul_trunc (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    mulBy (r * X ^ i) q n * trunc K q e = mulBy (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), mulBy, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem trunc_mul_trunc {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq] using mulBy_mul_trunc (1 : K[X]) (i := 0) h e

theorem ker_trunc (i q : ℕ) :
    comap (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (mulBy (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, mem_top _, funext fun r => ?_⟩
    simp only [act_apply, mulBy, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (mem_bot.1 (mem_comap.1 hx)) ⟨r, hr⟩
      rw [act_apply, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← map_le_iff, PP.Sub.map_map, trunc_mul_mulBy (by simp [add_comm])]
    have : mulBy (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [mulBy, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, map_zero_matrix]

theorem ker_mulBy_X_pow (i q : ℕ) : comap (mulBy (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  comap_mulBy_bot (pow_ne_zero i X_ne_zero) q i (by simp)

theorem natDegree_lin_le (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem natDegree_formCol_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (rowLinearForm g 0 ^ (j : ℕ) * rowLinearForm g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (rowLinearForm g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (natDegree_lin_le (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem trunc_mul_formMat (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * formMat g e =
    cols (fun j : Fin e => rowLinearForm g 0 ^ (j : ℕ) * rowLinearForm g 1 ^ (e - 1 - j)) n :=
  trunc_mul_cols (natDegree_formCol_lt g) n

variable {a : Fam M}

theorem mul_of_sat (h : a.Sat) : a.Mul := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : mulLin (0 : K) 0 e = 0 := by
      ext i j
      simp [mulLin]
    rw [this, map_zero_matrix]
    exact bot_le
  · exact map_le_iff.2 (h α β e h₀).ge

theorem map_X_pow_le (h : a.Mul) (e d : ℕ) : ∀ k ≤ d, (a e).map (mulBy (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show mulBy (1 : K[X]) e (e + 0) = 1 from mulBy_one e, PP.Sub.map_one]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (mulBy ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← mulBy_mul_mulBy _ (e' := e + d) (by simp; omega), ← PP.Sub.map_map, ← mulLin_eq]
      exact (map_mono _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem map_mulBy_le (h : a.Mul) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (mulBy p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (mulBy p 0 e') 0, map_zero_matrix]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : mulBy p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • mulBy (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [mulBy, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, mulBy, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact map_sum_le _ _ fun k hk => (map_smul_le _ _ _).trans
    (map_X_pow_le h e d k (by have := Finset.mem_range.1 hk; omega))

structure SatBy (a : Fam M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').comap (mulBy p e e') = a e

theorem SatBy.one : SatBy a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), mulBy_one, PP.Sub.comap_one]⟩

theorem SatBy.lin (h : a.Sat) {α β : K} (h₀ : (α, β) ≠ 0) : SatBy a (C α * X + C β) 1 :=
  ⟨natDegree_lin_le α β, by rintro e _ rfl; rw [← mulLin_eq]; exact h α β e h₀⟩

theorem SatBy.mul {p p' : K[X]} {d d' : ℕ} (h : SatBy a p d) (h' : SatBy a p' d') : SatBy a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← mulBy_mul_mulBy p (e' := e + d') (by have := h'.deg; omega), ← comap_comap,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem SatBy.pow {p : K[X]} (h : SatBy a p 1) (n : ℕ) : SatBy a (p ^ n) n := by
  induction n with
  | zero => simpa using SatBy.one
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem SatBy.prod {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, SatBy a (p j) (d j)) :
    SatBy a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SatBy.one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem SatBy.X_pow (h : a.Sat) (n : ℕ) : SatBy a (X ^ n) n := by
  simpa using (SatBy.lin h (α := 1) (β := 0) (by simp)).pow n

end BundleJets
end HarderNarasimhan
end AbcFoundations
