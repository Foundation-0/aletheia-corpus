module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.PolynomialColumns

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace BundleJets
open PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} {q : ℕ}

abbrev len (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem lt_len {r : ℕ} (hr : r < q) {e j : ℕ} : j < len q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem len_add {r : ℕ} (hr : r < q) (e : ℕ) : len q r (e + q) = len q r e + 1 := by
  rw [len, len, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem len_mul {r : ℕ} (hr : r < q) (m : ℕ) : len q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (lt_len hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def idx (e : ℕ) (r : Fin q) (j : Fin (len q r e)) : Fin e := ⟨q * j + r, (lt_len r.2).1 j.2⟩

theorem idx_bijective (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (len q r e) => idx e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lt_len (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem sum_len (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, len q r e = e := by
  simpa using Fintype.card_of_bijective (idx_bijective hq e)

theorem len_succ (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → len q r e = e / q ∧ len q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → len q r (e + 1) = len q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (lt_len (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [lt_len r.2, lt_len r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem pull_eq (a : Fam M) (e : ℕ) : a.pull q e = blockSum (idx e) fun r : Fin q => a (len q r e) := by
  refine iInf_congr fun r => congrArg (comap · _) ?_
  ext j i
  simp [pick, sel, idx, Fin.ext_iff]

theorem length_pull (hq : 0 < q) (a : Fam M) (e : ℕ) : lg (a.pull q e) = ∑ r : Fin q, lg (a (len q r e)) := by
  rw [pull_eq, length_blockSum (idx_bijective hq e)]

theorem pull_map_le (hq : 0 < q) {a a' : Fam M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (len q r e)).map (t.submatrix (idx e' r') (idx e r)) ≤ a' (len q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_eq, pull_eq]
  exact map_le_blockSum _ fun r' => blockSum_map_le (idx_bijective hq e) (h r')

theorem coeff_mul_expand {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu hv => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, hv]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem cols_block {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (cols f n).submatrix (idx n r) id = P.coeff r • cols u (len q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (coeff_mul_expand hP (u j) i r.2)

theorem mulBy_X_pow_block (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (mulBy (X ^ k : K[X]) e e').submatrix (idx e' r') (idx e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • mulBy (X ^ ((k + r) / q)) (len q r e) (len q r' e') := by
  refine cols_block (f := fun j => X ^ k * X ^ (idx e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [idx, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem mulBy_expand_block (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (mulBy (expand K q u) e e').submatrix (idx e' r') (idx e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • mulBy u (len q r e) (len q r' e') := by
  refine cols_block (f := fun j => expand K q u * X ^ (idx e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [idx, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : Fam M}

theorem pull_map_X_pow_le (hq : 0 < q) (h : a.Mul) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (mulBy (X ^ k) e e') ≤ a.pull q e' := by
  refine pull_map_le hq fun r' r => ?_
  rw [mulBy_X_pow_block hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine map_mulBy_le h fun j hj => (lt_len r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [lt_len r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, map_zero_matrix]
    exact bot_le

theorem mul_pull (hq : 0 < q) (h : a.Mul) : (a.pull q).Mul := fun α β e => by
  have : mulLin α β e = α • mulBy (X ^ 1) e (e + 1) + β • mulBy (X ^ 0) e (e + 1) := by
    ext i j
    simp [mulLin_eq, mulBy, add_mul, mul_assoc]
  rw [this]
  exact (map_add_le _ _ _).trans (sup_le
    ((map_smul_le _ _ _).trans (pull_map_X_pow_le hq h (by omega)))
    ((map_smul_le _ _ _).trans (pull_map_X_pow_le hq h (by omega))))

theorem comap_expand_le (hq : 0 < q) {u : K[X]} (h : SatBy a u 1) (e : ℕ) :
    (a.pull q (e + q)).comap (mulBy (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [pull_eq] at hx ⊢
  refine (mem_blockSum _).2 fun r => ?_
  rw [← h.comap_eq _ _ (len_add r.2 e)]
  have hr : act M.W ((mulBy (expand K q u) e (e + q)).submatrix (idx _ r) id) x ∈ (a _).1 :=
    (mem_blockSum _).1 (mem_comap.1 hx) r
  rw [act_eq_sum_blocks (idx_bijective hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [mulBy_expand_block] using hr
  · simp [mulBy_expand_block, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem lin_pow (Λ : Lev K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.φ_eq, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.φ_eq, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem φ_ne_zero (Λ : Lev K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem sat_pull (Λ : Lev K) (h : a.Sat) : (a.pull Λ.q).Sat := fun α β e h₀ => by
  have hmul := mul_pull Λ.q_pos (mul_of_sat h)
  refine le_antisymm ?_ (map_le_iff.1 (hmul α β e))
  refine le_trans ?_ (comap_expand_le Λ.q_pos (SatBy.lin h (φ_ne_zero Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := natDegree_lin_le α β
  rw [← lin_pow, ← pow_sub_one_mul hq.ne', ← mulBy_mul_mulBy _ (e' := e + 1) (by omega), ← comap_comap, mulLin_eq]
  refine comap_mono _ (map_le_iff.1 (map_mulBy_le hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end BundleJets
end HarderNarasimhan
end AbcFoundations
