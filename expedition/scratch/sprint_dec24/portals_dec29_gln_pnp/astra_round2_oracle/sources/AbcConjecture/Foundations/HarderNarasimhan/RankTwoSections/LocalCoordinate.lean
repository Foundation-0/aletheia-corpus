module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Defs

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoSections

variable {k : Type} [Field k] {ι : Type}

def loc (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def lin (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def unitAt (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def Van (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ loc b D q

theorem loc_infty (D : ℕ) (q : k[X]) : loc OnePoint.infty D q = reflect D q := rfl
theorem loc_coe (c : k) (D : ℕ) (q : k[X]) : loc (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem lin_infty : lin (OnePoint.infty : OnePoint k) = 1 := rfl
theorem lin_coe (c : k) : lin (c : OnePoint k) = X - C c := rfl

theorem loc_zero (b : OnePoint k) (D : ℕ) : loc b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty]
  | coe c => simp [loc_coe]

theorem loc_sub (b : OnePoint k) (D : ℕ) (p q : k[X]) : loc b D (p - q) = loc b D p - loc b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [loc_infty, reflect_sub]
  | coe c => simp only [loc_coe, sub_comp]

theorem loc_C_mul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : loc b D (C a * q) = C a * loc b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [loc_infty, reflect_C_mul]
  | coe c => simp only [loc_coe, mul_comp, C_comp]

theorem loc_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    loc b (D + E) (p * q) = loc b D p * loc b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [loc_coe, mul_comp]

theorem loc_one (b : OnePoint k) : loc b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty]
  | coe c => simp [loc_coe]

theorem loc_pow (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    loc b m (p ^ m) = loc b 1 p ^ m := by
  induction m with
  | zero => simp [loc_one]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, loc_mul b hm hp, ih, pow_succ]

theorem lin_monic (b : OnePoint k) : (lin b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem natDegree_lin (b : OnePoint k) : (lin b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [lin_infty]
  | coe c => simp [lin_coe]

theorem natDegree_lin_pow (b : OnePoint k) (m : ℕ) : (lin b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := natDegree_lin b; nlinarith)

theorem loc_lin (b : OnePoint k) : loc b 1 (lin b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty, lin_infty]
  | coe c => simp [loc_coe, lin_coe]

theorem natDegree_unitAt (b : OnePoint k) (e : ℕ) : (unitAt b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [unitAt]
  | coe c => simp [unitAt]

theorem loc_unitAt (b : OnePoint k) (e : ℕ) : loc b e (unitAt b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty, unitAt, reflect_monomial]
  | coe c => simp [loc_coe, unitAt]

theorem isCoprime_loc_lin {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (loc b' 1 (lin b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [loc_coe, lin_infty]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [loc_infty, lin_coe]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [loc_coe, lin_coe] using hc

theorem van_zero_order (b : OnePoint k) (D : ℕ) (q : k[X]) : Van b D 0 q := by simp [Van]

theorem van_zero (b : OnePoint k) (D m : ℕ) : Van b D m (0 : k[X]) := by simp [Van, loc_zero]

theorem Van.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : Van b D m q) (hm : m' ≤ m) : Van b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem Van.sub {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : Van b D m p) (hq : Van b D m q) :
    Van b D m (p - q) := by
  rw [Van, loc_sub]
  exact dvd_sub hp hq

theorem Van.C_mul {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : Van b D m q) : Van b D m (C a * q) := by
  rw [Van, loc_C_mul]
  exact Dvd.dvd.mul_left hq _

theorem Van.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : Van b D m p) (hq : Van b E m' q) : Van b (D + E) (m + m') (p * q) := by
  rw [Van, loc_mul b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem van_lin_pow (b : OnePoint k) (m : ℕ) : Van b m m (lin b ^ m) := by
  rw [Van, loc_pow b (natDegree_lin b), loc_lin]

theorem van_iff_le_ordAt {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    Van b D m q ↔ m ≤ ordAt b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem van_iff {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    Van b D m q ↔ q = 0 ∨ m ≤ ordAt b D q := by
  by_cases h0 : q = 0
  · simp [h0, van_zero]
  · simp [h0, van_iff_le_ordAt h0 hq]

theorem ordAt_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : ordAt b (D + E) (p * q) = ordAt b D p + ordAt b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem Van.succ_sub {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : Van b D m p) (hq : Van b D m q)
    (hp' : ¬ Van b D (m + 1) p) : ∃ a : k, Van b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, ep⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [Van, ep, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [Van, loc_sub, loc_C_mul, ep, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem Van.exists_eq_mul {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : Van b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = lin b ^ m * r := by
  rw [van_iff_le_ordAt h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [lin_infty]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem Van.of_lin_pow_mul {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : Van b' (m + e) m' (lin b ^ m * r)) : Van b' e m' r := by
  rw [Van, loc_mul b' (natDegree_lin_pow b m) hr, loc_pow b' (natDegree_lin b)] at h
  exact (isCoprime_loc_lin hb).pow.dvd_of_dvd_mul_left h

def nodeForm (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, lin (b v) ^ m v

theorem nodeForm_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : nodeForm m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (lin_monic (b v)).ne_zero

theorem natDegree_nodeForm (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (nodeForm m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => natDegree_lin_pow (b v) (m v))

theorem nodeForm_two_mul (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    nodeForm (fun v => 2 * n v) N b = nodePoly n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [lin_infty]
  | coe c => simp [lin_coe]

theorem van_nodeForm (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (hv : v ∈ N) :
    Van (b v) (∑ w ∈ N, m w) (m v) (nodeForm m N b) := by
  classical
  rw [nodeForm, ← Finset.mul_prod_erase N _ hv, ← Finset.add_sum_erase N _ hv]
  exact Van.mul (m' := 0) (natDegree_lin_pow _ _) (natDegree_nodeForm m (N.erase v) b) (van_lin_pow _ _)
    (van_zero_order _ _ _)

theorem exists_eq_nodeForm_mul (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, Van (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = nodeForm m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [nodeForm]⟩
  | insert v N hv ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).exists_eq_mul h0 hq
    have hne : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      hv (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).of_lin_pow_mul (hne w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert hv, add_assoc], hr', ?_⟩
    rw [nodeForm, nodeForm, Finset.prod_insert hv, mul_assoc]

end AbcFoundations.JetTheory.RankTwoSections
