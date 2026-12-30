import AbcConjecture.NumberFields.AlgebraAtPrime.KoszulMembership
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

namespace KoszulShear

section InI
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {m : ℕ}

theorem intCast_isobaric_zero (c : ℤ) : WittJetsTheory.ComponentsInFiltration Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact WittJetsTheory.ComponentsInFiltration.zero
  | succ i ih => push_cast; exact ih.add WittJetsTheory.ComponentsInFiltration.one
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittJetsTheory.ComponentsInFiltration.one.neg

theorem isobaric_prod {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WittJetsTheory.ComponentsInFiltration Φ (γ i) m (c i)) : WittJetsTheory.ComponentsInFiltration Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittJetsTheory.ComponentsInFiltration.one
  | insert i t binFormAt ih =>
    rw [Finset.prod_insert binFormAt, Finset.sum_insert binFormAt]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isobaric_aeval_totalDegree_mul (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, WittJetsTheory.ComponentsInFiltration Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WittJetsTheory.ComponentsInFiltration Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WittJetsTheory.ComponentsInFiltration Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    isobaric_prod _ fun n _ => (hU n).pow (a n)
  have h2 := (intCast_isobaric_zero (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine WittJetsTheory.ComponentsInFiltration.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem map_aeval_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end InI

section Pts
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def shearPoint : Pt p (FieldLetter r) (O K (depOne r m)) := fun y => if y = FieldLetter.a0 then uni p (depOne r m) K FieldLetter.a0 + aeval (uni p (depOne r m) K) (firstRelationRhs r)
    else if y = FieldLetter.b0 then uni p (depOne r m) K FieldLetter.b0 + aeval (uni p (depOne r m) K) (secondRelationRhs r) else uni p (depOne r m) K y
def zM : Pt p (FieldLetter r) (O K (depOne r m)) := fun y => if y = FieldLetter.a0 then uni p (depOne r m) K FieldLetter.a0 - aeval (uni p (depOne r m) K) (firstRelationRhs r)
    else if y = FieldLetter.b0 then uni p (depOne r m) K FieldLetter.b0 - aeval (uni p (depOne r m) K) (secondRelationRhs r) else uni p (depOne r m) K y

theorem sh_eq : shearMap p K r m = ev (p := p) K (depOne r m) (shearPoint p K r m) := rfl
theorem shearInv_eq_ev : shearInv p K r m = ev (p := p) K (depOne r m) (zM p K r m) := rfl
end Pts

theorem rel_zero_eq_sub_firstRelationRhs (r : ℕ) : rel r 0 = X FieldLetter.a0 - firstRelationRhs r := rfl
theorem rel_one_eq_sub_secondRelationRhs (r : ℕ) : rel r 1 = X FieldLetter.b0 - secondRelationRhs r := rfl

theorem aeval_relationRhs_congr {r : ℕ} {A : Type} [CommRing A] {f f' : FieldLetter r → A}
    (h : ∀ y, y ≠ FieldLetter.a0 → y ≠ FieldLetter.b0 → f y = f' y) : aeval f (firstRelationRhs r) = aeval f' (firstRelationRhs r) ∧ aeval f (secondRelationRhs r) = aeval f' (secondRelationRhs r) := by
  have hu : ∀ v j, f (FieldLetter.u v j) = f' (FieldLetter.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (FieldLetter.q i) = f' (FieldLetter.q i) := fun i => h _ (by simp) (by simp)
  have hal : f FieldLetter.al = f' FieldLetter.al := h _ (by simp) (by simp)
  have hbe : f FieldLetter.be = f' FieldLetter.be := h _ (by simp) (by simp)
  constructor <;> simp [firstRelationRhs, secondRelationRhs, pw, map_prod, hu, hq, hal, hbe]

end KoszulShear


namespace KoszulShear
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def shearedLetters (r : ℕ) : Finset (FieldLetter r) := {FieldLetter.a0, FieldLetter.b0}
def shearWeight (r : ℕ) (l : FieldLetter r) : ℕ := if l ∈ shearedLetters r then 1 + 6 * r ^ 4 else 1
def weightAB (r : ℕ) (l : FieldLetter r) : ℕ := if l ∈ shearedLetters r then 1 else 0

theorem b0_ne_a0 : (FieldLetter.b0 : FieldLetter r) ≠ FieldLetter.a0 := by simp

theorem zM_eq_uni_of_ne {y : FieldLetter r} (ha : y ≠ FieldLetter.a0) (hb : y ≠ FieldLetter.b0) : zM p K r m y = uni p (depOne r m) K y := by
  simp [zM, ha, hb]
theorem zP_eq_uni_of_ne {y : FieldLetter r} (ha : y ≠ FieldLetter.a0) (hb : y ≠ FieldLetter.b0) : shearPoint p K r m y = uni p (depOne r m) K y := by
  simp [shearPoint, ha, hb]
theorem zM_a0_eq_aeval_rel_zero : zM p K r m FieldLetter.a0 = aeval (uni p (depOne r m) K) (rel r 0) := by
  simp [zM, rel_zero_eq_sub_firstRelationRhs, map_sub]
theorem zM_b0_eq_aeval_rel_one : zM p K r m FieldLetter.b0 = aeval (uni p (depOne r m) K) (rel r 1) := by
  simp [zM, rel_one_eq_sub_secondRelationRhs, map_sub, b0_ne_a0]
theorem zP_a0_eq_add_firstRelationRhs : shearPoint p K r m FieldLetter.a0 = uni p (depOne r m) K FieldLetter.a0 + aeval (uni p (depOne r m) K) (firstRelationRhs r) := by
  simp [shearPoint]
theorem zP_b0_eq_add_secondRelationRhs : shearPoint p K r m FieldLetter.b0 = uni p (depOne r m) K FieldLetter.b0 + aeval (uni p (depOne r m) K) (secondRelationRhs r) := by
  simp [shearPoint, b0_ne_a0]

theorem shearInv_shearMap (Q : O K (depOne r m)) : shearInv p K r m (shearMap p K r m Q) = Q := by
  set φ : O K (depOne r m) →+* O K (depOne r m) := (shearInv p K r m : O K (depOne r m) →+* O K (depOne r m)) with hφ
  set U := uni p (depOne r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (zM p K r m l) := fun l => truncate_map_uni (K := K) (dep := depOne r m) (zM p K r m) l
  have hR : ∀ R : MvPolynomial (FieldLetter r) ℤ, aeval (zM p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R hRz
    rw [map_aeval_int (WittVector.map φ) U R, map_aeval_int (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← map_aeval_int (WittVector.truncate (m + 1)) (zM p K r m) R, hRz]
  have hRa := (aeval_relationRhs_congr (f := zM p K r m) (f' := U) fun y ha hb => zM_eq_uni_of_ne ha hb)
  have h : ∀ l, WittVector.truncate (depOne r m l) (Pt.map φ (shearPoint p K r m) l) =
      WittVector.truncate (depOne r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (shearPoint p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = FieldLetter.a0
    · subst ha
      rw [zP_a0_eq_add_firstRelationRhs, map_add, map_add, hR _ hRa.1, hT]
      rw [show zM p K r m FieldLetter.a0 = U FieldLetter.a0 - aeval U (firstRelationRhs r) by simp [zM, U], map_sub, sub_add_cancel]
    by_cases hb : l = FieldLetter.b0
    · subst hb
      rw [zP_b0_eq_add_secondRelationRhs, map_add, map_add, hR _ hRa.2, hT]
      rw [show zM p K r m FieldLetter.b0 = U FieldLetter.b0 - aeval U (secondRelationRhs r) by simp [zM, U, b0_ne_a0], map_sub, sub_add_cancel]
    rw [zP_eq_uni_of_ne ha hb, hT, zM_eq_uni_of_ne ha hb]
  calc shearInv p K r m (shearMap p K r m Q) = ev K (depOne r m) (Pt.map φ (shearPoint p K r m)) Q := by
        rw [sh_eq]; exact map_ev _ _ _
    _ = ev K (depOne r m) U Q := by rw [ev_congr h]
    _ = Q := ev_uni Q

theorem shearInv_X_a0 (j : ℕ) (hj : j < m + 1) :
    shearInv p K r m (X ⟨(FieldLetter.a0, j), hj⟩) = (relPointOne p K r m 0).coeff j := by
  rw [shearInv_eq_ev]
  refine (ev_X (p := p) (K := K) (dep := depOne r m) (zM p K r m) ⟨(FieldLetter.a0, j), hj⟩).trans ?_
  show (zM p K r m FieldLetter.a0).coeff j = _
  rw [zM_a0_eq_aeval_rel_zero]; rfl

theorem shearInv_X_b0 (j : ℕ) (hj : j < m + 1) :
    shearInv p K r m (X ⟨(FieldLetter.b0, j), hj⟩) = (relPointOne p K r m 1).coeff j := by
  rw [shearInv_eq_ev]
  refine (ev_X (p := p) (K := K) (dep := depOne r m) (zM p K r m) ⟨(FieldLetter.b0, j), hj⟩).trans ?_
  show (zM p K r m FieldLetter.b0).coeff j = _
  rw [zM_b0_eq_aeval_rel_one]; rfl

theorem shearInv_X_of_ne (y : FieldLetter r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ FieldLetter.a0) (hb : y ≠ FieldLetter.b0) :
    shearInv p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [shearInv_eq_ev]
  refine (ev_X (p := p) (K := K) (dep := depOne r m) (zM p K r m) ⟨(y, j), hj⟩).trans ?_
  show (zM p K r m y).coeff j = _
  rw [zM_eq_uni_of_ne ha hb]
  exact AbcFoundations.WittJets.WittPolynomials.WittTaylor.uni_coeff_mkVar (p := p) (K := K) (dep := depOne r m) (l := y) hj

end Main
end KoszulShear

namespace KoszulShear
section Deg
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem ev_dLe_g {T : Finset (FieldLetter r)} {g : FieldLetter r → ℕ} {z : Pt p (FieldLetter r) (O K (depOne r m))}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) T) (g l) m (z l))
    {A : O K (depOne r m)} {γ : ℝ} (hA : A ∈ weightedDegreeLE p (depOne r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (depOne r m) z A ∈ weightedDegreeLE p (depOne r m) K (towerIndicator T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := ev_mem_fil (Q := A) (degFil p (depOne r m) K (m + 1) T) PowerLocus.degFil_mono PowerLocus.degFil_C (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_dLe.1 hA a ha
      rw [deg_eq_tw] at h2
      have e : ∑ l, (g l : ℝ) * ((tw p a l : ℝ) * p / (p : ℝ) ^ (depOne r m l)) =
          (∑ l, (g l : ℝ) * (tw p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [depOne]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := PowerLocus.dLe_of_degFil (fun _ => le_rfl) h1
  refine mem_dLe.2 fun a ha => (mem_dLe.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem uni_isobaric_degFil_ite (T : Finset (FieldLetter r)) (l : FieldLetter r) :
    WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (uni p (depOne r m) K l) :=
  (uni_isobaric_degFil (p := p) (dep := depOne r m) (K := K) (n := m + 1) T l m).of_eq (by split_ifs <;> simp)

theorem uni_isobaric_degFil_univ (l : FieldLetter r) :
    WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) Finset.univ) 1 m (uni p (depOne r m) K l) :=
  (uni_isobaric_degFil_ite (p := p) (K := K) Finset.univ l).of_eq (by simp)

theorem totalDegree_relationRhs_le (hr : 2 ≤ r) : (firstRelationRhs r).totalDegree ≤ 6 * r ^ 4 ∧ (secondRelationRhs r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have ea : firstRelationRhs r = X FieldLetter.a0 - rel r 0 := by rw [rel_zero_eq_sub_firstRelationRhs]; ring
  have eb : secondRelationRhs r = X FieldLetter.b0 - rel r 1 := by rw [rel_one_eq_sub_secondRelationRhs]; ring
  constructor
  · rw [ea]; refine (totalDegree_sub _ _).trans (max_le ?_ (rel_bd hr 0).1); rw [totalDegree_X]; exact h1
  · rw [eb]; refine (totalDegree_sub _ _).trans (max_le ?_ (rel_bd hr 1).1); rw [totalDegree_X]; exact h1

theorem aeval_uni_isobaric_univ (f : MvPolynomial (FieldLetter r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (uni p (depOne r m) K) f) :=
  (isobaric_aeval_totalDegree_mul PowerLocus.degFil_mono zero_le_one uni_isobaric_degFil_univ f).mono PowerLocus.degFil_mono
    (by rw [mul_one]; exact_mod_cast hf)

theorem shearInv_mem_weightedDegreeLE (hr : 2 ≤ r) (x : ℝ) (Q : O K (depOne r m)) (hQ : Q ∈ weightedDegreeLE p (depOne r m) K 1 x) :
    shearInv p K r m Q ∈ weightedDegreeLE p (depOne r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (zM p K r m l) := by
    intro l
    by_cases ha : l = FieldLetter.a0
    · subst ha; rw [zM_a0_eq_aeval_rel_zero]; exact aeval_uni_isobaric_univ _ (rel_bd hr 0).1
    by_cases hb : l = FieldLetter.b0
    · subst hb; rw [zM_b0_eq_aeval_rel_one]; exact aeval_uni_isobaric_univ _ (rel_bd hr 1).1
    rw [zM_eq_uni_of_ne ha hb]
    exact (uni_isobaric_degFil_univ l).mono PowerLocus.degFil_mono h1
  have := PowerLocus.ev_dLe (fun _ => le_rfl) hz hQ
  rw [shearInv_eq_ev]
  convert this using 2
  push_cast; ring

theorem sh_deg (hr : 2 ≤ r) (x y : ℝ) (Q : O K (depOne r m)) (hy : 0 ≤ y) (hx : Q ∈ weightedDegreeLE p (depOne r m) K 1 x)
    (hab : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.a0, FieldLetter.b0}) y) :
    shearMap p K r m Q ∈ weightedDegreeLE p (depOne r m) K 1 (x + 6 * r ^ 4 * y) ∧
      shearMap p K r m Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.a0, FieldLetter.b0}) y := by
  set U := uni p (depOne r m) K
  obtain ⟨hRa, hRb⟩ := totalDegree_relationRhs_le hr
  have h6 : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) Finset.univ) (shearWeight r l) m (shearPoint p K r m l) := by
      intro l
      by_cases ha : l = FieldLetter.a0
      · subst ha
        have hg : ((shearWeight r FieldLetter.a0 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [shearWeight, shearedLetters]
        rw [hg, zP_a0_eq_add_firstRelationRhs]
        refine ((uni_isobaric_degFil_univ _).mono PowerLocus.degFil_mono (by linarith)).add
          ((aeval_uni_isobaric_univ (firstRelationRhs r) hRa).mono PowerLocus.degFil_mono (by push_cast; linarith))
      by_cases hb : l = FieldLetter.b0
      · subst hb
        have hg : ((shearWeight r FieldLetter.b0 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [shearWeight, shearedLetters]
        rw [hg, zP_b0_eq_add_secondRelationRhs]
        refine ((uni_isobaric_degFil_univ _).mono PowerLocus.degFil_mono (by linarith)).add
          ((aeval_uni_isobaric_univ (secondRelationRhs r) hRb).mono PowerLocus.degFil_mono (by push_cast; linarith))
      have hg : ((shearWeight r l : ℕ) : ℤ) = 1 := by simp [shearWeight, shearedLetters, ha, hb]
      rw [hg, zP_eq_uni_of_ne ha hb]
      exact uni_isobaric_degFil_univ l
    have hA : Q ∈ weightedDegreeLE p (depOne r m) K (fun l => ((shearWeight r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_dLe.2 fun a ha => ?_
      have h1 := mem_dLe.1 hx a ha
      have h2 := mem_dLe.1 hab a ha
      have e : deg p (fun l => ((shearWeight r l : ℕ) : ℝ)) a = deg p 1 a + 6 * (r : ℝ) ^ 4 * deg p (towerIndicator {FieldLetter.a0, FieldLetter.b0}) a := by
        rw [deg_eq_tw, deg_eq_tw, deg_eq_tw, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) <;> simp [shearWeight, shearedLetters, towerIndicator, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := ev_dLe_g hz hA
    rw [PowerLocus.towerIndicator_finset_univ] at this
    rw [sh_eq]; exact this
  · set U' : FieldLetter r → WittVector p (O K (depOne r m)) := fun s => if s ∈ shearedLetters r then 0 else U s
    have hU' : ∀ s, WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) (shearedLetters r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ shearedLetters r
      · simp only [U', if_pos hs]; exact WittJetsTheory.ComponentsInFiltration.zero
      · simp only [U', if_neg hs]; exact (uni_isobaric_degFil_ite (shearedLetters r) s).of_eq (by simp [hs])
    have hcong : ∀ y, y ≠ FieldLetter.a0 → y ≠ FieldLetter.b0 → U y = U' y := fun y ha hb => by simp [U', shearedLetters, ha, hb]
    have h0 : ∀ R : MvPolynomial (FieldLetter r) ℤ, aeval U R = aeval U' R →
        WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) (shearedLetters r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (isobaric_aeval_totalDegree_mul PowerLocus.degFil_mono le_rfl hU' R).mono PowerLocus.degFil_mono (by simp)
    have hc := aeval_relationRhs_congr hcong
    have hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) (shearedLetters r)) (weightAB r l) m (shearPoint p K r m l) := by
      intro l
      by_cases ha : l = FieldLetter.a0
      · subst ha
        have hg : ((weightAB r FieldLetter.a0 : ℕ) : ℤ) = 1 := by simp [weightAB, shearedLetters]
        rw [hg, zP_a0_eq_add_firstRelationRhs]
        exact ((uni_isobaric_degFil_ite (shearedLetters r) _).of_eq (by simp [shearedLetters])).add (h0 _ hc.1)
      by_cases hb : l = FieldLetter.b0
      · subst hb
        have hg : ((weightAB r FieldLetter.b0 : ℕ) : ℤ) = 1 := by simp [weightAB, shearedLetters]
        rw [hg, zP_b0_eq_add_secondRelationRhs]
        exact ((uni_isobaric_degFil_ite (shearedLetters r) _).of_eq (by simp [shearedLetters])).add (h0 _ hc.2)
      rw [zP_eq_uni_of_ne ha hb]
      exact (uni_isobaric_degFil_ite (shearedLetters r) l).of_eq (by simp [weightAB])
    have hw : (fun l => ((weightAB r l : ℕ) : ℝ)) = towerIndicator (shearedLetters r) := by
      funext l; simp only [weightAB, towerIndicator]; split_ifs <;> simp
    have := ev_dLe_g hz (hw ▸ hab)
    rw [sh_eq]; exact this

end Deg
end KoszulShear

theorem shearMapFacts : ShearMapFacts := by
  intro p _ r m hr
  refine ⟨fun Q => KoszulShear.shearInv_shearMap Q, fun j hj => ⟨KoszulShear.shearInv_X_a0 j hj, KoszulShear.shearInv_X_b0 j hj⟩,
    fun y j hj ha hb => KoszulShear.shearInv_X_of_ne y j hj ha hb, fun x Q _ hQ => KoszulShear.shearInv_mem_weightedDegreeLE hr x Q hQ,
    fun x y Q hy hx hab => KoszulShear.sh_deg hr x y Q hy hx hab⟩

end AbcNumberFields.A
