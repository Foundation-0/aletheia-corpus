import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.LinearCombination

namespace PCurvatureTheory.Diag.Residue
open Polynomial Finset
variable {K ι : Type} [Field K] [Fintype ι] {d e : ℕ} {F : (ι → ℕ) → K}

variable (K ι) in
def pol (d : ℕ) : Submodule K ((ι → ℕ) → K) :=
  .span K {F | ∃ Q : ι → K[X], (∀ i, (Q i).natDegree ≤ d) ∧ ∀ a, F a = ∏ i, (Q i).eval (a i : K)}

theorem const_mem (x : K) : (fun _ => x) ∈ pol K ι d := by
  simpa [Pi.smul_def] using (pol K ι d).smul_mem x (x := fun _ => 1) (Submodule.subset_span ⟨1, by simp, by simp⟩)

theorem prod_mul_mem (h : F ∈ pol K ι d) (P : ι → K[X]) (hP : ∀ i, (P i).natDegree ≤ e) :
    (fun a : ι → ℕ => (∏ i, (P i).eval (a i : K)) * F a) ∈ pol K ι (d + e) := by
  refine Submodule.span_le (p := (pol K ι (d + e)).comap (LinearMap.mulLeft K fun a : ι → ℕ => ∏ i, (P i).eval (a i : K))) |>.2 ?_ h
  rintro F ⟨Q, hQ, hF⟩
  exact Submodule.subset_span ⟨fun i => Q i * P i, fun i => natDegree_mul_le_of_le (hQ i) (hP i), by simp [hF, prod_mul_distrib, mul_comm]⟩

theorem extend (h : F ∈ pol K ι d) : ∃ G : (ι → K) → K, (∀ a, F a = G fun i => a i) ∧
    ∀ x v : ι → K, ∃ P : K[X], P.natDegree ≤ Fintype.card ι * d ∧ ∀ t, P.eval t = G fun i => v i * t + x i := by
  induction h using Submodule.span_induction with
  | mem F h =>
    obtain ⟨Q, hQ, hF⟩ := h
    refine ⟨fun x => ∏ i, (Q i).eval (x i), hF, fun x v => ⟨∏ i, (Q i).comp (C (v i) * X + C (x i)), ?_, by simp [eval_prod]⟩⟩
    refine (natDegree_prod_le _ _).trans (sum_le_card_nsmul _ _ _ fun i _ => natDegree_comp_le.trans ?_)
    exact (Nat.mul_le_mul (hQ i) natDegree_linear_le).trans_eq (mul_one d)
  | zero => exact ⟨0, by simp, fun _ _ => ⟨0, by simp⟩⟩
  | add F F' _ _ h h' =>
    choose G hG P hd hP using h
    choose G' hG' P' hd' hP' using h'
    exact ⟨G + G', by simp [hG, hG'], fun x v => ⟨_, natDegree_add_le_of_degree_le (hd x v) (hd' x v), by simp [hP, hP']⟩⟩
  | smul c F _ h =>
    choose G hG P hd hP using h
    exact ⟨c • G, by simp [hG], fun x v => ⟨_, (natDegree_smul_le c _).trans (hd x v), by simp [hP]⟩⟩

theorem lagrange {P : K[X]} {D : ℕ} (h : P.natDegree < D) :
    P.eval (-1) = ∑ N ∈ range D, (-1) ^ N * (D.choose (N + 1) : K) * P.eval (N : K) := by
  have h0 := congr((-1) ^ D * $(fwdDiff_iter_eq_zero_of_degree_lt h) (-1))
  rw [fwdDiff_iter_eq_sum_shift, mul_sum, sum_congr rfl (g := fun N : ℕ => (-1) ^ N * (D.choose N : K) * P.eval (N - 1 : K))] at h0
  · simp [sum_range_succ', pow_succ] at h0
    linear_combination h0
  · intro N hN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hN)
    rcases neg_one_pow_eq_or K j with hj | hj <;> simp [pow_add, hj, neg_add_eq_sub, mul_assoc]

variable [CharZero K]

theorem exists_choose (m : ℕ) : ∃ B : K[X], B.natDegree ≤ m ∧ B.eval (-1) = (-1) ^ m ∧ ∀ N : ℕ, B.eval (N : K) = N.choose m := by
  have h : (m.factorial : K) ≠ 0 := mod_cast m.factorial_ne_zero
  have e : (descPochhammer K m).eval (-1) = m.factorial * (-1) ^ m := by
    clear h
    induction m with
    | zero => simp
    | succ m ih => rw [descPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
  exact ⟨(m.factorial : K)⁻¹ • descPochhammer K m, (natDegree_smul_le _ _).trans (by simp), by simp [e, h],
    by simp [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, h]⟩

theorem exists_sum {Q : K[X]} (h : Q.natDegree ≤ d) :
    ∃ P : K[X], P.natDegree ≤ d + 1 ∧ ∀ n : ℕ, P.eval (n : K) = ∑ j ∈ range n, Q.eval (j : K) := by
  refine ⟨∑ k ∈ range (d + 1), Q.coeff k • ∑ i ∈ range (k + 1), monomial (k + 1 - i) (_root_.bernoulli i * (k + 1).choose i / (k + 1) : K),
    natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_smul_le _ _).trans <|
      natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by grind), fun n => ?_⟩
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le h), eval_finsetSum, eval_smul, eval_monomial]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have e := congr(($(sum_range_pow n k) : K))
  push_cast at e
  simp only [← mul_sum, e, smul_eq_mul, div_mul_eq_mul_div]

variable [DecidableEq ι]

theorem mem_pol_succ (h : ∀ ν, (fun a => F (a + Pi.single ν 1) - F a) ∈ pol K ι d) : F ∈ pol K ι (d + 1) := by
  suffices ∀ s : Finset ι, (fun a : ι → ℕ => F fun i => if i ∈ s then a i else 0) ∈ pol K ι (d + 1) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const_mem _
  | insert ν s hν ih =>
    let pt (a : ι → ℕ) (j : ℕ) (i : ι) := if i = ν then j else if i ∈ s then a i else 0
    let T : Module.End K ((ι → ℕ) → K) := .pi fun a => ∑ j ∈ range (a ν), .proj (pt a j)
    have key : pol K ι d ≤ (pol K ι (d + 1)).comap T := Submodule.span_le.2 fun G ⟨Q, hQ, hG⟩ => by
      obtain ⟨P, hd, hP⟩ := exists_sum (hQ ν)
      refine Submodule.subset_span ⟨fun i => if i = ν then P else if i ∈ s then Q i else C ((Q i).eval 0), fun i => ?_, fun a => ?_⟩
      · dsimp only; split_ifs <;> simp [hd, (hQ i).trans]
      simp only [T, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, hG, Fintype.prod_eq_mul_prod_compl ν, pt, ite_true, hP, sum_mul]
      congr! 3 with j _ i hi
      have : i ≠ ν := by simpa using hi
      by_cases h : i ∈ s <;> simp [this, h]
    convert add_mem ih (key (h ν)) using 2 with a
    have e (j) : pt a j + Pi.single ν 1 = pt a (j + 1) := by ext i; by_cases h : i = ν <;> simp [pt, h]
    have e0 : pt a 0 = fun i => if i ∈ s then a i else 0 := by grind
    simp only [T, Pi.add_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, e]
    rw [sum_range_sub fun j => F (pt a j), e0, add_sub_cancel]
    congr 1; grind

theorem line (h : F ∈ pol K ι d) (x : ι → ℤ) {i : ι} (hi : 0 < x i) (h0 : ∀ a : ι → ℕ, a i = x i - 1 → F a = 0) :
    ∃ P : K[X], P.natDegree ≤ Fintype.card ι * d ∧ P.eval (-1) = 0 ∧ ∀ (N : ℕ) (a : ι → ℕ), (∀ i, a i = N + x i) → P.eval (N : K) = F a := by
  obtain ⟨G, hG, H⟩ := extend h
  obtain ⟨P, hd, hP⟩ := H (x ·) 1
  obtain ⟨Q, -, hQ⟩ := H (-1 + x ·) fun j => if j = i then 0 else 1
  refine ⟨P, hd, ?_, fun N a ha => by rw [hP, hG]; congr! 2 with j; simpa using congr(($(ha j) : K)).symm⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun j => (x j).natAbs
  have : Q = 0 := eq_zero_of_infinite_isRoot _ <| ((Set.Ioi_infinite B).image (Nat.cast_injective (R := K)).injOn).mono <| by
    rintro _ ⟨n, hn, rfl⟩
    have this (j : ι) : ∃ a : ℕ, (a : ℤ) = (if j = i then 0 else (n : ℤ)) + (-1 + x j) := CanLift.prf _ (by grind)
    choose a ha using this
    show Q.eval _ = 0
    rw [← h0 a (by grind), hQ, hG]
    congr! 2 with j; simpa using congr(($(ha j) : K)).symm
  simpa [hP, this] using (hQ 0).symm

end PCurvatureTheory.Diag.Residue
