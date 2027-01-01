import Mathlib.Tactic
namespace RenewalPlacement
open Finset

theorem factorial_growth (x r : ℕ) : x.factorial*x^r≤(x+r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc,Nat.add_succ,Nat.factorial_succ]
    calc
      _ ≤ (x+r).factorial*x := Nat.mul_le_mul_right _ ih
      _ ≤ (x+r+1)*(x+r).factorial := by nlinarith

theorem placement_bound (x q k F : ℕ) (hk : k≤q) (hF : F+k≤x+q) :
    x.factorial*(F+k).choose k*k.factorial*x^(q-k)≤(x+q).factorial := by
  have hk' : k≤x+q := by omega
  have hchoose := Nat.choose_le_choose k hF
  have hfac := factorial_growth x (q-k)
  have hsum : x+(q-k)=x+q-k := by omega
  rw [hsum] at hfac
  calc
    _ ≤ x.factorial*(x+q).choose k*k.factorial*x^(q-k) := by gcongr
    _ = (x+q).choose k*k.factorial*(x.factorial*x^(q-k)) := by ring
    _ ≤ (x+q).choose k*k.factorial*(x+q-k).factorial := Nat.mul_le_mul_left _ hfac
    _ = _ := Nat.choose_mul_factorial_mul_factorial hk'

theorem upper_factorial_ratio (x q k F : ℕ) (hx : 0<x) (hk : k≤q) (hF : F+k≤x+q) :
    ((x.factorial:ℚ)*((F+k).choose k))/( (x+q).factorial : ℚ) ≤
      1/((k.factorial:ℚ)*(x:ℚ)^(q-k)) := by
  have h1 := placement_bound x q k F hk hF
  have hcast : ((x.factorial:ℚ)*((F+k).choose k))*k.factorial*(x:ℚ)^(q-k)≤
      ((x+q).factorial:ℚ) := by exact_mod_cast h1
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

def factor (x j : ℕ) : ℚ := (x-j:ℕ)/(x+j+1:ℕ)

def ratio (x q : ℕ) : ℚ := if q≤x then ∏ j ∈ Finset.range q, factor x j else 0

theorem factor_nonneg (x j : ℕ) : 0≤factor x j := by unfold factor; positivity

theorem factor_le_one (x j : ℕ) : factor x j≤1 := by
  unfold factor
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (show x-j≤x+j+1 by omega)

theorem prod_one_sub_le_sum {n : ℕ} (f : ℕ → ℚ)
    (h0 : ∀ j<n,0≤f j) (h1 : ∀ j<n,f j≤1) :
    1-(∏ j ∈ Finset.range n,f j)≤∑ j ∈ Finset.range n,(1-f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0' : ∀ j<n,0≤f j := fun j hj => h0 j (by omega)
    have h1' : ∀ j<n,f j≤1 := fun j hj => h1 j (by omega)
    have hprod := Finset.prod_le_one (f:=f) (s:=Finset.range n)
      (fun i hi => h0' i (Finset.mem_range.mp hi)) (fun i hi => h1' i (Finset.mem_range.mp hi))
    have hi := ih h0' h1'
    rw [Finset.prod_range_succ,Finset.sum_range_succ]
    have hsign := mul_nonneg (sub_nonneg.mpr hprod) (sub_nonneg.mpr (h1 n (by omega)))
    nlinarith

theorem odd_sum (n : ℕ) : ∑ j ∈ Finset.range n,(2*(j:ℚ)+1)=(n:ℚ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

theorem ratio_nonneg (x q : ℕ) : 0≤ratio x q := by
  unfold ratio
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => factor_nonneg x i)
  · norm_num

theorem ratio_linear_bound (x q : ℕ) (hx : 0<x) :
    1-ratio x q≤(q:ℚ)^2/(x:ℚ) := by
  by_cases hq : q≤x
  · rw [ratio,if_pos hq]
    have h := prod_one_sub_le_sum (n:=q) (factor x) (fun _ _ => factor_nonneg _ _) (fun _ _ => factor_le_one _ _)
    apply h.trans
    calc
      _ ≤ ∑ j ∈ Finset.range q,(2*(j:ℚ)+1)/(x:ℚ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjx : j≤x := by have := Finset.mem_range.mp hj; omega
        unfold factor
        rw [Nat.cast_sub hjx]
        have he : 1-((x:ℚ)-(j:ℚ))/((x+j+1:ℕ):ℚ) =
            (2*(j:ℚ)+1)/((x+j+1:ℕ):ℚ) := by push_cast; field_simp; ring
        rw [he]
        apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hx)
        exact_mod_cast (show x≤x+j+1 by omega)
      _ = _ := by rw [← Finset.sum_div,odd_sum]
  · rw [ratio,if_neg hq,sub_zero]
    apply (le_div_iff₀ (by exact_mod_cast hx : 0<(x:ℚ))).mpr
    have hq' : (x:ℚ)<q := by exact_mod_cast (lt_of_not_ge hq)
    have hq1 : (1:ℚ)≤q := by exact_mod_cast (show 1≤q by omega)
    nlinarith

theorem block_slack {ι : Type*} [Fintype ι] (a s : ι → ℤ)
    (ha : ∀ i,a i= -1 ∨ a i=0 ∨ a i=1)
    (hs : ∀ i,s i ≤ (if a i=1 then -1 else 1))
    (hspan : 0≤∑ i,s i) :
    (Fintype.card ι:ℤ) ≤ 2*((Fintype.card ι:ℤ)-∑ i,a i) ∧
      (∑ i,a i) ≤ (Fintype.card ι:ℤ)-∑ i,a i := by
  classical
  have hsum : ∀ i,2*a i+s i≤1 := by
    intro i
    rcases ha i with he|he|he <;> have h := hs i <;> simp [he] at h ⊢ <;> linarith
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsum i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  omega

theorem descending_product (x q : ℕ) (hq : q≤x) :
    (∏ j ∈ Finset.range q, (x-j))* (x-q).factorial=x.factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq' : q≤x := by omega
    have he : x-q=(x-(q+1))+1 := by omega
    rw [Finset.prod_range_succ,mul_assoc,he,← Nat.factorial_succ,← he]
    exact ih hq'

theorem ascending_product (x q : ℕ) :
    x.factorial*(∏ j ∈ Finset.range q,(x+j+1))=(x+q).factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ,← mul_assoc,ih,show x+(q+1)=x+q+1 by omega,Nat.factorial_succ]
    ring

theorem marked_slot_identity (x q : ℕ) (hq : q≤x) :
    ((x.choose q:ℚ)*(x.factorial:ℚ))/((x+q).factorial:ℚ) = ratio x q/(q.factorial:ℚ) := by
  rw [ratio,if_pos hq]
  unfold factor
  rw [Finset.prod_div_distrib]
  have hdesc := descending_product x q hq
  have hasc := ascending_product x q
  have hchoose := Nat.choose_mul_factorial_mul_factorial hq
  have hD : (0:ℚ)<(∏ j ∈ Finset.range q, ((x+j+1:ℕ):ℚ)) :=
    Finset.prod_pos (fun i _ => by positivity)
  have hdesc' : (∏ j ∈ Finset.range q, ((x-j:ℕ):ℚ))*((x-q).factorial:ℚ)=x.factorial := by exact_mod_cast hdesc
  have hasc' : (x.factorial:ℚ)*(∏ j ∈ Finset.range q, ((x+j+1:ℕ):ℚ))=(x+q).factorial := by exact_mod_cast hasc
  have hchoose' : (x.choose q:ℚ)*(q.factorial:ℚ)*((x-q).factorial:ℚ)=x.factorial := by exact_mod_cast hchoose
  have hd : (x.choose q:ℚ)*(q.factorial:ℚ)=(∏ j ∈ Finset.range q,((x-j:ℕ):ℚ)) := by
    apply mul_right_cancel₀ (by positivity : ((x-q).factorial:ℚ)≠0)
    rw [hchoose',hdesc']
  rw [← hasc']
  field_simp
  exact hd

end RenewalPlacement
#print axioms RenewalPlacement.factorial_growth
#print axioms RenewalPlacement.placement_bound
#print axioms RenewalPlacement.upper_factorial_ratio
#print axioms RenewalPlacement.factor_nonneg
#print axioms RenewalPlacement.factor_le_one
#print axioms RenewalPlacement.prod_one_sub_le_sum
#print axioms RenewalPlacement.odd_sum
#print axioms RenewalPlacement.ratio_nonneg
#print axioms RenewalPlacement.ratio_linear_bound
#print axioms RenewalPlacement.block_slack
#print axioms RenewalPlacement.descending_product
#print axioms RenewalPlacement.ascending_product
#print axioms RenewalPlacement.marked_slot_identity
