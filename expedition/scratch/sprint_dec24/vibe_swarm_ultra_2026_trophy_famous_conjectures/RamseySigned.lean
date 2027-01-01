import RamseyCompletion

namespace OAI.EuclideanRamsey
noncomputable section

variable {s d : ℕ}

/-- The signed evaluation measure vanishes separately at each point. The
    gradient moment and negative trace are compared before normalization. -/
def SignedRows (a : Fin s → Space d) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Fin d → ℝ) (b : ι → ℝ) (w : ι → ℚ) (z : ℝ),
      0 < z ∧
      (∀ i (f : ℝ → ℝ), (∑ r, (w r : ℝ) * f (rowValue (u r) (b r) (a i))) = 0) ∧
      (∀ k l, (∑ r, (w r : ℝ) * (u r k * u r l)) = if k = l then z else 0) ∧
      (∑ r, max (-(w r : ℝ)) 0 * (∑ k, u r k ^ 2)) < ε * z

variable {ι : Type} [Fintype ι]

private theorem integerize (w : ι → ℚ) :
    ∃ (M : ℝ) (p n : ι → ℕ), 0 < M ∧
      (∀ r, (p r : ℝ) - n r = M * w r) ∧
      ∀ r, (n r : ℝ) = M * max (-(w r : ℝ)) 0 := by
  let m := ∏ r, (w r).den
  have hm : 0 < m := Finset.prod_pos fun r _ => (w r).den_pos
  have he (r : ι) : ∃ t : ℤ, (t : ℝ) = (m : ℝ) * w r := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun x => (w x).den) (Finset.mem_univ r)
    change m = (w r).den * k at hk
    refine ⟨(w r).num * (k : ℤ), ?_⟩
    have hc : ((w r).den : ℝ) * (w r : ℝ) = (w r).num := by
      exact_mod_cast (w r).den_mul_eq_num
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hc]
    ring
  choose t ht using he
  refine ⟨m,fun r => (t r).toNat, fun r => (-(t r)).toNat, by exact_mod_cast hm, ?_, ?_⟩
  · intro r
    rw [← ht]
    exact_mod_cast Int.toNat_sub_toNat_neg (t r)
  · intro r
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg m), mul_zero, mul_neg, ← ht]
    exact_mod_cast Int.toNat_eq_max (-(t r))

private theorem repeat_sum (m : ι → ℕ) {N : ℕ} (h : ∑ r, m r = N) :
    ∃ e : Fin N → ι, ∀ f : ι → ℝ, ∑ i, f (e i) = ∑ r, (m r : ℝ) * f r := by
  let e : Fin N ≃ (Σ r, Fin (m r)) := (Fintype.equivFinOfCardEq
    (show Fintype.card (Σ r, Fin (m r)) = N by simpa only [Fintype.card_sigma,
      Fintype.card_fin] using h)).symm
  refine ⟨fun i => (e i).1,fun f => ?_⟩
  rw [Equiv.sum_comp e (fun y => f y.1), Fintype.sum_sigma]
  simp

private theorem expand_weights (w : ι → ℚ) (hw : ∑ r, (w r : ℝ) = 0) :
    ∃ (M : ℝ) (N : ℕ) (p n : Fin N → ι), 0 < M ∧
      (∀ f : ι → ℝ, (∑ i, f (p i)) - (∑ i, f (n i)) = M * ∑ r, (w r : ℝ) * f r) ∧
      ∀ f : ι → ℝ, (∑ i, f (n i)) = M * ∑ r, max (-(w r : ℝ)) 0 * f r := by
  obtain ⟨M,v,t,hM,hd,ht⟩ := integerize w
  have he : ∑ r, t r = ∑ r, v r := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, Nat.cast_sum, eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [hd, ← Finset.mul_sum, hw, mul_zero]
  obtain ⟨p,hp⟩ := repeat_sum v rfl
  obtain ⟨n,hn⟩ := repeat_sum t he
  refine ⟨M,_,p,n,hM,fun f => ?_,fun f => ?_⟩
  · rw [hp, hn, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [← sub_mul, hd, mul_assoc]
  · rw [hn, Finset.mul_sum]
    simp only [ht, mul_assoc]

private theorem counts_of_tests {N : ℕ} (x y : Fin N → ℝ)
    (h : ∀ f : ℝ → ℝ, (∑ j, f (x j)) - (∑ j, f (y j)) = 0) (t : ℝ) :
    Nat.card {j // x j = t} = Nat.card {j // y j = t} := by
  classical
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
  simpa only [Finset.sum_boole] using sub_eq_zero.mp (h (fun z => if z = t then 1 else 0))

private theorem row_div (u : Fin d → ℝ) (b : ℝ) (a : Space d) (c : ℝ) :
    rowValue (fun k => u k / c) (b / c) a = rowValue u b a / c := by
  simp only [rowValue, div_mul_eq_mul_div, ← Finset.sum_div, add_div]

/-- Clear a common denominator of the signed measure, repeat rows by their
    integer multiplicities and rescale both lists by the same positive factor. -/
theorem balancedRows_of_signed (a : Fin s → Space d) (i₀ : Fin s) (h : SignedRows a) :
    BalancedRows a := by
  intro ε hε
  obtain ⟨ι,_,u,b,w,z,hz,he,hg,ht⟩ := h ε hε
  have hw : ∑ r, (w r : ℝ) = 0 := by simpa using he i₀ (fun _ => 1)
  obtain ⟨M,N,p,n,hM,hd,hn⟩ := expand_weights w hw
  let c := Real.sqrt (M * z)
  have hp : 0 < M * z := mul_pos hM hz
  have hc : c ^ 2 = M * z := Real.sq_sqrt hp.le
  refine ⟨N,fun j k => u (p j) k / c, fun j k => u (n j) k / c,
    fun j => b (p j) / c, fun j => b (n j) / c, ?_, ?_, ?_⟩
  · intro i
    apply counts_of_tests
    intro f
    simp only [row_div]
    have htest := hd (fun r => f (rowValue (u r) (b r) (a i) / c))
    rw [he i (fun x => f (x / c)), mul_zero] at htest
    exact htest
  · intro k l
    simp only [div_mul_div_comm, ← sq, ← Finset.sum_div, ← sub_div, hc]
    rw [hd (fun r => u r k * u r l), hg k l]
    split
    · exact div_self hp.ne'
    · rw [mul_zero, zero_div]
  · simp only [div_pow, ← Finset.sum_div, hc]
    rw [hn (fun r => ∑ k, u r k ^ 2), div_lt_iff₀ hp]
    exact (mul_lt_mul_of_pos_left ht hM).trans_eq (by ring)

end
end OAI.EuclideanRamsey
