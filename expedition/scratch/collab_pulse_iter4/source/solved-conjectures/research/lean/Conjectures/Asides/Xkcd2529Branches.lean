import Conjectures.Asides.Xkcd2529Cutoff

/-! # Counting extensions and bounding the cost of a detour -/

namespace MarbleWalk.Approx

private theorem extension {n : ℕ} {w : Path} (hw : SAW (n+1) w) : (extend w).length ≤ 3 := by
  obtain ⟨len,h,_⟩ := hw
  match w with
  | [] => simp at len
  | [_] => simp at len
  | p :: q :: t =>
    rw [FromOrigin] at h
    have hn : q ∈ neighbors p := by
      rw [mem_neighbors]
      have g := h.1
      unfold Adj at *
      omega
    rw [extend,List.length_map,List.headD_cons]
    have e : ((neighbors p).filter (fun r => decide (r ∉ p::q::t))).length <
        (neighbors p).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨q,hn,by simp⟩
    exact Nat.le_of_lt_succ e

private theorem length_bound {n : ℕ} (v : List Path) (h : ∀ w ∈ v, SAW (n+1) w) :
    (step v).length ≤ v.length*3 := by
  induction v with
  | nil => simp [step]
  | cons w v ih =>
    have hw := extension (h w (by simp))
    have hv := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [step,List.flatMap_cons,List.length_append,List.length_cons] at hv ⊢
    omega

theorem count_upper (n : ℕ) : (space (n+1)).card ≤ 4*3^n := by
  rw [space_card]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [walks.eq_2,pow_succ,← mul_assoc]
    exact (length_bound (n := n) (walks (n+1)) fun _ hw => mem_walks.mp hw).trans
      (Nat.mul_le_mul_right _ ih)

theorem detour_price {N k m : ℕ} {z : ℝ} (p : Parameters N k m z) :
    ((space (2*(N*m+2))).card:ℝ) ≤ 108*Real.sqrt (N*k:ℕ) := by
  have h := count_upper (2*(N*m)+3)
  rw [show 2*(N*m)+3+1 = 2*(N*m+2) by omega,pow_add] at h
  have h₁ : ((space (2*(N*m+2))).card:ℝ) ≤ 4*((3:ℝ)^(2*(N*m))*3^3) := by
    exact_mod_cast h
  have h₂ : (3:ℝ)^(2*(N*m)) ≤ Real.sqrt (N*k:ℕ) := by
    have h₀ : 0 < (↑(N*k:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos p.Npos p.kpos
    conv_rhs => rw [← Real.exp_log h₀,← Real.exp_half]
    rw [← Real.exp_log (by positivity : 0 < (3:ℝ)^(2*(N*m))),Real.log_pow,
      Real.exp_le_exp,← p.power]
    push_cast
    linarith [p.upper]
  linarith

end MarbleWalk.Approx
