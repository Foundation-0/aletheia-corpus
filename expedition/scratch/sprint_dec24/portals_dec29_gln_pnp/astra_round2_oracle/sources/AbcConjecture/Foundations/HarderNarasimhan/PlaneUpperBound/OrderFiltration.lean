module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneUpperBound.Pencil

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneUpperBound
open HarderNarasimhan HarderNarasimhan.PlaneUpperBound PP.Sub FiniteLengthSystem TernaryForms HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : Plane p M) {n : ℕ}

theorem E_le_chain : P.E n ≤ chain P n 0 := fun _ hx =>
  ⟨hx, (mem_directSumSub _ _).2 fun m => by simpa using ((mem_E P).1 hx).1 m⟩

theorem eq_zero_of_chain {x : Mon n → M.W} (hx : x ∈ (chain P n (n + 1)).1) {m : Mon n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (mem_directSumSub _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (mem_bot.1 this) ()

theorem chain_zero : chain P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => mem_bot.2 <| funext fun m =>
  eq_zero_of_chain P hx (by have := sum_perm 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem div_mem_lineCond {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : Mon (n + 1) → M.W} (hx : x ∈ (lineCond g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (lineCond g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := act_ternarySymPowerMatrix_up hinv h₀
  rw [act_ternarySymPowerMatrix_inv hg] at e
  refine ⟨y ∘ up 1, (mem_directSumSub _ _).2 fun m => ?_, ?_⟩
  · simpa [up_val] using (mem_directSumSub _ _).1 hy (up 1 m)
  · rw [e, act_act, ← ternarySymPowerMatrix_mul, Matrix.nonsing_inv_mul g hg.isUnit, ternarySymPowerMatrix_one, act_one]

theorem length_chain_le : lg (chain P (n + 1) (n + 2)) ≤ lg (P.E n) := by
  have ker : chain P (n + 1) (n + 2) ⊓ comap (sel K (up 0)) (⊥ : M.Sub (Mon n)) = ⊥ :=
    le_bot_iff.1 fun x hx => mem_bot.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact eq_zero_of_chain P hx.1 hm
      · obtain ⟨m', rfl⟩ := exists_up hm
        exact congrFun (mem_bot.1 (mem_comap_selection_iff.1 hx.2)) m'
  rw [length_eq_map_add_ker (sel K (up 0 : Mon n → _)), ker, length_bot₂, add_zero]
  refine length_mono₂ fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map_selection_iff.1 hy
  refine (mem_E P).2 ⟨fun m => ?_, fun j a => div_mem_lineCond (det_lineMat j a) (lineMat_one j a)
    (((mem_E P).1 hx.1).2 j a) fun _ => eq_zero_of_chain P hx⟩
  have hm : m.1 0 < n + 1 := by have := sum_perm 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [up_val, hm, ← sub_sub] using (mem_directSumSub _ _).1 hx.2 (up 0 m)

def flip {k : ℕ} (D : Data M k) : Data M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  apart v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.apart h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def line : Data M (allRationalNodes p K).card := flip (ofNodes (allRationalNodes p K) (onRat p P.H) ((p + 1) * P.c.R))

theorem line_fib : (line P).hn.fib (1, 0) = hFin (allRationalNodes p K) (onRat p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [hFin, pt] using hnCurve_fiber_pgl _ (line P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem line_totalRange : (line P).RR = (p + 1) * ((p + 1) * P.c.R) := totalRange_ofNodes_allN (onRat p P.H) ((p + 1) * P.c.R)

theorem line_node (v : Fin (allRationalNodes p K).card) :
    ∃ j, ∃ c : K, lineBlock K j 0 = c • (line P).g v 0 ∧ (line P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := exists_node (intLab_H P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [line, flip]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [lineBlock, nodeMat, rat, Algebra.algebraMap_eq_smul_one]

theorem proj_mem_tw {i : ℕ} (hi : i ≤ n) {x : Mon n → M.W} (hx : x ∈ (chain P n i).1) {π}
    (hπ : IsProj P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (tw (line P) (cellAt P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine mem_tw _ ((mem_directSumSub _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := line_node P v
  obtain ⟨y, -, rfl⟩ := ((mem_E P).1 hx.1).2 j 0
  refine flag_le_flag ((line P).det v) hg
    (fun r r' h => Fil.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (mem_directSumSub _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := slice_zero (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (slice_two (Equiv.swap 1 2) _ r).trans (by omega)
    have := proj_mem_H P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [PP.act_end]
    exact funext fun r => congrArg π (congrFun ((isBlock_lineMat j).act_slice (Nat.sub_le n i) y).symm r)

theorem length_chain_step {i : ℕ} (hi : i ≤ n) : lg (chain P n i) ≤ lg (chain P n (i + 1)) +
    lg (tw (line P) (cellAt P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := exists_proj P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (slice_two (finRotate 3) _ r).trans (by omega)
  refine (length_le_of_map_le (sel K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := tw (line P) (cellAt P.c (P.c.R - i)) i (n - i + 1))
    (Z := directSumSub fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (length_mono₂ fun x hx => ⟨hx.1.1, (mem_directSumSub _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := mem_map_selection_iff.1 hy
    refine mem_sup.2 ⟨_, proj_mem_tw P hi hx hπ, fun r => _ - π _, (mem_directSumSub _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (mem_directSumSub _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := exists_slice (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (mem_directSumSub _ _).1 (mem_comap_selection_iff.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (mem_directSumSub _ _).1 hx.1.2 m

theorem intLab_fib :
    IsIntegerLabel (hFin (allRationalNodes p K) (onRat p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← line_fib, ← line_totalRange]
  exact (line P).intLab_fib (by simp)

theorem cell_inf_le_Theta (i r : ℕ) :
    cellAt P.c (P.c.R - i) ⊓ ((line P).hn.fib (1, 0)).step ((line P).RR - ((allRationalNodes p K).card * i + r : ℕ)) ≤
      P.Theta.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [line_totalRange, line_fib, card_allRationalNodes]
  refine le_trans (inf_le_inf_left _ (Fil.anti _ (le_of_eq ?_))) ((cellAt_inf_le_box P.c (intLab_fib P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (Fil.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem length_E_le_sum_Theta_steps (n : ℕ) : lg (P.E n) ≤ lg (chain P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), lg (P.Theta.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    cellAt P.c (P.c.R - i) ⊓ ((line P).hn.fib (1, 0)).step ((line P).RR - ((allRationalNodes p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, lg (P.E n) ≤ lg (chain P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), lg (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using length_mono₂ (E_le_chain P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), length_chain_step P (n := n) (i := N) (by omega),
        length_le_line_count (line P) (cellAt P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => lg (Y i r)]
  refine Finset.sum_le_sum fun d _ => sum_length_le_of_cells P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using cell_inf_le_Theta P i (d - i)

end PlaneUpperBound
end AbcFoundations.JetTheory
