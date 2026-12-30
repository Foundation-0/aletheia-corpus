module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.Places.MergeDefects
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Lift
open HCone

section Data
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def threeNodeData (hc : Function.Injective fun i => ((n3 i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) : HarderNarasimhan.Data M 3 where
  g v := HarderNarasimhan.nodeMat (((n3 v : ℤ) : K) : OnePoint K)
  det _ := nodeMat_det _
  apart := nodeMat_apart hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((n3 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ}
theorem threeNodeData_range : (threeNodeData hc z ρ h).RR = 3 * ρ := by simp [HarderNarasimhan.Data.RR, threeNodeData]
def gz3 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(n3 v : ℤ); 0, 1]
theorem threeNodeData_matrix (v : Fin 3) : (threeNodeData hc z ρ h).g v = intCastMatrix₂ K (gz3 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [threeNodeData, nodeMat_coe, gz3]
theorem supNorm_threeNodeMatrix_le (v : Fin 3) : supNorm (gz3 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [gz3, n3]
theorem six_ne_zero : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem threeNodeData_off_six (h6 : ∀ v, ((6 - n3 v : ℤ) : K) ≠ 0) : (threeNodeData hc z ρ h).Off (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨six_ne_zero, fun v => by simpa [HarderNarasimhan.Data.lin, threeNodeData, nodeMat_coe, sub_eq_add_neg] using h6 v⟩
theorem inRange_of_intLab {y : M.F} (h : HarderNarasimhan.IsIntegerLabel y ρ) : InRange y ρ := (mesh_iff_intLab.2 h).2

theorem nrm_fib_le [Infinite K] (hM : M.mass = 1) {p : K × K} (hp : p ≠ 0) :
    nrm ((threeNodeData hc z ρ h).hn.fib p) ≤ ∑ v, nrm (z v) := by
  let D₀ := threeNodeData hc (fun _ => (0 : M.F)) 0 fun _ => HarderNarasimhan.IsIntegerLabel.zero
  have zero : nrm (D₀.hn.fib p) ≤ 0 := by
    have := ((inRange_of_intLab (D₀.intLab_fib hp)).nrm_le hM).1
    rwa [threeNodeData_range, mul_zero, Nat.cast_zero] at this
  have h4 := HarderNarasimhan.dist_harderNarasimhan_fiber_le (threeNodeData hc z ρ h) D₀ rfl p hp
  rwa [nrm_eq_zero.1 (zero.antisymm (nrm_nonneg _))] at h4
end Data

theorem dist_center_self_eq_abs_mean {L : Type*} [RkLat L] (hL : mass L = 1) (x : Fil L) : dist x.ctr x = |x.mean| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), Fil.dist_sq_eq_dist_centered_sq_add hL, Fil.centered_centered hL, Fil.mean_centered hL, sq_abs]
  simp

variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}

theorem reduction_center₂ (P) (y : A.M.F) : A.reduceFiltration P y.ctr = (A.reduceFiltration P y).ctr := by
  rw [Fil.ctr, Fil.ctr, Arith.reduceFil_addConst, Arith.reduceFil_mean]

theorem threeNodes_injective_rat : Function.Injective fun i => ((n3 i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [n3]
theorem six_off_rat (v : Fin 3) : ((6 - n3 v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [n3]
theorem six_off_mod (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - n3 v : ℤ) : Kbar P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [n3] <;> omega

def integralDataThreeNodes (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) (fin : ∀ v, A.Fin' (z v)) : Arith.IntegerNodeData A 3 :=
  ⟨threeNodeData threeNodes_injective_rat z ρ h, gz3, threeNodeData_matrix, fun v => by simp [gz3], fin, 3, supNorm_threeNodeMatrix_le⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) (fin : ∀ v, A.Fin' (z v))
theorem integralDataThreeNodes_RR : (integralDataThreeNodes z ρ h fin).RR = 3 * ρ := threeNodeData_range (hc := threeNodes_injective_rat)
theorem integralDataThreeNodes_off : (integralDataThreeNodes z ρ h fin).Off (qq (6, 1)) := threeNodeData_off_six (hc := threeNodes_injective_rat) six_off_rat
theorem six_exact : InRange ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))) (3 * ρ : ℕ) ∧
    ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))).mean = ∑ v, (z v).mean ∧
    nrm ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))) ≤ ∑ v, nrm (z v) := by
  have off := integralDataThreeNodes_off h fin
  rw [← HarderNarasimhan.Data.hnCurve_fiber_of_off _ off, ← integralDataThreeNodes_RR h fin]
  exact ⟨inRange_of_intLab (HarderNarasimhan.Data.intLab_fib _ off.1), HarderNarasimhan.Data.mean_fib _ off.1,
    nrm_fib_le (hc := threeNodes_injective_rat) A.mass off.1⟩
end Exact

theorem D_six (hA : HeightLaws d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) (fin : ∀ v, A.Fin' (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have F0 := hA.fiberHeight (integralDataThreeNodes z ρ h fin) (6, 1) isCoprime_one_right (integralDataThreeNodes_off h fin)
  have hC := hA.nonneg
  have ht6 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [integralDataThreeNodes_RR] at F0
  refine F0.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left ht6 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem exists_red_six (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ)
    (fin : ∀ v, A.Fin' (z v)) : ∃ E' : HarderNarasimhan.Data (A.res P).M 3, (integralDataThreeNodes z ρ h fin).IsRed P E' ∧
      E'.Off ((6 : ℤ), (1 : ℤ)) ∧ E'.fib ((6 : ℤ), (1 : ℤ)) =
        hZ (K := AlgebraicClosure (ZMod P)) P (fun v => (n3 v : ℤ)) (fun v => A.reduceFiltration P (z v)) 6 := by
  let E' := threeNodeData (threeNodes_injective_algebraicClosure hP) (fun v => A.reduceFiltration P (z v)) ρ fun v => Arith.isIntegerLabel_reduceFil P (h v)
  have off : E'.Off ((6 : ℤ), (1 : ℤ)) := threeNodeData_off_six (six_off_mod P hP)
  refine ⟨E', ⟨threeNodeData_matrix, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.hnCurve_fiber_of_off off, Int.cast_one]
  exact (integerNodeFiber_eq_fib P (threeNodes_injective_algebraicClosure hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem ev_seven_le (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ p : PrimeWindow₂ C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [ev_J_ge 7] with s hJ p
  exact_mod_cast (hJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem op_six (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ nrm w ≤ ∑ v, nrm (y v) + 6 ∧
      Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (n3 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [op_fib hA h₀ (c + 2), ev_seven_le h₀, ev_lam_ge 18, ev_lam_ge (6 + 6 * C), ev_J_ge 3, eventually_error_pos_antitone]
    with s fib seven hl hlC hJ ⟨_, _, _, anti⟩ y R D hy hR hD
  have R0 : 0 ≤ R := (nrm_nonneg _).trans ((hy 0).range.nrm_le A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have ρle : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one R0]
  choose z fin mesh ht near mean using fun v => (hy v).round hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ := fun v => mesh_iff_intLab.1 (mesh v)
  obtain ⟨range, meanE, nrmE⟩ := six_exact int fin
  have RR := integralDataThreeNodes_RR int fin
  have RRle : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have sumD : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have htE := D_six hA int fin (one_le_pow₀ (by linarith)) RRle
  set E := integralDataThreeNodes z ρ int fin
  have hmean : |(E.fib (qq (6, 1))).mean| ≤ 6 := by
    rw [meanE]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.ctr hA (Arith.fin_fib E.toData fin (qq (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (htE.trans (add_le_add sumD ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (Fil.norm_centered_le (L := A.M.Sub Unit) A.mass _).trans (nrmE.trans ?_)
    have : ∀ v, nrm (z v) ≤ nrm (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, near v, show nrm (z v) = dist (z v) 0 from rfl,
        show nrm (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have pow0 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.RR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [RR, show E.H = 3 from rfl]
      push_cast at RRle ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := sumD.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ 3])
    refine (fib E (by rw [RR]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, off', e⟩ := exists_red_six p.1 (seven p) int fin
    have h₁ : dist (A.reduceFiltration p.1 (E.fib (qq (6, 1))).ctr) (A.reduceFiltration p.1 (E.fib (qq (6, 1)))) ≤ 6 :=
      (lipschitz_dist_reduction_le _ _ _).trans ((dist_center_self_eq_abs_mean (L := A.M.Sub Unit) A.mass _).trans_le hmean)
    have h₂ := (hp E' red (6, 1) off').trans (anti (Nat.zero_le _))
    have h₃ := lipschitz_dist_integerNodeFiber_le p.1 (threeNodes_injective_algebraicClosure (seven p)) (fun v => A.reduceFiltration p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFiltration p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFiltration p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFiltration p.1 (y v)) _).trans (by linarith [lipschitz_dist_reduction_le p.1 (z v) (y v), near v])
    rw [e, Sc.ti, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end AbcFoundations.JetTheory.Lift
