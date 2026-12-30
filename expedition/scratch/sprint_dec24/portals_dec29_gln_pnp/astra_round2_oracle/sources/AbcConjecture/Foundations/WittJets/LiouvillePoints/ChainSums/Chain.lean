module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationEmbedding
import AbcConjecture.Foundations.Places.MergeDefects.Steps
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.ChainSums
open HCone

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_le_sum_conv_of_chain (hY : Merge.IsBoundedRangeChain r Y) (hZ : Merge.IsBoundedRangeChain r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (Merge.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => hZ.anti h) fun h => hZ.anti h
  have main := Merge.sum_le_sum_conv hY hZ (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem sum_conv_of_chain (hY : Merge.IsBoundedRangeChain r Y) (hZ : Merge.IsBoundedRangeChain r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (Merge.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (sum_le_sum_conv_of_chain hY hZ h0 hc χ h₀)
  have neg := sum_le_sum_conv_of_chain hY hZ h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section Labels
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_step_add (h : HarderNarasimhan.IsIntegerLabel y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem sum_step_box (h : HarderNarasimhan.IsIntegerLabel y ρ) (h' : HarderNarasimhan.IsIntegerLabel y' ρ') (hc : Comonotone y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := mesh_iff_intLab.2 (h.mono (Nat.le_add_right ρ ρ'))
  have my' := mesh_iff_intLab.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.ranged one_pos floor.le
  obtain ⟨hZ, top'⟩ := my'.ranged one_pos floor.le
  have merge := sum_conv_of_chain hY hZ (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.box_step one_pos my' i
  simp only [floor] at conv
  simp only [Merge.conv, ← conv] at merge
  have wide := sum_step_add h φ ρ'
  have wide' := sum_step_add h' φ ρ
  have wideBox := sum_step_add (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at wide'
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at wideBox
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, wide', wideBox] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem intLab_ind (U : M.Sub Unit) : HarderNarasimhan.IsIntegerLabel (Fil.ind U : M.F) 1 := by
  refine ⟨fun a => ?_, Fil.ind_step_of_nonpos U (by simp), Fil.ind_step_of_one_lt U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [Fil.ind_step, low, high]
end Labels

section Steps
variable {L : Type*} [RkLat L] {y y' w w' : Fil L}

def StepsIn (w y : Fil L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem StepsIn.comono (h : StepsIn w y) (h' : StepsIn w' y') (hc : Comonotone y y') : Comonotone w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem StepsIn.addConst (h : StepsIn w y) (c : ℝ) : StepsIn (w.addConst c) y := fun a => h (a - c)

theorem stepsIn_clip_self (y : Fil L) (a : ℝ≥0) : StepsIn (y.clip a) y := fun b => by
  rw [Fil.step_clip_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem stepsIn_smul (y : Fil L) (t : ℝ≥0) : StepsIn (t • y) y := fun b => by
  rw [Fil.smul_def, Fil.scale_step, Fil.const_step]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem comono_ind {U U' : L} (h : U' ≤ U) : Comonotone (Fil.ind U) (Fil.ind U') := fun a b => by
  rw [Fil.ind_step, Fil.ind_step]
  split_ifs <;> simp [h]
end Steps

section Heights
variable {A : Arith} (d : Degree A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem D_eq_sum (fy : A.Fin' y) (h : HarderNarasimhan.IsIntegerLabel y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.Dnu_triv, d.degTw_triv] using d.Dnu_eq_sum (Arith.Twist.triv A) fy h

theorem D_box (fy : A.Fin' y) (fy' : A.Fin' y') (h : HarderNarasimhan.IsIntegerLabel y ρ) (h' : HarderNarasimhan.IsIntegerLabel y' ρ') (hc : Comonotone y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [D_eq_sum d (fy.box fy') (h.box h'), D_eq_sum d fy h, D_eq_sum d fy' h', sum_step_box h h' hc, neg_add]

theorem bInf_box (h : HarderNarasimhan.IsIntegerLabel y ρ) (h' : HarderNarasimhan.IsIntegerLabel y' ρ') (hc : Comonotone y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.bInf (y ⊞₂ y') z (ρ + ρ') r t = d.bInf y z ρ r t + d.bInf y' z ρ' r t :=
  sum_step_box h h' hc fun U =>
    d.bFin (Arith.towerSub z r) (towerRow t r) U - FiniteLengthSystem.lg U * (z.mean * Real.log |(t : ℝ)|)

theorem col_ind (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.col ℓ (Fil.ind U) (Fil.ind U') = A.supDef ℓ U U' := by
  have m := mesh_iff_intLab.2 (intLab_ind U)
  have m' := mesh_iff_intLab.2 (intLab_ind U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have corners : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [Arith.col_eq_sum ℓ one_pos m m']
  simp only [m.box_step one_pos m', div_one, Nat.floor_natCast, levels, corners]
  norm_num [Fil.ind_step, Arith.bar_bot, Arith.supDef]
  rw [(A.pl ℓ).T.rel_of_le le_sup_left, (A.pl ℓ).T.rel_of_le (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_of_le le_rfl, sup_comm U', sup_comm (A.bar ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem colInf_ind {U U' : A.M.Sub Unit} (h : A.Word U) (h' : A.Word U') (t : ℝ≥0) (c c' : ℝ) :
    d.colInf ((t • Fil.ind U).addConst c) ((t • Fil.ind U').addConst c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ U U') := by
  have box : (t • Fil.ind U).addConst c ⊞₂ (t • Fil.ind U').addConst c' =
      (t • (Fil.ind (U ⊔ U') ⊞₂ Fil.ind (U ⊓ U'))).addConst (c' + c) := by
    rw [Fil.addConst_box, box_comm, Fil.addConst_box, box_comm, Fil.addConst_addConst, ← smul_box, Fil.ind_box_ind]
  have chain := D_box d (Arith.Fin'.ind (h.sup h')) (Arith.Fin'.ind (h.inf h')) (intLab_ind _) (intLab_ind _)
    (comono_ind inf_le_sup)
  simp only [Degree.colInf, box, d.D_smul, chain, d.D_ind, Arith.col_addConst, Arith.col_smul, col_ind,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem exists_clip (fy : A.Fin' y) (hy : HarderNarasimhan.IsIntegerLabel y ρ) (a : ℝ≥0) : ∃ w, A.Fin' w ∧ d.D w ≤ d.D y ∧
    dist w (y.clip a).ctr ≤ 2 ∧ HarderNarasimhan.IsIntegerLabel w (2 * ⌈(a : ℝ)⌉₊) ∧ StepsIn w y := by
  have hm := TameOperations.mass_one A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.clip n).mean
  have mean : |m| ≤ n := TameOperations.abs_mean_le_of_within hm (Fil.within_clip_self y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.clip n).addConst (⌈-m⌉ : ℤ), (fy.clip n).addConst _, (TameOperations.D_addConst d _ _).trans_le (d.D_clip_le fy n),
    ?_, ((TameOperations.isIntegerLabel_clip hy n).addConst _).mono (by omega), (stepsIn_clip_self y n).addConst _⟩
  have shift : dist ((y.clip n).addConst (⌈-m⌉ : ℤ)) (y.clip n).ctr ≤ 1 := by
    have e : (y.clip n).addConst (⌈-m⌉ : ℤ) = (y.clip n).ctr.addConst (⌈-m⌉ + m) := by
      rw [Fil.ctr, Fil.addConst_addConst]
      congr 1
      ring
    rw [e, Fil.dist_addConst_self hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.clip n).ctr (y.clip a).ctr ≤ 1 := by
    refine (Fil.dist_centered_le₂ hm _ _).trans ((TameOperations.dist_clip_clip_le_abs_sub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.clip n).addConst (⌈-m⌉ : ℤ)) (y.clip n).ctr (y.clip a).ctr]
end Heights

end AbcFoundations.Heights.ChainSums
