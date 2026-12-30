module

public import AbcConjecture.Foundations.Places.VolumeMonotonicity.Monotonicity
public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace VolMon
open Arith PP.Sub Matrix
open HCone (ip coneInner_comm)
variable {A : Arith} (d : Degree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem add_raise {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.Word S) (hV : A.Word V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : NormLe g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.ratVolume (subDirectSum S V) (fromCols t (x • (t * g))) ≤ d.ratVolume S t + FiniteLengthSystem.lg V * Real.log |(x : ℝ)| +
      4 * mg (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (PP.Sub.map_map t g V).ge.trans (map_mono t h)
  have add := mon d hS (word_osum_of_word hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [normLe_one k i, hg k i])
    (by rw [map_fromCols, PP.Sub.map_one]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, comap_zero]; exact le_top)
    (by rw [map_fromCols, sup_eq_left.2 le])
  have raise := sc d hS hV le hx
  have := margin_mono₂ (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem ratVolume_perm_row (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.Word S) (t : Matrix κ ι' ℚ) :
    d.ratVolume (perm e S) t = d.ratVolume S (t.submatrix id e) := by
  rw [← d.ratVolume_perm e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def lastApart (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev tower (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := HarderNarasimhan.directSumSub fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem ratVolume_tower_zero (hU : A.Word (U 0)) (hr : r 0 ≠ 0) :
    d.ratVolume (tower U 0) (row r 0) = FiniteLengthSystem.lg (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : tower U 0 = perm (Equiv.ofUnique Unit (Fin 1)) (U 0) := ext_mem fun y => by
    rw [mem_tensorDirectSum₂, mem_perm, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, ratVolume_perm_row d _ hU, e₂, d.ratVolume_smul hU _ hr, d.ratVolume_one hU, PP.Sub.map_one, zero_add]

theorem ratVolume_tower_succ_le (hU : ∀ i, A.Word (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.ratVolume (tower U (n + 1)) (row r (n + 1)) ≤ d.ratVolume (tower U n) (row r n) +
      FiniteLengthSystem.lg (U (n + 1)) * Real.log |(x : ℝ)| + 4 * mg (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.Word (tower U n) := word_tensorDirectSum fun _ => hU _
  have e₁ : tower U (n + 1) = perm (lastApart (n + 1)) (subDirectSum (tower U n) (U (n + 1))) := ext_mem fun y => by
    rw [mem_tensorDirectSum₂, mem_perm, mem_oplus, mem_tensorDirectSum₂, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (lastApart (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, lastApart, g, mul_apply, hr]
  have hg : NormLe g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ tower U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_tensorDirectSum₂.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => act A.M.W g u j) = u := by ext; simp [act_apply, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => act A.M.W g u j) = 0 := by ext; simp [act_apply, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := add_raise d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← ratVolume_perm_row d _ (word_osum_of_word hT (hU _)), ← e₁] at this

theorem ratVolume_tower_le (hU : ∀ i, A.Word (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.ratVolume (tower U n) (row r n) ≤ FiniteLengthSystem.lg (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, FiniteLengthSystem.lg (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * mg (2 * n + 1)) := by
  induction n with
  | zero => simp [ratVolume_tower_zero d (hU 0) hr₀]
  | succ n ih =>
    have step := ratVolume_tower_succ_le d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (margin_mono₂ (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem sum_length_step₂ {z : A.M.F} {R : ℕ} (hz : HarderNarasimhan.IsIntegerLabel z R) :
    ∑ i ∈ Finset.range (2 * R), FiniteLengthSystem.lg (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.mean := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have layer := Fil.inner_eq_layerCake_integral R.cast_nonneg hz.2.1 high (Fil.const 1)
  have pieces := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => ip (Fil.ind (z.step a)) (Fil.const 1))
    fun k _ => Fil.intervalIntegrable_inner_ind_step _ _ _ _
  have piece : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), ip (Fil.ind (z.step a)) (Fil.const 1) =
      FiniteLengthSystem.lg (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => FiniteLengthSystem.lg (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [coneInner_comm _ (Fil.const 1), Fil.inner_const_left, Fil.mean_ind, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, FiniteLengthSystem.val_eq_length]
  have mass : mass (A.M.Sub Unit) = 1 := A.mass
  simp only [piece] at pieces
  rw [coneInner_comm, Fil.inner_const_left, Fil.mean_const, mass] at layer
  rw [pieces, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem margin_le (R : ℕ) : (2 * R : ℕ) * (4 * mg (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : mg (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [mg, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem ratVolume_towerRow_le_explicit {z : A.M.F} {R : ℕ} (hfin : A.Fin' z) (hz : HarderNarasimhan.IsIntegerLabel z R) (hx : 1 ≤ |x|) :
    d.ratVolume (towerSub z R) (towerRow x R) ≤ z.mean * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := ratVolume_tower_le d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : FiniteLengthSystem.lg (⊤ : A.M.Sub Unit) = 1 := A.mass
  have margin := margin_le R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, sum_length_step₂ hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.ratVolume (towerSub z R) (towerRow x R) ≤ _ at this
  linarith

theorem map_towerSub {z : A.M.F} {R : ℕ} (hz : HarderNarasimhan.IsIntegerLabel z R) (hx : x ≠ 0) :
    ((towerSub z R).map (towerRow x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), mem_tensorDirectSum₂.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact mem_top _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [act_apply, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [towerRow, smul_smul, hx]

end VolMon
end AbcFoundations
