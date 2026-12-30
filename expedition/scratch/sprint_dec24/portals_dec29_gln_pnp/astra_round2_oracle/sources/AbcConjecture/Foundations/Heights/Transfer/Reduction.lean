module

public import AbcConjecture.Foundations.Heights.Transfer.Height
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
abbrev ResidueFiltrationFamily := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def Near (w w' : S.ResidueFiltrationFamily) : Prop := (fun p => dist (w p) (w' p)) =o[R.mostP] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.ResidueFiltrationFamily}

private theorem tendsto_lam_mostPrimes_atTop : Tendsto (fun p => (S.lam p.1 : ℝ)) R.mostP atTop := (TameOperations.lam_top S).comp R.tendsto_fst_mostPrimes
private theorem const_isLittleO (c : ℝ) : (fun _ => c) =o[R.mostP] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendsto_lam_mostPrimes_atTop))
private theorem near_of_le {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.mostP] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.mostP, dist (w p) (w' p) ≤ e p) : S.Near w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendsto_of_close {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.mostP] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.mostP (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.mostP (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem Near.symm (h : S.Near w w') : S.Near w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem Near.trans (h : S.Near w w') (h' : S.Near w' w'') : S.Near w w'' :=
  near_of_le (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem near_of_eventuallyEq (h : ∀ᶠ p in R.mostP, w p = w' p) : S.Near w w' :=
  near_of_le (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem red_rep {y} (h : S.Rep y x.1) : S.Red x fun p => S.A.reduceFiltration p.2 (y p.1) :=
  ⟨y, h, near_of_eventuallyEq (.of_forall fun _ => rfl)⟩
private theorem Red.near_rep {y} (h : S.Red x w) (hy : S.Rep y x.1) : S.Near (fun p => S.A.reduceFiltration p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := TameOperations.isLittleO_lam S (dist_self x.1 ▸ Rep.tendsto_dist hy hy')
  refine Near.trans (near_of_le (close.comp_tendsto R.tendsto_fst_mostPrimes) (.of_forall fun p => ?_)) e
  simpa using (Arith.lipschitz_reduceFil p.2).dist_le_mul (y p.1) (y' p.1)
theorem Red.near (h : S.Red x w) (h' : S.Red x w') : S.Near w w' :=
  (h.near_rep (S.rep_rep x)).symm.trans (h'.near_rep (S.rep_rep x))
theorem Red.congr (h : S.Red x w) (e : S.Near w w') : S.Red x w' :=
  h.imp fun _ hy => ⟨hy.1, Near.trans hy.2 e⟩

private theorem sum_col_le {y y' : S.A.M.F} {ρ : ℕ} (fy : S.A.Fin' y) (fy' : S.A.Fin' y') (hy : HarderNarasimhan.IsIntegerLabel y ρ)
    (hy' : HarderNarasimhan.IsIntegerLabel y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.col P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have mesh := mesh_iff_intLab.2 hy
  have mesh' := mesh_iff_intLab.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one fy fy' mesh mesh'
  have part := (S.d.summable_col one_pos fy fy' mesh mesh').sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (Arith.col_nonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have margin := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [Degree.colInf, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.D_nonneg (fy.box fy')]
theorem col_small {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (y i) ∧ S.A.Fin' (y' i) ∧ HarderNarasimhan.IsIntegerLabel (y i) (ρ i) ∧ HarderNarasimhan.IsIntegerLabel (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.mostP, S.A.col p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFiltration p.2 (y p.1 ⊞₂ y' p.1)) (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (y' p.1)) ≤ 1 := by
  have top := R.hJ.mono_left R.hU
  have small := R.mostPrimes_le_of_sum_le (fun i P => S.A.col P (y i) (y' i))
    (.of_forall fun i P => Arith.col_nonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨fy, fy', hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := sum_col_le fy fy' hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendsto_fst_mostPrimes.eventually h, R.tendsto_fst_mostPrimes.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨fy, fy', hy, hy', _, range, _⟩ big
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.red_box one_pos fy fy' (mesh_iff_intLab.2 hy) (mesh_iff_intLab.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact Arith.col_nonneg _ _ _
    _ = 1 := by field_simp

private theorem le_J {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hJ.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, TameOperations.one_le_J R] with i hi big one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right big pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem Adm.height_le {y} (h : S.Adm y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, le_J (TameOperations.lam_isBigO_range S), le_J ((TameOperations.lam_isBigO_range S).const_mul_left C),
    TameOperations.one_le_J R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem Adm.exists_range {y y'} (h : S.Adm y) (h' : S.Adm y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (y i) ∧ S.A.Fin' (y' i) ∧ HarderNarasimhan.IsIntegerLabel (y i) (ρ i) ∧ HarderNarasimhan.IsIntegerLabel (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hρ'⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [le_J ((hρ.add hρ').add (TameOperations.const_isBigO_range R 1)), h.height_le, h'.height_le] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem Red.box (h : S.Red x w) (h' : S.Red z w') : S.Red (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := Adm.exists_range hy.1 hy'.1
  refine ⟨_, (Rep.box hy hy').1, near_of_le ((const_isLittleO 1).add (e.add e')) ?_⟩
  exact (col_small hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (dist_box _ _ _ _))
theorem Red.smul (h : S.Red x w) (t : ℝ≥0) : S.Red (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := Rep.smul hy t
  refine ⟨y', hy', near_of_le ((const_isLittleO 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (Arith.lipschitz_reduceFil p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, Arith.reduceFil_smul] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (HCone.dist_smul t _ _).le)
theorem Red.mv (h : S.Red x w) (g : GroupSeq) : S.Red (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (Rep.mv hy g).1, e.congr_left fun p => ?_⟩
  rw [LeveledPartitionPartyModel.smul_def, Arith.reduceFil_move]
  exact (((S.A.res p.2).isometry_mv (g p.1)).dist_eq _ _).symm
theorem red_zero : S.Red 0 fun _ => 0 :=
  (red_rep (x := 0) rep_zero).congr (near_of_eventuallyEq (.of_forall fun p =>
    nrm_eq_zero.1 ((Arith.norm_reduceFil p.2 0).trans nrm_zero)))

private theorem Rep.tendsto_inner_reduction {y y'} (h : S.Rep y x.1) (h' : S.Rep y' z.1) : Tendsto (fun p =>
    HCone.ip (S.A.reduceFiltration p.2 (y p.1)) (S.A.reduceFiltration p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.mostP (𝓝 (ip x z)) := by
  obtain ⟨ρ, hρ⟩ := Adm.exists_range h.1 h'.1
  have low := (Rep.tendsto_inner_rep_div h h').comp R.tendsto_fst_mostPrimes
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendsto_lam_mostPrimes_atTop (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (Arith.inner_le_inner_reduceFil p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [col_small hρ, R.tendsto_fst_mostPrimes.eventually hρ, R.tendsto_fst_mostPrimes.eventually (TameOperations.one_le_J R)]
    with p hp ⟨fy, fy', hy, hy', _, range, _⟩ one
  have gp := (S.d.red_box one_pos fy fy' (mesh_iff_intLab.2 hy) (mesh_iff_intLab.2 hy') p.2).2
  have small : ρ p.1 * S.A.col p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (Arith.col_nonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem Rep.tendsto_nrm_red {y} (h : S.Rep y x.1) :
    Tendsto (fun p => HCone.nrm (S.A.reduceFiltration p.2 (y p.1)) / S.lam p.1) R.mostP (𝓝 (nrm x)) :=
  ((Rep.tendsto_nrm h).1.comp R.tendsto_fst_mostPrimes).congr fun p => by rw [Arith.norm_reduceFil]; rfl
private theorem Rep.tendsto_dist_red {y y'} (h : S.Rep y x.1) (h' : S.Rep y' z.1) : Tendsto (fun p =>
    dist (S.A.reduceFiltration p.2 (y p.1)) (S.A.reduceFiltration p.2 (y' p.1)) / S.lam p.1) R.mostP (𝓝 (dist x z)) := by
  have sq := (((h.tendsto_nrm_red.pow 2).add (h'.tendsto_nrm_red.pow 2)).sub
    ((h.tendsto_inner_reduction h').const_mul 2)).sqrt
  rw [BoxCone.nrm_sq, BoxCone.nrm_sq, ← BoxCone.dist_sq, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), dist_sq_eq]
  congr 1
  ring

theorem Red.tendsto_dist (h : S.Red x w) (h' : S.Red z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.mostP (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendsto_of_close (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (Rep.tendsto_dist_red hy hy')
theorem Red.tendsto_nrm (h : S.Red x w) : Tendsto (fun p => HCone.nrm (w p) / S.lam p.1) R.mostP (𝓝 (nrm x)) :=
  h.tendsto_dist red_zero
theorem Red.tendsto_inner_of_reduces (h : S.Red x w) (h' : S.Red z w') :
    Tendsto (fun p => HCone.ip (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.mostP (𝓝 (ip x z)) := by
  rw [BoxCone.cone_inner_eq_polarization]
  refine ((((h.tendsto_nrm.pow 2).add (h'.tendsto_nrm.pow 2)).sub ((h.tendsto_dist h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [HCone.ip]
  ring
theorem Red.unique (h : S.Red x w) (h' : S.Red z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendsto_dist h') (by simp))
end Setup

end AbcFoundations.Heights
