import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone Hadamard

namespace MergeBound
variable {A : Host} {q : Nat.Primes}
theorem merge_step (midpoint : Midpoint) {c : ℝ} (tw : TwistLaws A c) {U T : A.M.F} {h : GG} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.Fin' U) (lab : HarderNarasimhan.IsIntegerLabel U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * nrm U.ctr ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.col q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.col q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.pl q).b T ((A.pl q).nu (μ • U)) - ε * B - 2 * θ * B * nrm T.ctr ≤
      (A.pl q).b T ((A.pl q).nu ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have N0 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * nrm U.ctr := mul_nonneg μ.2 (nrm_nonneg _)
  have B0 : 0 ≤ B := s0.trans hB
  have moved : ∀ y z : A.M.F, (A.pl q).nu (h • y) = h • (A.pl q).nu y ∧
      (A.pl q).b (h • z) (h • (A.pl q).nu y) = (A.pl q).b z ((A.pl q).nu y) := fun y z => A.nu_smul q h y z _
  have norm : nrm (h • U).ctr = nrm U.ctr := by
    rw [← (A.pl q).dist_nu_o, ← (A.pl q).dist_nu_o, (moved U U).1, ← _root_.dist_smul h ((A.pl q).nu U),
      (A.vol_smul q h Chain.o).2]
  have cross : ∀ w Θ : A.M.F, A.Fin' w → A.Fin' Θ → HarderNarasimhan.IsIntegerLabel w R → HarderNarasimhan.IsIntegerLabel Θ R → nrm Θ.ctr = nrm U.ctr →
      A.B.col q ((N : ℝ≥0) • w) Θ ≤ η → A.B.crossDefect q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (tw.cross q w Θ R N μ f f' l l' N0).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.pl q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.mv h) lab (TameOperations.intLab_mv lab h) norm c₁)
    (cross (h • U) U (fin.mv h) fin (TameOperations.intLab_mv lab h) lab rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + nrm (μ • U).ctr * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Fil.centering_smul, nrm_smul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toLeveledPartitionPartyModel.mv_smul h μ U).symm
  have lip := (abs_le.1 (((A.pl q).nu_ray_laws T (h • T)).2.2.2.2 ((A.pl q).nu (μ • h • U)) Chain.o
    ((A.pl q).nu_ray_laws _ T).2.1 (A.pl q).vol_o)).1
  rw [(A.pl q).b_o, (A.pl q).b_o, (A.pl q).dist_nu_o, Fil.centering_smul, nrm_smul, norm] at lip
  have same : (A.pl q).b (h • T) ((A.pl q).nu (μ • h • U)) = (A.pl q).b T ((A.pl q).nu (μ • U)) := by
    rw [swap, (moved (μ • U) T).1, (moved (μ • U) T).2]
  have prod := mul_le_mul ((Fil.dist_centered_le₂ (L := A.M.Sub Unit) A.mass T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) B0
  have := mul_le_mul_of_nonneg_left err (nrm_nonneg T.ctr)
  rw [mul_smul, smul_box μ]
  linarith
end MergeBound

theorem mergeBoundOf : MergeBoundOf := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, cop⟩ := R.copies
  have all := (gram K dep τ hN hS).all
  have g0 : 0 ≤ gd K.S (a0 K dep τ) 0 := Real.sqrt_nonneg _
  generalize gd K.S (a0 K dep τ) 0 = g at cop all g0
  have Q0 := hN.Q_pos
  have lam0 := hN.lam_pos
  have er0 := hN.geomScale_pos 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.L_pos
    rw [← hN.pow_mul_L]
    ring
  have her : 100 * K.er 60 ≤ K.lam := (hN.hundred_mul_geomScale_le (by norm_num)).trans_eq Ctx.Nums.geomScale_zero
  have lamQ : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left lam0.le (hN.one_le_pow 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * nrm (R.U l).ctr ≤ m * (g / √2 ^ l + 2 * K.er 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (cop l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have θ0 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.er 29) ^ 2 := by
      rw [hB, hθ, Ctx.Nums.geomScale_eq_div_pow]
      field_simp
    have h₃ : 100 ≤ K.er 29 := le_trans (by linarith [hN.one_le_geomScale (i := 30) (by norm_num)])
      (hN.hundred_mul_geomScale_le (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.eta_le_one K.S.η_pos.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.pl q).b T (R.pt q m) - l * (ε * B + 2 * θ * B * nrm T.ctr) ≤
      (A.pl q).b T ((A.pl q).nu ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, Ref.pt]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * nrm (R.U l).ctr ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g0 (root l).1]
      have step := MergeBound.merge_step midpoint K.S.laws.twist (cop l lt.le).1.1 (cop l lt.le).1.2.1 θ0
        (hθ ▸ (div_le_one (hN.pow_pos' 25)).2 (hN.one_le_pow 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.pl q).abs_b_le T ((A.pl q).nu ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.pl q).dist_nu_o, Fil.centering_smul, nrm_smul] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.er 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have T0 := nrm_nonneg T.ctr
  have j0 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have B0 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.pl q).b T (R.pt q m) ≤ m * ((K.lam + 2 * K.er 2) * nrm T.ctr + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) T0
    have h₂ := mul_le_mul_of_nonneg_right j0 (show 0 ≤ ε * B + 2 * θ * B * nrm T.ctr by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * nrm T.ctr) =
        m * (2 * K.er 2 * nrm T.ctr + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, Ctx.Nums.geomScale_eq_div_pow]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have ml : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.zs.1]
  have er2 := hN.geomScale_pos 2
  have fst : K.L * (K.lam + 2 * K.er 2) ≤ K.er 11 * K.J := by
    have h₁ : K.L * K.lam = K.er 13 * K.J := by rw [← Ctx.Nums.geomScale_zero, Ctx.Nums.L_mul_geomScale]
    have h₂ : K.L * K.er 2 = K.er 15 * K.J := Ctx.Nums.L_mul_geomScale 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.hundred_mul_geomScale_le (i := 11) (j := 13) (by norm_num)) hN.J_pos.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.hundred_mul_geomScale_le (i := 11) (j := 15) (by norm_num)) hN.J_pos.le
    have h₅ := mul_pos (hN.geomScale_pos 11) hN.J_pos
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.er 2) * nrm T.ctr + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.er 2) * nrm T.ctr + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right ml (by positivity)
    _ = K.L * (K.lam + 2 * K.er 2) * nrm T.ctr + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.pow_mul_L]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst T0) le_rfl

end AbcNumberFields.DegreeFree.Layer.Bounded
