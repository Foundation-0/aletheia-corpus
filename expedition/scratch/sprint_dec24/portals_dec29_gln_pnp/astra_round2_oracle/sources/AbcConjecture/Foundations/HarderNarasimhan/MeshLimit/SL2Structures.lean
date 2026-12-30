module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Contact
public import AbcConjecture.Foundations.JetTheory.GradedStructure.SL2Action
public import AbcConjecture.Foundations.JetTheory.GradedStructure.FiberFormula

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeshLimit
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section Nodes
omit [CharP K p] [IsAlgClosed K]
theorem rat_zero : rat (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem rat_one : rat (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem rat_infty : rat (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def nodes : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_nodes : (nodes p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold nodes; congr⟩

open Classical in
theorem map_nodes : (nodes p).map (rat (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [nodes, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    rat_zero, rat_one, rat_infty, eq_comm]
end Nodes

theorem exists_flags {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (ha : Atomless p L) (j : ℕ) :
    ∃ S : SL2Structure M, (∀ y, KeptByThreeGradings L y → ∀ a, S.Stable (y.step a)) ∧
      (∀ i : ℤ, S.toIntGrading.ge i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toIntGrading.ge i).mapEnd (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toIntGrading.lt i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have o₀ : Fil.Opp (L (0 : K)) (L OnePoint.infty) :=
    rat_zero (K := K) p ▸ hL.opp (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : Fil.Opp (L (1 : K)) (L OnePoint.infty) :=
    rat_one (K := K) p ▸ hL.opp (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : Fil.Opp (L (1 : K)) (L (0 : K)) :=
    rat_one (K := K) p ▸ rat_zero (K := K) p ▸ hL.opp (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).law {a} = 0 := rat_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).law {a} = 0 := rat_one (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, stab⟩ := exists_intGrading_mesh o₀ (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.ge (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → Lat M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := contact_of_contact G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.contact p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, stable⟩ := exists_preSL2Structure G P anti (fun i => lt i ▸ o₁.isCompl (a₁ _))
    (fun i => ge' i ▸ o₂.isCompl (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.exists_slStr
  refine ⟨S, fun y hy a => stable _ (stab _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.keepsSub_iff _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.keepsSub_iff _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_flag_le {L : Type*} [RkLat L] {x w : Fil L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(mass L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [Fil.smul_step (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine Fil.dist_le_of_le (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, Fil.addConst_step]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [Fil.addConst_step, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem stable_zero (S : PreSL2Structure M) (a : ℝ) : S.Stable ((0 : FiberFiltration M).step a) := by
  rw [Fil.zero_step]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (PP.Sub.mapEnd_bot _).le, fun _ => ⟨(PP.Sub.mapEnd_bot _).le, (PP.Sub.mapEnd_bot _).le⟩⟩

theorem hInf_wHat (S : SL2Structure M) (s : OnePoint (ZMod p)) :
    hInf p ((nodes p).map (rat p)) S.wh (rat p s) = S.wh (rat p s) := by
  obtain ⟨gap, line⟩ := deltaStar_small_weight (nodes p) 1 (by norm_num [card_nodes]) le_rfl
  have one : deltaStar (nodes p) 1 = 1 := NNReal.eq (by rw [gap, card_nodes]; norm_num)
  have := S.hInf_eq p (nodes p) (fun _ => 0) (fun _ _ => stable_zero _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show deltaStarWeighted _ _ = 1 from one, show weightStarMap _ _ = id from line (one_pos.trans_eq one.symm), hInf_zero] at this
  simpa using this

theorem hInf_smul_wHat (S : SL2Structure M) (j : ℕ) (s : OnePoint (ZMod p)) :
    hInf p ((nodes p).map (rat p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.wh v) (rat p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.wh (rat p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := hInf_smul p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.wh v) (rat p s) (nodes p) j
  simp only [(root_rat p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← hInf_wHat p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem exists_slStr {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (ha : Atomless p L) (j : ℕ) :
    ∃ S : SL2Structure M, (∀ y, KeptByThreeGradings L y → ∀ a, S.Stable (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.wh (rat p s)) (L (rat p s)) ≤ 3 / 2 * √M.mass / p ^ j := by
  obtain ⟨S, stable, f₀, f₁, f₂⟩ := exists_flags p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have near : ∀ v ∈ (nodes p).map (rat (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.wh v) (L v) ≤ 1 / 2 * √M.mass / p ^ j := fun v hv => by
    refine (dist_flag_le pos fun a => ?_).trans_eq (by simp [FiniteLengthSystem.mass_eq])
    simp only [map_nodes, Finset.mem_insert, Finset.mem_singleton] at hv
    push_cast
    rcases hv with rfl | rfl | rfl
    · rw [S.flagAt_zero, IntGrading.w_step, f₀]
    · rw [S.flagAt_one_step, f₁]
    · rw [S.wh_infty_eq_toIntGrading, IntGrading.w'_step, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, stable, fun s => ?_⟩
  rw [← hInf_smul_wHat, ← hL.unstable₂ s, ← map_nodes p]
  refine (hInf_lip p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ near).trans_eq ?_)
  rw [Finset.card_map, card_nodes, nsmul_eq_mul]
  push_cast
  ring
end AbcFoundations.JetTheory.MeshLimit
