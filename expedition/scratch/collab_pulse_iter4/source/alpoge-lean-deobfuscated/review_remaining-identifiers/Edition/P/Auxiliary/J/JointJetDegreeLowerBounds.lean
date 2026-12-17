/- Reading edition
Combines local defect estimates at primes with archimedean coefficient bounds to prove
lower bounds on adjusted degree of joint jet submodules in terms of local heights and
quadratic logarithmic error.
-/

module
public import P.Auxiliary.M.MatrixGraphSubobjectDegree
public import P.Auxiliary.I.IntegralLatticeJetMatrices

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SupportReduction
open ArithmeticModel LocalModels SubmoduleModel.Sub

theorem tower_error_le {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    comapLogCost e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  unfold comapLogCost sizeLogCost
  rw [Real.log_pow]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLeHReal : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRLeMReal : (R : ℝ) ≤ m := by exact_mod_cast hR
  have hPredELeThreeM : ((e - 1 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show e - 1 ≤ 3 * m by omega)
  set n := e + 2 * (2 * R)
  have hn : (n : ℝ) ≤ 7 * m := by exact_mod_cast (show n ≤ 7 * m by omega)
  set L := Real.log (2 * H * m)
  have h0 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have hLogTwoHLeL : Real.log (2 * (H : ℝ)) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have h4 : Real.log (2 * n) ≤ 4 * L := by
    rw [show 4 * L = Real.log ((2 * H * m) ^ 4) by rw [Real.log_pow]; norm_num; rfl]
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; exact Real.log_nonneg
        (one_le_pow₀ (by nlinarith))
    apply Real.log_le_log (by positivity)
    nlinarith [le_self_pow₀ hm' (show 4 ≠ 0 by norm_num),
      pow_le_pow_left₀ (by positivity) (show 2 * (m : ℝ) ≤ 2 * H * m by nlinarith) 4]
  have h1 := mul_le_mul (by linarith : 2 * (R : ℝ) ≤ 2 * m) (mul_le_mul hPredELeThreeM hLogTwoHLeL h0 (by positivity))
    (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 4 * L))
  have h5 : (m : ℝ) * L ≤ m ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) (h0.trans hLogTwoHLeL)
  push_cast at h1 ⊢
  nlinarith

variable {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k)

abbrev jointJetDomain (e : ℕ) : A.M.Sub (Fin e ⊕ JetIndex E.R) := blockSum2 ⊤ (lam E.z E.R)
abbrev jointJetMatrix (e : ℕ) : Matrix (JetIndex E.R) (Fin e ⊕ JetIndex E.R) ℤ := binomialRowFactor (co E.mappedLift E.R e)

theorem eq_comap (e : ℕ) : E.sectionSubmodule e = (lam E.z E.R).comap2 (intMatrixCast ℚ (co E.mappedLift E.R e)) :=
    sections_eq_iInf_branchSpace E.toData2 E.cast E.one e

theorem reduced_sections_eq_joint_jet_comap {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.IsReduction P E') (e : ℕ) :
    E'.sectionSubmodule e = (A.red P (lam E.z E.R)).comap2 (intMatrixCast _ (co E.mappedLift E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [sections_eq_iInf_branchSpace E' hg E.one e, reduce_lam, show E'.z = _ from funext hz, hR]

theorem red_sections_le {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.IsReduction P E') (e : ℕ) :
    A.red P (E.sectionSubmodule e) ≤ E'.sectionSubmodule e := by
  have key := red_inf_comap_le P (co E.mappedLift E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← eq_comap] at key
  exact (reduced_sections_eq_joint_jet_comap E h e).symm ▸ key.trans inf_le_right

variable (d : DegreeTheory A)

include d in
theorem dim_sections_jump_le_localDefect {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.IsReduction P E') (e : ℕ) :
    FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) ≤ A.localDefect P (jointJetMatrix E e) (jointJetDomain E e) := by
  rw [reduced_sections_eq_joint_jet_comap E h, eq_comap]
  exact dim_comap_red_sub_le_localDefect _ d (generated_lam E) P

theorem adjustedDegree_sections_lower_bound (ν : LocalPointData A) {e m : ℕ} (hR : 1 ≤ E.degree2) (he : e ≤ 3 * m) (hm : E.degree2 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.adjustedD ν (E.z v) - d.adjustedDegree2 ν (mapIntMatrix (jointJetMatrix E e) (jointJetDomain E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ
        (jointJetMatrix E e) (jointJetDomain E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.adjustedDegree2 ν (E.sectionSubmodule e) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast one_le_height_of_totalRadius_pos E hR
  have key := adjustedDegree_comap_ge (co E.mappedLift E.R e) d ν (generated_lam E)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * E.H)) (co_entries_bounded E e) s hs
  rw [adjustedDegree_lam, ← eq_comap, Fintype.card_fin, card_jetIndex] at key
  have := tower_error_le (R := ∑ v, E.R v) (H := E.H) he hm (hR.trans hm) (by exact_mod_cast hH)
  dsimp only [jointJetMatrix, jointJetDomain]
  linarith

theorem adjustedDegree_sections_large_degree (ν : LocalPointData A) {e : ℕ} (he : 2 * E.degree2 ≤ e) :
    ∑ v, -d.adjustedD ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.adjustedDegree2 ν (E.sectionSubmodule e) := by
  rcases Nat.eq_zero_or_pos E.degree2 with h0 | hR
  ·
    have hLamEqTop : lam E.z E.R = ⊤ := by
      have : IsEmpty (JetIndex E.R) := ⟨fun ⟨v, j⟩ => by
        have := j.isLt; have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v); omega⟩
      exact (congrArg LocalModels.productSub (funext isEmptyElim : _ = fun _ => ⊤)).trans LocalModels.sigmaTensor_top
    have hs := adjustedDegree_lam E d ν
    rw [hLamEqTop, d.adjustedDegree_top] at hs
    rw [eq_comap, hLamEqTop, SubmoduleModel.Sub.comap_top2, d.adjustedDegree_top, ← hs]
    have := Real.log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    nlinarith [sq_nonneg (e : ℝ)]
  have hCommutantTop : mapIntMatrix (jointJetMatrix E e) (jointJetDomain E e) = ⊤ := by
    change SubmoduleModel.Sub.map (intMatrixCast ℚ (binomialRowFactor _)) _ = ⊤
    rw [cast_graph_matrix]
    exact map_graph_matrix_eq_top _ _ (map_co_top_eq_top E.toData2 E.cast E.one he)
  have key := adjustedDegree_sections_lower_bound E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
  rw [hCommutantTop, d.adjustedDegree_top, Finset.sum_empty] at key
  linarith

theorem degree_sections_lower_with_defects (hR : 1 ≤ E.degree2) {e : ℕ} (he : e ≤ 2 * E.degree2 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.localDefect P (jointJetMatrix E e) (jointJetDomain E e) * Real.log P -
      90 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ d.deg (E.sectionSubmodule e) := by
  have key := adjustedDegree_sections_lower_bound E d (LocalPointData.triv A) (e := e) (m := E.degree2) hR (by omega) le_rfl s
    (Finset.disjoint_empty_right s)
  simp only [d.adjustedDegree_triv, d.adjustedD_triv, mul_comm (Real.log _) (A.localDefect _ _ _)] at key
  have hCommutantTop : d.deg (mapIntMatrix (jointJetMatrix E e) (jointJetDomain E e)) ≤ 0 :=
    d.nonpos _ (generated_map _ (generated_direct_sum generated_top (generated_lam E)))
  linarith

end SupportReduction
end AuxiliaryTheory
