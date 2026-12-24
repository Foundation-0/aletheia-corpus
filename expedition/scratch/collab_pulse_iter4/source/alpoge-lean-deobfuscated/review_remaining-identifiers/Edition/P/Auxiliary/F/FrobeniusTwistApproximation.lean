/- Reading edition
Relates approximation predicates and normalized evaluations under homomorphisms, GL2
coordinate changes twisted by inverse Frobenius powers, and Frobenius pullback, then
derives comparison and uniqueness principles for approximable families.
-/

module
public import P.Auxiliary.L.LipschitzLocalPairingOnFamilies

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace Averaging
open ValuedLattice
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M N : FiniteRankModel.{0} K}

section Hom
variable (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
include hφ

theorem hom_at (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.generic_fiber_hom φ hφ _

theorem approx_hom {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε) :
    ControlledApprox Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.hom_growth_and_degree φ hφ).2.1.2 h.1, fun s => ?_⟩
  rw [hom_at φ hφ]
  exact (valDist_map_le (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

theorem hom_frobeniusLocalPairing (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).normalizedEvalAt Λ f s (FiniteRankModel.mapFiltration φ hφ z) = 𝔟.normalizedEvalAt Λ f s z := by
  have e : Λ.Q f • FiniteRankModel.mapFiltration φ hφ z = FiniteRankModel.mapFiltration φ hφ (Λ.Q f • z) := (Filtration2.map_smul2 _ _ _ _ _).symm
  simp only [SaturatedFamily.normalizedEvalAt, e]
  rw [SaturatedFamily.local_pairing_hom (by rw [det_chartMatrix]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section GeneralLinear
variable [DecidableEq K]

theorem onePoint_map_smul (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s :=
  OnePoint.map_smul ψ γ s

def frobeniusRootMatrix (Λ : FrobeniusData K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem frobenius_root_eq_map_inv_pow (f : ℕ) (s : OnePoint K) :
    Λ.onePointInverseIterate f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [FrobeniusData.onePointInverseIterate, RingHom.coe_pow]; rfl

theorem frobeniusRoot_smul (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.onePointInverseIterate f (γ • s) = frobeniusRootMatrix Λ f γ • Λ.onePointInverseIterate f s := by
  rw [frobenius_root_eq_map_inv_pow, frobenius_root_eq_map_inv_pow]
  exact OnePoint.map_smul _ γ s

theorem changeCoordinates_at (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) :
    (𝔟.changeCoordinates (frobeniusRootMatrix Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := exists_smul_pointToModel_action (frobeniusRootMatrix Λ f γ) (Λ.onePointInverseIterate f s)
  simp only [SaturatedFamily.at]
  rw [SaturatedFamily.generic_fiber_change_coordinates, e, SaturatedFamily.eval_smul_of_ne_zero _ _ hc, frobeniusRoot_smul]

theorem approx_changeCoordinates (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ}
    (h : ControlledApprox Λ x f 𝔟 ε) : ControlledApprox Λ (fun s => x (γ • s)) f (𝔟.changeCoordinates (frobeniusRootMatrix Λ f γ)) ε :=
  ⟨(𝔟.change_coordinates_growth_and_degree _).2.1.2 h.1, fun s => by rw [changeCoordinates_at]; exact h.2 _⟩

omit [DecidableEq K] in
theorem exists_smul_chartRow_of_dot_eq_zero {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (point2 s).1 + r 1 * (point2 s).2 = 0) :
    ∃ a : K, r = a • chartMatrix s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i => ?_⟩
    simp [point2] at h
    fin_cases i <;> simp [chartMatrix, h]
  · refine ⟨r 0, funext fun i => ?_⟩
    simp [point2] at h
    fin_cases i <;> simp [chartMatrix]
    linear_combination h

theorem localPairing_changeCoordinates (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (s : OnePoint K) (z : M.F) :
    (𝔟.changeCoordinates γ).localPairing (chartMatrix s) z = 𝔟.localPairing (chartMatrix (γ • s)) z := by
  obtain ⟨c, -, e⟩ := exists_smul_pointToModel_action γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (chart_first_coord_eq_zero_iff (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (chartMatrix t).det ≠ 0 := fun t => by simp [det_chartMatrix]
  obtain ⟨a, ha⟩ := exists_smul_chartRow_of_dot_eq_zero (r := (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination chartMatrix (γ • s) 0 0 * e.1 + chartMatrix (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, det_chartMatrix, one_mul]; exact γ.det_ne_zero
  rw [← SaturatedFamily.localPairing_eq_of_first_row_smul (hn s) _ hd ha, SaturatedFamily.local_pairing_change_coordinates (hn _)]

theorem frobeniusPairing_changeCoordinates (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.changeCoordinates (frobeniusRootMatrix Λ f γ)).normalizedEvalAt Λ f s z = 𝔟.normalizedEvalAt Λ f (γ • s) z := by
  simp only [SaturatedFamily.normalizedEvalAt]
  rw [localPairing_changeCoordinates, frobeniusRoot_smul]
end GeneralLinear

theorem pull_at (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [SaturatedFamily.at]
  rw [SaturatedFamily.up_add_eq_up_comp _ _ _ (pointToModel_ne_zero _), ← FrobeniusData.pointToModel_up_one, FrobeniusData.down_up_comm]

theorem at_succ (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.onePointInverseIterate 1 s) := by
  rcases s with _ | a <;> rfl

theorem approx_pull {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε) :
    ControlledApprox Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_degree_eq Λ).2.1.2 h.1, fun s => by rw [pull_at]; exact h.2 _⟩

theorem approx_succ {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε) :
    ControlledApprox Λ (fun s => x (Λ.onePointInverseIterate 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => by rw [at_succ]; exact h.2 _⟩

theorem pull_frobeniusPairing_smul (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalizedEvalAt Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.normalizedEvalAt Λ f (Λ.up 1 s) z := by
  simp only [SaturatedFamily.normalizedEvalAt]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, SaturatedFamily.local_pairing_frobenius_scaling, ← FrobeniusData.down_up_comm, mul_div_assoc]

theorem q_mul_div_Q_succ (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [FrobeniusData.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

theorem mul_degree_le_of_approx {x : ApproximableFamily Λ M} {y : ApproximableFamily Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, ControlledApprox Λ x.1 f 𝔟 ε → ∃ g 𝔠, ControlledApprox Λ y.1 g 𝔠 ε ∧ a * (𝔠.degree4 / Λ.Q g) ≤ b * (𝔟.degree4 / Λ.Q f)) :
    a * y.degree4 ≤ b * x.degree4 := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold ApproximableFamily.degree4
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε ?_
  simp only [ENNReal.mul_iInf_of_ne hb' (ENNReal.natCast_ne_top b)]
  refine le_iInf fun f => le_iInf fun 𝔟 => le_iInf fun hx => ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

theorem degree_le2 {x : ApproximableFamily Λ M} {y : ApproximableFamily Λ N}
    (h : ∀ ε f 𝔟, ControlledApprox Λ x.1 f 𝔟 ε → ∃ 𝔠, ControlledApprox Λ y.1 f 𝔠 ε ∧ 𝔠.degree4 ≤ 𝔟.degree4) : y.degree4 ≤ x.degree4 := by
  simpa using mul_degree_le_of_approx (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx =>
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

theorem le_of_le_on_generators {c c' : ApproximableFamily Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(dist2 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(dist2 x y))
    (h : ∀ f 𝔟 h, c (ApproximableFamily.gen Λ f 𝔟 h) ≤ c' (ApproximableFamily.gen Λ f 𝔟 h)) (x : ApproximableFamily Λ M) : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := ApproximableFamily.exists_gen_approx_pair x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (ApproximableFamily.gen Λ f 𝔞 ha) x
  rw [valDist_comm] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (ApproximableFamily.gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

theorem localPairing_map_of_generators {F : ApproximableFamily Λ M → ApproximableFamily Λ N} (hF : Monotone F) (hWitness : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, ApproximableFamily.localPairing s' z' (F (ApproximableFamily.gen Λ f 𝔟 h)) = k * 𝔟.normalizedEvalAt Λ f s z) (x : ApproximableFamily Λ M) :
    ApproximableFamily.localPairing s' z' (F x) = k * ApproximableFamily.localPairing s z x := by
  have l₁ : ∀ x y, ApproximableFamily.localPairing s' z' (F x) - ApproximableFamily.localPairing s' z' (F y) ≤ norm2 z' * √(dist2 x y) := fun x y =>
    (ApproximableFamily.extension_sub_le s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (valDist_map_le hF hWitness x y)) (normOf_nonneg _))
  have l₂ : ∀ x y : ApproximableFamily Λ M, k * ApproximableFamily.localPairing s z x - k * ApproximableFamily.localPairing s z y ≤ k * norm2 z * √(dist2 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (ApproximableFamily.extension_sub_le s z x y) hk
  have e : ∀ f 𝔟 h, ApproximableFamily.localPairing s' z' (F (ApproximableFamily.gen Λ f 𝔟 h)) = k * ApproximableFamily.localPairing s z (ApproximableFamily.gen Λ f 𝔟 h) := fun f 𝔟 h' => by
    rw [h, ApproximableFamily.extension_gen]
  have n₁ := normOf_nonneg z'
  have n₂ := mul_nonneg hk (normOf_nonneg z)
  exact le_antisymm (le_of_le_on_generators n₁ n₂ l₁ l₂ (fun f 𝔟 h' => (e f 𝔟 h').le) x)
    (le_of_le_on_generators n₂ n₁ l₂ l₁ (fun f 𝔟 h' => (e f 𝔟 h').ge) x)

section DimensionPreservingMap
variable (d : FiniteRankModel.DimensionPreservingMap M N)

omit [Infinite K] in
theorem dist_graphSubgroup_le (A B : M.Sub Unit) : dist2 (d.inducedMap Unit A) (d.inducedMap Unit B) ≤ dist2 A B :=
  valDist_map_le (d.inducedMap Unit).monotone (d.rank_split_eq Unit) A B

omit [Infinite K] in
private theorem frobenius_root_injective (f : ℕ) : Function.Injective (Λ.onePointInverseIterate f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem tendsto_dist_pushforward_at {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => dist2 ((𝔟.pushforward2 d).at Λ f s) (d.inducedMap Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.pushforward_degree_and_eval_limit d h).2.2.2.comp (frobenius_root_injective f).tendsto_cofinite

theorem exists_cofinite_graph_approx (x : ApproximableFamily Λ M) :
    ∃ c : ApproximableFamily Λ N, Tendsto (fun s => dist2 (c.1 s) (d.inducedMap Unit (x.1 s))) cofinite (𝓝 0) := by
  refine ApproximableFamily.exists_limit_of_approx fun ε hε => ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨ApproximableFamily.gen Λ f (𝔟.pushforward2 d) (𝔟.pushforward_degree_and_eval_limit d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_dist_pushforward_at (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := dist_graphSubgroup_le d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [valDist_comm] at h₂
  calc dist2 ((𝔟.pushforward2 d).at Λ f s) (d.inducedMap Unit (x.1 s)) ≤ _ := valDist_triangle _ (d.inducedMap Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end DimensionPreservingMap

section ForGenericSequence
variable {x y : ApproximableFamily Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_cofinite_dist (hx : Tendsto (fun s => dist2 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => dist2 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s => dist2 (x.1 s) (g s) + dist2 (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine ApproximableFamily.le_of_tendsto_rel_zero (squeeze_zero (fun s => rel_nonneg _ _) (fun s => ?_) t)
  show _ ≤ dist2 (x.1 s) (g s) + dist2 (y.1 s) (g' s)
  linarith [rel_triangle (x.1 s) (g s) (y.1 s), rel_triangle (g s) (g' s) (y.1 s), rel_eq_zero_of_le (h s),
    valDist_eq_rel_add_rel (x.1 s) (g s), rel_nonneg (g s) (x.1 s), valDist_eq_rel_add_rel (y.1 s) (g' s), rel_nonneg (y.1 s) (g' s)]

theorem eq_of_cofinite_dist (hx : Tendsto (fun s => dist2 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => dist2 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (le_of_cofinite_dist hx hy fun _ => le_rfl) (le_of_cofinite_dist hy hx fun _ => le_rfl)

theorem val_eq_of_cofinite_dist (hx : Tendsto (fun s => dist2 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s => by
    rw [← ApproximableFamily.val_apply2 s x, ← h s]; exact abs_val_sub_le_valDist _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end ForGenericSequence

end Averaging
end LocalModels
end AuxiliaryTheory
