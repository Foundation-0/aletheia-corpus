module

public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.LatticeMaps
public import AbcConjecture.Foundations.Places
import AbcConjecture.Foundations.JetTheory.IndependenceClass
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

variable {A : Arith}

abbrev HeightLaws (d : Degree A) (C : ℝ) : Prop := d.HeightLaws C

structure IsRat (d : Degree A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.Fin' y
  mean : y.mean = 0
  range : InRange y R
  ht : d.D y ≤ B

theorem dense_arith (A : Arith) : A.toLeveledPartitionPartyModel.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toLeveledPartitionPartyModel.IsDense := dense_arith A

theorem mass_arith (A : Arith) : mass (A.M.Sub Unit) = 1 := A.mass
theorem reduction_smul (P) (g : Ren) (y : A.M.F) : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := Arith.reduceFil_move P g y
theorem mean_reduction_and_norm_reduction (P) (y : A.M.F) : (A.reduceFiltration P y).mean = y.mean ∧ nrm (A.reduceFiltration P y) = nrm y :=
  ⟨Arith.reduceFil_mean P y, Arith.norm_reduceFil P y⟩
theorem lipschitz_dist_reduction_le (P) (y z : A.M.F) : dist (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ dist y z := by
  simpa using (Arith.lipschitz_reduceFil P).dist_le_mul y z
theorem inRange_reduction_and_onMesh_reduction (P) {y : A.M.F} {δ R : ℝ} :
    (InRange y R → InRange (A.reduceFiltration P y) R) ∧ (OnMesh y δ R → OnMesh (A.reduceFiltration P y) δ R) :=
  mapVal_range _ (A.reduction_length P) (A.red_top_unit P)
theorem reduction_varFiltration (P) {Γ : Type} {Z : NameSampleSpace → Γ} (h : Loc Z) : A.reduceFiltration P (FZ A.toLeveledPartitionPartyModel Z) = FZ (A.res P) Z :=
  A.reduceFiltration_F P (plus_F h)
theorem reduction_negCoordinateFiltration (P) (I : Finset Name) : A.reduceFiltration P (negCoordinateFiltration A.toLeveledPartitionPartyModel I) = negCoordinateFiltration (A.res P) I :=
  A.reduceFiltration_F P (plus_negCoordinatePartition I)
theorem fin_livesOn {y : A.M.F} (h : A.Fin' y) : ∃ I, LivesOn I y :=
  h.exists_on.imp fun I hI => livesOn_of_words fun t => FiniteLengthSystem.word_mem_cl (hI I subset_rfl t)
theorem inInvariantPolarCone_of_mean_eq_zero₂ {y : A.M.F} (h : y.mean = 0) : InInvariantPolarCone y := inInvariantPolarCone_of_mean_eq_zero A.prod h

variable {d : Degree A} {C : ℝ}
private theorem D_addConst (y : A.M.F) (c : ℝ) : d.D (y.addConst c) = d.D y := by simpa using d.D_smul 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem zero (hA : HeightLaws d C) : IsRat d 0 0 0 :=
  ⟨.zero, Fil.mean_zero, ⟨Fil.const_step_of_le (by simp), fun _ => Fil.const_step_of_lt⟩, d.D_zero.le⟩
theorem g (hA : HeightLaws d C) (h : IsRat d y R B) (g : Ren) : IsRat d (g • y) R B :=
  ⟨h.fin.mv g, (g_mean g y).2.trans h.mean, (g_step_range (δ := 0) g).1 h.range, (d.D_mv g h.fin).trans_le h.ht⟩
theorem smul (hA : HeightLaws d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [Fil.mean_smul, h.mean, mul_zero], h.range.smul c, by
    rw [← D_addConst _ 0, d.D_smul]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem ctr (hA : HeightLaws d C) (h : A.Fin' y) (hR : InRange y R) : IsRat d y.ctr (R + |y.mean|) (d.D y) :=
  ⟨h.addConst _, Fil.mean_centered (mass_arith A) y, abs_neg y.mean ▸ hR.addConst _, (D_addConst y _).le⟩
theorem clip (hA : HeightLaws d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.clip a).ctr (a + |(y.clip a).mean|) B :=
  (ctr hA (h.fin.clip a) (inRange_clip_self a y)).mono le_rfl ((d.D_clip_le h.fin a).trans h.ht)
theorem round (hA : HeightLaws d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.Fin' w ∧ OnMesh w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mean| ≤ 2 * δ := by
  obtain ⟨θ, ⟨θ₀, θ₁⟩, hD⟩ := d.exists_round h.fin hδ
  have step : ∀ a, ((y.round δ θ hδ).addConst (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have near : dist ((y.round δ θ hδ).addConst (-θ)) y ≤ 2 * δ := by
    have shift := Fil.dist_addConst_self (mass_arith A) (y.round δ θ hδ) (-θ)
    have round := Fil.dist_round (θ := θ) hδ y
    rw [mass_arith A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg θ₀] at shift
    linarith [dist_triangle ((y.round δ θ hδ).addConst (-θ)) (y.round δ θ hδ) y]
  refine ⟨_, (h.fin.round θ hδ).addConst _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, near,
    (dist_centered_le (mass_arith A) _ h.mean).2.trans near⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (D_addConst _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem D_mesh (hA : HeightLaws d C) {z : A.M.F} (h : A.Fin' z) {ϑ : ℝ} (hϑ : 0 < ϑ) {r : ℕ} (hz : OnMesh z ϑ (r * ϑ)) :
    (∀ a, A.Fin' (Fil.ind (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (Fil.ind (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .ind (h.2 a), ?_⟩
  rw [Degree.D, Mesh.integral_step hϑ hz d.deg d.deg_bot d.deg_top le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.D_ind]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem round_pair (hA : HeightLaws d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.Fin' (y' ⊞₂ z') ∧ InRange (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.reduceFiltration P (y' ⊞₂ z')) (A.reduceFiltration P y' ⊞₂ A.reduceFiltration P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.reduceFiltration P y') (A.reduceFiltration P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', fy, my, Dy, ny, -⟩ := hy.round hA hδ le_rfl
  obtain ⟨z', fz, mz, Dz, nz, -⟩ := hz.round hA hδ le_rfl
  have my' : Mesh y' δ S := ⟨my.1, my.2.mono hR⟩
  have mz' : Mesh z' δ S := ⟨mz.1, mz.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.zero_le (mass_arith A)]
  have hS₀ : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS fy fz my' mz'
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg hS₀)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.col P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.summable_col hδ fy fz my' mz').sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (Arith.col_nonneg ℓ y' z')
    simp only [Degree.colInf] at box
    simp only [mul_comm (A.col _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.col P y' z', ny, nz, fy.box fz, (my.2.box mz.2).mono (by linarith),
    by simpa using part ∅, fun P => Arith.col_nonneg P y' z',
    fun T => by linarith [part T, d.D_nonneg (fy.box fz)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.red_box hδ fy fz my' mz' P
  refine ⟨gp, ?_⟩
  rw [dist_sq_eq, dist_sq_eq, Arith.norm_reduceFil, Arith.norm_reduceFil]
  linarith

end AbcFoundations.JetTheory
