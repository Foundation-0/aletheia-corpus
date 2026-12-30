module

public import AbcConjecture.Foundations.JetTheory.GradedPoints.TwoStages
public import AbcConjecture.Foundations.JetTheory.GradedPoints.Words

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedPoints
open HCone Hadamard Module
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {G : UniformVariablePoint W j} (T : GrTower (finitaryGLAction W j) (StandardFrameSum G))

def centeredGradedPoint (Bs : Submodule (ZMod p) (Vec p)) : T.N.F := T.low (zB G Bs)
def gz (d₀ : ℕ) (Bs : Submodule (ZMod p) (Vec p)) : T.N.F := T.gr.fil (zB G Bs d₀)
def negFrameLevel (D : Digits W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.gr.fil (OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀)

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) (hG : Good D η l j G)
  {Bs Bs' : Submodule (ZMod p) (Vec p)} {d₀ : ℕ}
include h hG

private theorem gr_opp_f (d₀ : ℕ) : Fil.Opp (gz T d₀ (SubspaceAtIndex p d₀)) (negFrameLevel T D η l d₀) ∧
    (∀ u, Fil.Keeps (SubspacePointAtIndex G d₀) (OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) u →
      Fil.Keeps (gz T d₀ (SubspaceAtIndex p d₀)) (negFrameLevel T D η l d₀) (T.gr.fil u)) ∧
    ∀ x, Adm (StandardFrameSum G) x → (∀ᶠ d in atTop, Fil.Keeps (SubspacePointAtIndex G d₀) (OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) (x d)) →
      Fil.Keeps (gz T d₀ (SubspaceAtIndex p d₀)) (negFrameLevel T D η l d₀) (T.low x) :=
  T.gr_opp (Vf_keeps_oppositeSubspacePoint h hG (one_in d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    subspacePoint_bot h hG ▸ keeps_f h hG bot_le hd)
theorem opp_negFrameLevel (d₀ : ℕ) : Fil.Opp (gz T d₀ (SubspaceAtIndex p d₀)) (negFrameLevel T D η l d₀) := (gr_opp_f T h hG d₀).1
theorem keeps_gradedPoint (hB : Bs ≤ SubspaceAtIndex p d₀) : Fil.Keeps (gz T d₀ (SubspaceAtIndex p d₀)) (negFrameLevel T D η l d₀) (gz T d₀ Bs) :=
  (gr_opp_f T h hG d₀).2.1 _ (keeps_f h hG hB le_rfl)
theorem keeps_shiftedGradedPoint (hB : Bs ≤ SubspaceAtIndex p d₀) : Fil.Keeps (gz T d₀ (SubspaceAtIndex p d₀)) (negFrameLevel T D η l d₀) (centeredGradedPoint T Bs) :=
  (gr_opp_f T h hG d₀).2.2 _ (adm_subspacePoint h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => keeps_f h hG hB hd)
private theorem opp' (d₀ : ℕ) : negFrameLevel T D η l d₀ ⊞₂ gz T d₀ (SubspaceAtIndex p d₀) = 0 := (box_comm _ _).trans (opp_negFrameLevel T h hG d₀)
private theorem par_of {x : T.N.F} (k : Fil.Keeps (gz T d₀ (SubspaceAtIndex p d₀)) (negFrameLevel T D η l d₀) x) :
    HCone.Par (negFrameLevel T D η l d₀) (gz T d₀ (SubspaceAtIndex p d₀)) x := HCone.Par.symm (((opp_negFrameLevel T h hG d₀).keeps_iff _).1 k)

theorem gr_sub (hB : Bs ≤ SubspaceAtIndex p d₀) :
    T.gr.fil (zB G Bs d₀ ⊞₂ OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) = gz T d₀ Bs ⊞₂ negFrameLevel T D η l d₀ :=
  (T.gr_iso ((eventually_ge_atTop d₀).mono fun _ hd => subspacePoint_bot h hG ▸ inner_zB_box_opposite h hG bot_le hB hd)).2
theorem gr_hyperplanePoint_eq {φ : Form p} (hφ : FinForm p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.gr.fil (yH D η l G φ) = gz T d₀ (LinearMap.ker φ ⊓ SubspaceAtIndex p d₀) ⊞₂ negFrameLevel T D η l d₀ := by
  rw [hyperplanePoint_eq_stage h hG hφ hd, hyperplaneDigitPoint, gr_sub T h hG inf_le_right]

theorem gradedPoint_bot : centeredGradedPoint T ⊥ = 0 := by
  rw [centeredGradedPoint, show zB G ⊥ = StandardFrameSum G from funext fun _ => subspacePoint_bot h hG, T.low_V]
theorem mean_shiftedGradedPoint (hB : Bs ≤ SubspaceAtIndex p d₀) : (centeredGradedPoint T Bs).mean = 0 :=
  T.mean_low (adm_subspacePoint h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← subspacePoint_bot h hG, (subspacePoint_inN_fix_inner_nonneg h hG (hB.trans (Ad_mono hd))).1.mean, (subspacePoint_inN_fix_inner_nonneg h hG bot_le).1.mean, sub_zero])
theorem dist_shiftedGradedPoint_sq (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) : dist (centeredGradedPoint T Bs) (centeredGradedPoint T Bs') ^ 2 = auxiliarySquare Bs Bs' := by
  rw [centeredGradedPoint, centeredGradedPoint, T.dist_low (adm_subspacePoint h hG hB) (adm_subspacePoint h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨inner_Vd_subspacePoint_box h hG (hB.trans (Ad_mono hd)) (hB'.trans (Ad_mono hd)),
      dist_subspacePoint h hG (hB.trans (Ad_mono hd)) (hB'.trans (Ad_mono hd))⟩), Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
theorem inner_gradedPoint_eq_zero_of_disjoint (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (dis : Bs ⊓ Bs' = ⊥) : ip (centeredGradedPoint T Bs) (centeredGradedPoint T Bs') = 0 := by
  rw [ip, nrm, nrm, ← gradedPoint_bot T h hG, dist_shiftedGradedPoint_sq T h hG hB bot_le, dist_shiftedGradedPoint_sq T h hG hB' bot_le, dist_shiftedGradedPoint_sq T h hG hB hB']
  rw [auxiliarySquare, auxiliarySquare, auxiliarySquare, dis, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem gradedPoint_box_eq_sup (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (dis : Bs ⊓ Bs' = ⊥) :
    centeredGradedPoint T Bs ⊞₂ centeredGradedPoint T Bs' = centeredGradedPoint T (Bs ⊔ Bs') :=
  T.low_box (adm_subspacePoint h hG hB) (adm_subspacePoint h hG hB') (adm_subspacePoint h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨inner_Vd_subspacePoint_box h hG (hB.trans (Ad_mono hd)) (hB'.trans (Ad_mono hd)), by
      rw [(inner_subspacePoint_and_box_sup_inf h hG (hB.trans (Ad_mono hd)) (hB'.trans (Ad_mono hd))).2, dis, subspacePoint_bot h hG]⟩)

theorem gradedPoint_box_gz_eq_sup (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (dis : Bs ⊓ Bs' = ⊥) :
    centeredGradedPoint T Bs ⊞₂ gz T d₀ Bs' = gz T d₀ (Bs ⊔ Bs') := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => box_two_stages h hG hB hB' dis hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [centeredGradedPoint, gz, T.low_box_gr (adm_subspacePoint h hG hB) ((adm_box _ _).congr e) (ev.mono fun _ hd => hd.2), gz, T.gr_low,
    T.low_congr (adm_box _ _) e]
theorem opp_shiftedGradedPoint_of_isCompl (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (dis : Bs ⊓ Bs' = ⊥) (sup : Bs ⊔ Bs' = SubspaceAtIndex p d₀) :
    Fil.Opp (centeredGradedPoint T Bs) (gz T d₀ Bs' ⊞₂ negFrameLevel T D η l d₀) := by
  rw [Fil.Opp, ← HCone.Par.assoc (opp' T h hG d₀) (par_of T h hG (keeps_shiftedGradedPoint T h hG hB))
    (par_of T h hG (keeps_gradedPoint T h hG hB')), gradedPoint_box_gz_eq_sup T h hG hB hB' dis, sup]
  exact opp_negFrameLevel T h hG d₀
theorem inner_gradedPoint_sub_nonneg (hB : Bs ≤ Bs') (hB' : Bs' ≤ SubspaceAtIndex p d₀) :
    0 ≤ ip (centeredGradedPoint T Bs) (gz T d₀ Bs' ⊞₂ negFrameLevel T D η l d₀) := by
  rw [← gr_sub T h hG hB']
  refine T.inner_graded_sub_ge (adm_subspacePoint h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← subspacePoint_bot h hG, inner_zB_box_opposite_eq_zero_of_le h hG hB hB' hd, inner_zB_box_opposite_eq_zero_of_le h hG bot_le hB' hd, sub_zero]

private theorem dist_gz_and_gr_fil_box (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) :
    dist (gz T d₀ Bs) (gz T d₀ Bs') = dist (zB G Bs d₀) (zB G Bs' d₀) ∧
      T.gr.fil (zB G Bs d₀ ⊞₂ zB G Bs' d₀) = gz T d₀ Bs ⊞₂ gz T d₀ Bs' :=
  T.gr_iso ((eventually_ge_atTop d₀).mono fun _ hd => inner_Vd_zB_box h hG hB hB' hd)
theorem dist_sub (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) :
    dist (gz T d₀ Bs ⊞₂ negFrameLevel T D η l d₀) (gz T d₀ Bs' ⊞₂ negFrameLevel T D η l d₀) ^ 2 = auxiliarySquare Bs Bs' := by
  rw [HCone.Par.dist_box (opp' T h hG d₀) (par_of T h hG (keeps_gradedPoint T h hG hB)) (par_of T h hG (keeps_gradedPoint T h hG hB')),
    (dist_gz_and_gr_fil_box T h hG hB hB').1, dist_subspacePoint h hG hB hB', Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
theorem inner_gradedPoint_box_negFrameLevel_eq_zero (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (sup : Bs ⊔ Bs' = SubspaceAtIndex p d₀) :
    ip (gz T d₀ Bs ⊞₂ negFrameLevel T D η l d₀) (gz T d₀ Bs' ⊞₂ negFrameLevel T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) Bs := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) Bs' := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq Bs Bs')
  have zero : gz T d₀ (SubspaceAtIndex p d₀) ⊞₂ negFrameLevel T D η l d₀ = 0 := opp_negFrameLevel T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [ip, nrm, nrm, ← zero, dist_sub T h hG hB le_rfl, dist_sub T h hG hB' le_rfl, dist_sub T h hG hB hB', auxiliarySquare, auxiliarySquare,
    auxiliarySquare, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem sub_box_sub (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) :
    (gz T d₀ Bs ⊞₂ negFrameLevel T D η l d₀) ⊞₂ (gz T d₀ Bs' ⊞₂ negFrameLevel T D η l d₀) =
      T.gr.fil (zB G (Bs ⊔ Bs') d₀ ⊞₂ zB G (Bs ⊓ Bs') d₀) ⊞₂ negFrameLevel T D η l d₀ ⊞₂ negFrameLevel T D η l d₀ := by
  have o := opp' T h hG d₀
  have k := par_of T h hG (keeps_gradedPoint T h hG hB)
  have k' := par_of T h hG (keeps_gradedPoint T h hG hB')
  rw [← HCone.Par.assoc o (k.box o (par_self o)) k', box_comm _ (gz T d₀ Bs'), ← HCone.Par.assoc o k' k,
    box_comm (gz T d₀ Bs'), ← (dist_gz_and_gr_fil_box T h hG hB hB').2, (inner_subspacePoint_and_box_sup_inf h hG hB hB').2]

end AbcFoundations.JetTheory.GradedPoints
