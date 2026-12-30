module

public import AbcConjecture.Foundations.JetTheory.Bands.GradingCells.Cells

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {A B : M.Sub Unit}

structure Agree (A : M.Sub Unit) (c c' : HarderNarasimhan.Cells M) : Prop where
  keeps : Fil.KeepsSub c.z c.z' A
  keeps' : Fil.KeepsSub c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace Agree
variable {c c' : HarderNarasimhan.Cells M} (h : Agree A c c')
include h
theorem symm : Agree A c' c := ⟨h.keeps', h.keeps, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : Agree A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.keeps.smul _, h.keeps'.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [HarderNarasimhan.Cells.smul, Fil.smul_step hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : Subbundle₂ M} (h𝔟 : 𝔟 ≤ Subbundle₂.const A)
include hg h𝔟
private theorem cell_inf (R j : ℕ) : 𝔟.cell g c.z R j ⊓ A = 𝔟.cell g c'.z R j ⊓ A := by
  have jet : 𝔟.jet g (2 * R + 1) ≤ directSumSub fun _ => A := (Subbundle₂.jet_mono h𝔟 g _).trans_eq (Subbundle₂.const_jet A hg _)
  have lat : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.jet g (2 * R + 1) ⊓ directSumSub (fun i => z.step (a i)) =
      𝔟.jet g (2 * R + 1) ⊓ directSumSub fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← directSumSub_inf, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans jet
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.jet g (2 * R + 1) ⊓ X).map (coord K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : act M.W (coord K _ j) x = ∑ i, coord K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [act_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_directSumSub _ x).1 (jet hx.1) i)
  rw [Subbundle₂.cell, Subbundle₂.cell, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), lat c.z, lat c'.z]
  simp only [h.z]

private theorem gradedFiber_le_of_range_eq (hR : c.R = c'.R) : 𝔟.subbundleGradedFiber g c ≤ 𝔟.subbundleGradedFiber g c' := by
  have le : 𝔟.subbundleGradedFiber g c ≤ A :=
    (Subbundle₂.subbundleGradedFiber_mono c h𝔟).trans_eq ((Subbundle₂.subbundleGradedFiber_const hg c A).trans (c.grSub_eq h.keeps))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.cell g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.cell g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.cell_inf hg h𝔟, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem subbundle_gradedFiber_eq : 𝔟.subbundleGradedFiber g c = 𝔟.subbundleGradedFiber g c' := by
  let wide : HarderNarasimhan.Cells M → ℕ → HarderNarasimhan.Cells M := fun c n => ⟨c.z, c.z', c.R + n, c.opp, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.subbundleGradedFiber g (wide c n) = 𝔟.subbundleGradedFiber g c := fun c n =>
    Subbundle₂.subbundleGradedFiber_congr hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : Agree A (wide c c'.R) (wide c' c.R) := ⟨h.keeps, h.keeps', h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.gradedFiber_le_of_range_eq hg h𝔟 (add_comm _ _)) (H.symm.gradedFiber_le_of_range_eq hg h𝔟 (add_comm _ _))
end Agree

private theorem det_ne (s : OnePoint K) : (nodeMat s).det ≠ 0 := by rw [det_nodeMat]; exact one_ne_zero

variable [Infinite K] {Λ : Lev K} (j : ℕ) (s : OnePoint K)

private theorem exists_gen_near (x : Cv Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, ValLat.d1 x (Cv.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, near⟩ := x.2 ε hε
  have up : ∀ k, ∃ 𝔟' h', Cv.gen Λ (k + f) 𝔟' h' = Cv.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨𝔟', h', e⟩ := ih
      exact ⟨𝔟'.pull Λ, _, by rw [add_right_comm, Cv.gen_pull _ h', e]⟩
  obtain ⟨𝔟', h', e⟩ := up j
  exact ⟨f, 𝔟', h', e ▸ (Cv.d1_le_iff _ _ ε).2 near⟩

private theorem cst_eq_gen (A : M.Sub Unit) (f : ℕ) : Cv.cst Λ A = Cv.gen Λ f (.const A) (Subbundle₂.const_finDeg A).1 :=
  Cv.ext fun _ => (Subbundle₂.const_fib A _).symm

private theorem gradedFiber_const₂ {c : HarderNarasimhan.Cells M} (h : Fil.KeepsSub c.z c.z' A) : Cv.gradedEval j s c (Cv.cst Λ A) = A := by
  rw [cst_eq_gen A (j + 0), Cv.gradedEval_gen, Subbundle₂.subbundleGradedFiber_const (det_ne _)]
  exact (c.smul (Λ.q ^ 0)).grSub_eq (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem Agree.gradedFiber_eq_of_le_const {c c' : HarderNarasimhan.Cells M} (h : Agree A c c') {y : Cv Λ M} (hy : y ≤ Cv.cst Λ A) :
    Cv.gradedEval j s c y = Cv.gradedEval j s c' y := by
  refine ValLat.eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ValLat.d1_nonneg _ _))
  obtain ⟨i, 𝔟, fin, near⟩ := exists_gen_near j y (half_pos hε)
  have near' : ValLat.d1 y (Cv.gen Λ (j + i) _ (fin.inf (Subbundle₂.const_finDeg A).1)) ≤ ε / 2 := by
    rw [Cv.gen_inf _ fin (Subbundle₂.const_finDeg A).1, ← cst_eq_gen, ← inf_eq_left.2 hy]
    exact (ValLat.d1_inf_le _ _ _).trans near
  have lip : ∀ c : HarderNarasimhan.Cells M, ValLat.d1 (Cv.gradedEval j s c y)
      (Cv.gradedEval j s c (Cv.gen Λ (j + i) _ (fin.inf (Subbundle₂.const_finDeg A).1))) ≤ ε / 2 := fun c =>
    (ValLat.d1_map_le (Cv.gradedEval j s c).monotone (Cv.val_gradedEval j s c) _ _).trans near'
  have h₁ := lip c
  have h₂ := lip c'
  rw [Cv.gradedEval_gen] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).subbundle_gradedFiber_eq (det_ne _) fun _ => inf_le_right] at h₁
  rw [ValLat.d1_comm] at h₂
  linarith [ValLat.d1_triangle (Cv.gradedEval j s c y) _ (Cv.gradedEval j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem gradedFiber_inf {c : HarderNarasimhan.Cells M} (hAB : A ⊓ B = ⊥) (hA : Fil.KeepsSub c.z c.z' A) (hB : Fil.KeepsSub c.z c.z' B)
    {x : Cv Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    Cv.gradedEval j s c x ⊓ A = Cv.gradedEval j s c (x ⊓ Cv.cst Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← ValLat.modular, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), RkLat.val_bot, add_zero]
  have sum : val x = val (x ⊓ Cv.cst Λ A) + val (x ⊓ Cv.cst Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((Cv.tendsto_inf x (Cv.cst Λ A)).add (Cv.tendsto_inf x (Cv.cst Λ B))).congr fun t => ?_)
    rw [← Cv.val_ev t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, Fil.KeepsSub c.z c.z' A → Cv.gradedEval j s c (x ⊓ Cv.cst Λ A) ≤ A := fun hA =>
    ((Cv.gradedEval j s c).monotone inf_le_right).trans_eq (gradedFiber_const₂ j s hA)
  have split : Cv.gradedEval j s c (x ⊓ Cv.cst Λ A) ⊔ Cv.gradedEval j s c (x ⊓ Cv.cst Λ B) = Cv.gradedEval j s c x :=
    ValLat.eq_of_le_of_val_le
      (sup_le ((Cv.gradedEval j s c).monotone inf_le_left) ((Cv.gradedEval j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), Cv.val_gradedEval, Cv.val_gradedEval, Cv.val_gradedEval, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem gradedFiber_step_inf_piece_eq {e c c' : HarderNarasimhan.Cells M} (ξ : CurveFiltration Λ M) (hξ : ∀ t, Fil.Keeps e.z e.z' (ξ.fib t))
    (hc : Fil.Keeps e.z e.z' c.z ∧ Fil.Keeps e.z e.z' c.z') (hc' : Fil.Keeps e.z e.z' c'.z ∧ Fil.Keeps e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ piece e m = c'.z.step t ⊓ piece e m ∧
      c.z'.step t ⊓ piece e m = c'.z'.step t ⊓ piece e m) (t : ℝ) :
    (ξ.curveFiltrationGradedFiber j s c).step t ⊓ piece e m = (ξ.curveFiltrationGradedFiber j s c').step t ⊓ piece e m := by
  have k := c.opp.keeps_swap e.opp hc.1 hc.2
  have k' := c'.opp.keeps_swap e.opp hc'.1 hc'.2
  have H : Agree (piece e m) c c' :=
    ⟨keepsSub_piece c.opp k.1 k.2 m, keepsSub_piece c'.opp k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ piece e m) ⊔ ((ξ.step t).1 u ⊓ rest e m) := fun u =>
    split_piece (hξ u t) m
  exact (gradedFiber_inf j s (piece_inf_rest e m) H.keeps (keepsSub_rest c.opp k.1 k.2 m) split).trans
    ((H.gradedFiber_eq_of_le_const j s inf_le_right).trans
      (gradedFiber_inf j s (piece_inf_rest e m) H.keeps' (keepsSub_rest c'.opp k'.1 k'.2 m) split).symm)

theorem gradedFiber_eq_of_shift {e c c' : HarderNarasimhan.Cells M} {cs : ℤ → HarderNarasimhan.Cells M} {k : ℤ → ℤ} (hc : IsMix e c cs)
    (hc' : IsMix e c' fun m => shiftCells (cs m) (k m)) (ξ : CurveFiltration Λ M) (hξ : ∀ t, Fil.Keeps e.z e.z' (ξ.fib t))
    (hk : ∀ m, Fil.Keeps e.z e.z' (cs m).z ∧ Fil.Keeps e.z e.z' (cs m).z') : ξ.curveFiltrationGradedFiber j s c' = ξ.curveFiltrationGradedFiber j s c := by
  refine Fil.ext (funext fun t => eq_of_inf_piece (ξ.keeps_gradedFiber_of_keeps j s c' e.opp hξ hc'.keeps.1 hc'.keeps.2 t)
    (ξ.keeps_gradedFiber_of_keeps j s c e.opp hξ hc.keeps.1 hc.keeps.2 t) fun m _ => ?_)
  rw [gradedFiber_step_inf_piece_eq j s ξ hξ hc'.keeps (keeps_shiftCells (hk m) _) (hc'.eq m),
    gradedFiber_step_inf_piece_eq j s ξ hξ hc.keeps (hk m) (hc.eq m), ξ.curveFiltrationGradedFiber_congr j s (cs m) _ (k m) rfl rfl]

end AbcFoundations.JetTheory
