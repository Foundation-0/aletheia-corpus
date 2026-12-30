module
public import AbcConjecture.Foundations.WittJets.ExactJets.FrameIndependence
import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : IsWindowProfile p γ) {N N' : Sm p m}

private theorem indep_others (g : FinitaryGLZModPow p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => fm ι (JetTheory.fr g k.1) ω) (fm ι (JetTheory.fr g l)) :=
  (unif_pair_iff.1 (FiniteVariables.unif_equiv (unif_frame (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace Sys
include hγ

private theorem zetaDiag_eq_box_erase {g : FinitaryGLZModPow p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.zD γ ι g j = (finsetBoxSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (fm ι (JetTheory.fr g k))) ⊞₂
      S.G γ (m + 1) (j l) (fm ι (JetTheory.fr g l)) ∧
    InInvariantPolarCone (finsetBoxSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (fm ι (JetTheory.fr g k))) := by
  obtain ⟨ℒ, flat, sub, inN, -⟩ := S.exists_many (E := fun k : Fin d => fm ι (JetTheory.fr g k)) (unif_frame g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (fm ι (JetTheory.fr g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (inN _ (flat.finsetBoxSum_mem fun k _ => mem k)).1⟩
  rw [box_comm, ← finsetBoxSum_insert flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), zD]

private theorem condProj_zetaDiag_update_succ {g : FinitaryGLZModPow p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    prZ (submoduleValues ι (diag g j)) (S.zD γ ι g (Function.update j l (j l + 1))) = S.zD γ ι g j := by
  have unif : ∀ k : Fin d, Unif (fm ι (JetTheory.fr g k)) := fun k => unif_form_of_unimodular (isUnimodularVector_frameVector g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, inN⟩ := S.zetaDiag_eq_box_erase (ι := ι) (g := g) hγ hj l
  let Z₁ : NameSampleSpace → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => red p (j k.1) (fm ι (JetTheory.fr g k.1) ω)
  obtain ⟨fn, fn'⟩ := funOf_submoduleValues_diag (ι := ι) (g := g) hj
  have toPair : FunOf (submoduleValues ι (diag g j)) (pair Z₁ (red p (j l) ∘ fm ι (JetTheory.fr g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have ofPair : FunOf (pair Z₁ (red p (j l) ∘ fm ι (JetTheory.fr g l))) (submoduleValues ι (diag g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (fn' ω ω' e) k.1) (congrFun (fn' ω ω' e) l)
  have ind : Indep Z₁ (fm ι (JetTheory.fr g l)) :=
    (indep_others g l).mono (fun _ _ e => funext fun k => congrArg (red p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : Fix Z₁ (finsetBoxSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (fm ι (JetTheory.fr g k))) :=
    (cone_fix Z₁).1.finsetBoxSum₂ fun k hk => (S.G_fix hγ (hj k) (unif k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.zetaDiag_eq_box_erase hγ hj' l).1, Function.update_self,
    finsetBoxSum_congr₃ fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], proj_congr_of_funOf toPair ofPair,
    proj_pair_box_left (Z := red p (j l) ∘ fm ι (JetTheory.fr g l)) ind (fun _ _ e => congrArg (red p (j l)) e) inN fix
      ((S.isNormalPoint_exactJet hγ hl').eqv.fix (unif l)),
    S.condProj_jet_succ hγ hl' (unif l), split]

private theorem inner_zF_le_of_le_of_fix (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : Fix (submoduleValues ι N) u) :
    ip (S.zF γ ι N') u ≤ ip (S.zF γ ι N) u := by
  refine chain_induction h le (P := fun B => ip (S.zF γ ι B) u ≤ ip (S.zF γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.zF_diag_eq_zD hγ hj, S.zF_diag_eq_zD hγ hj', ← S.condProj_zetaDiag_update_succ hγ hj hl]
  exact (proj_cone (cone_fix _).1 (cone_fix _).2 _).2.2.1 u (hu.mono (funOf_submoduleValues hN))

private theorem inner_zF_eq_pip_mul_length_of_le (h : N'.FG) (le : N ≤ N') :
    ip (S.zF γ ι N) (S.zF γ ι N') = profileInnerProduct p γ γ * rlen N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.zF_inN_and_fix_and_norm_sq_of_fg (ι := ι) hγ (fg_of_le h le)
  refine le_antisymm ?_ (S.le_inner_zetaFG hγ h le)
  rw [coneInner_comm, ← norm, ← coneInner_self]
  exact S.inner_zF_le_of_le_of_fix hγ h le fix

theorem condProj_zetaFG (h : N'.FG) (le : N ≤ N') : prZ (submoduleValues ι N) (S.zF γ ι N') = S.zF γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.zF_inN_and_fix_and_norm_sq_of_fg (ι := ι) hγ (fg_of_le h le)
  obtain ⟨mem, self, -, -, near⟩ := proj_cone (cone_fix (submoduleValues ι N)).1 (cone_fix _).2 (S.zF γ ι N')
  have close := near _ fix
  have up := S.inner_zF_le_of_le_of_fix hγ h le mem
  have dist_eq := dist_sq_eq (S.zF γ ι N) (prZ (submoduleValues ι N) (S.zF γ ι N'))
  rw [coneInner_comm, S.inner_zF_eq_pip_mul_length_of_le hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [prZ] at dist_eq ⊢
  linarith

private theorem inner_zF_le_pip_mul_length_inf (h : N.FG) (h' : N'.FG) :
    ip (S.zF γ ι N) (S.zF γ ι N') ≤ profileInnerProduct p γ γ * rlen (N ⊓ N') ⊥ := by
  have pr : prZ (submoduleValues ι N) (S.zF γ ι N') = S.zF γ ι (N ⊓ N') := by
    rw [proj_eq_of_condIndep (condIndep_submoduleValues h h') (funOf_submoduleValues inf_le_left) (S.zF_inN_and_fix_and_norm_sq_of_fg hγ h').2.1, S.condProj_zetaFG hγ h' inf_le_right]
  rw [← S.inner_zF_eq_pip_mul_length_of_le (ι := ι) hγ h inf_le_left, ← pr, coneInner_comm]
  exact (proj_cone (cone_fix _).1 (cone_fix _).2 _).2.2.1 _ (S.zF_inN_and_fix_and_norm_sq_of_fg hγ h).2.1

private theorem inner_zF_and_zF_modular_law (h : N.FG) (h' : N'.FG) :
    ip (S.zF γ ι N) (S.zF γ ι N') = profileInnerProduct p γ γ * rlen (N ⊓ N') ⊥ ∧
    S.zF γ ι N ⊞₂ S.zF γ ι N' = S.zF γ ι (N ⊔ N') ⊞₂ S.zF γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (profileInnerProduct p γ γ * ·) (length_sup_add_length_inf_of_fg h h')
  have left := nrm_box_sq (S.zF γ ι N) (S.zF γ ι N')
  have right := nrm_box_sq (S.zF γ ι (N ⊔ N')) (S.zF γ ι (N ⊓ N'))
  rw [(S.zF_inN_and_fix_and_norm_sq_of_fg hγ h).2.2, (S.zF_inN_and_fix_and_norm_sq_of_fg hγ h').2.2] at left
  rw [(S.zF_inN_and_fix_and_norm_sq_of_fg hγ hs).2.2, (S.zF_inN_and_fix_and_norm_sq_of_fg hγ (fg_of_le h inf_le_left)).2.2, coneInner_comm,
    S.inner_zF_eq_pip_mul_length_of_le hγ hs inf_le_sup] at right
  have prod := coneInner_box_superadditive (S.zF γ ι (N ⊔ N') ⊞₂ S.zF γ ι (N ⊓ N')) (S.zF γ ι N) (S.zF γ ι N')
  have prod₁ := coneInner_box_superadditive (S.zF γ ι N) (S.zF γ ι (N ⊔ N')) (S.zF γ ι (N ⊓ N'))
  have prod₂ := coneInner_box_superadditive (S.zF γ ι N') (S.zF γ ι (N ⊔ N')) (S.zF γ ι (N ⊓ N'))
  rw [S.inner_zF_eq_pip_mul_length_of_le hγ hs le_sup_left, coneInner_comm, S.inner_zF_eq_pip_mul_length_of_le hγ h inf_le_left, coneInner_comm] at prod₁
  rw [S.inner_zF_eq_pip_mul_length_of_le hγ hs le_sup_right, coneInner_comm, S.inner_zF_eq_pip_mul_length_of_le hγ h' inf_le_right, coneInner_comm] at prod₂
  have le := S.inner_zF_le_pip_mul_length_inf (ι := ι) hγ h h'
  have dist_eq := dist_sq_eq (S.zF γ ι (N ⊔ N') ⊞₂ S.zF γ ι (N ⊓ N')) (S.zF γ ι N ⊞₂ S.zF γ ι N')
  have nonneg := sq_nonneg (dist (S.zF γ ι (N ⊔ N') ⊞₂ S.zF γ ι (N ⊓ N')) (S.zF γ ι N ⊞₂ S.zF γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem inner_zF_eq_pip_mul_length_inf (h : N.FG) (h' : N'.FG) : ip (S.zF γ ι N) (S.zF γ ι N') = profileInnerProduct p γ γ * rlen (N ⊓ N') ⊥ :=
  (S.inner_zF_and_zF_modular_law hγ h h').1
theorem zF_box_eq_zF_sup_box_zF_inf (h : N.FG) (h' : N'.FG) :
    S.zF γ ι N ⊞₂ S.zF γ ι N' = S.zF γ ι (N ⊔ N') ⊞₂ S.zF γ ι (N ⊓ N') :=
  (S.inner_zF_and_zF_modular_law hγ h h').2

end Sys
end AbcFoundations.WittJets
