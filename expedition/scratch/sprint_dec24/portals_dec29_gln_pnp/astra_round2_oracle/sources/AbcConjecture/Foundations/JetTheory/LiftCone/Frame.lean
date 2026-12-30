module

public import AbcConjecture.Foundations.JetTheory.BandLaw.FrameClasses
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} 

section Unif
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : NameSampleSpace → Γ} {E' E₀' : NameSampleSpace → Δ}
theorem Unif.conj (h₀ : Unif E₀) (h : Unif E) : ∃ g : Ren, JetTheory.variableMap₂ g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem Unif.conj_pair (h₀ : Unif (pair E₀ E₀')) (h : Unif (pair E E')) :
    ∃ g : Ren, JetTheory.variableMap₂ g E₀ = E ∧ JetTheory.variableMap₂ g E₀' = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem Unif.fst (h : Unif (pair E E')) : Unif E := (unif_pair_iff.1 h).1
theorem Unif.snd (h : Unif (pair E E')) : Unif E' := (unif_pair_iff.1 h).2.1
theorem Unif.indep (h : Unif (pair E E')) : Indep E E' := (unif_pair_iff.1 h).2.2
theorem Unif.swap (h : Unif (pair E E')) : Unif (pair E' E) := h.comp (balanced_equiv (Equiv.prodComm Γ Δ))
theorem Unif.shear (h : Unif (pair E E')) (e : Δ → Γ ≃ Γ) : Unif (pair (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (balanced_equiv (Equiv.prodCongrLeft e))
theorem Unif.add_fun [AddCommGroup Γ] (h : Unif (pair E E')) (κ : Δ → Γ) :
    Unif (pair (fun ω => E ω + κ (E' ω)) E') := h.shear fun c => Equiv.addRight (κ c)
theorem Unif.vec_two {E' : NameSampleSpace → Γ} (h : Unif (pair E E')) : Unif fun ω α => ![E, E'] α ω := by
  convert h.comp (balanced_equiv (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem Unif.exists_is (h : Unif E) : ∃ B : Blk, B.GeneratesBlock E := by
  obtain ⟨Z, -, ind⟩ := exists_indep Unit h.1
  exact (h.exists_blk ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {x y : (NameSampleSpace → Γ) → W.M.F}
theorem Eqv.inner_eq_of_uniform (hx : Eqv x) (hy : Eqv y) (h₀ : Unif E₀) (h : Unif E) : ip (x E) (y E) = ip (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, inner_smul_invariant]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [g_box, hx g E hE, hy g E hE]
theorem ShiftLe.smul_le [AddCommGroup Γ] (hx : ShiftLe x x) {ϱ ϱ' : ℝ≥0} (hϱ : ϱ ≤ ϱ') :
    ShiftLe (fun E => ϱ • x E) fun E => ϱ' • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hϱ
  rw [← box_smul_smul, ← box_smul_smul, hx.smul ϱ E E' hE]
end Unif

open BandLaw
namespace LiftCone
theorem digit_zero_eq_castHom₂ (x : ZMod (p ^ (j + 1))) :
    dig p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [dig, ZMod.natCast_val]
theorem reduceVecModP_eA_ne (i : ℕ) : reduceVecModP (eA i : AA p j) ≠ 0 := by simp [reduceVecModP_eA]
theorem uniform_form_frame (g : FinitaryGLZModPow p j) (i : ℕ) : Unif (fE (fr g i)) := uniform_of_reduceVecModP_ne_zero (reduceVecModP_fr_ne g i)
theorem uniform_form_basis (i : ℕ) : Unif (fE (eA i : AA p j)) := uniform_of_reduceVecModP_ne_zero (reduceVecModP_eA_ne i)
theorem unif_fr_pair (g : FinitaryGLZModPow p j) : Unif (pair (fE (fr g 0)) (fE (fr g 1))) :=
  (unif_fr g Fin.valEmbedding).comp (balanced_equiv (finTwoArrowEquiv _))
theorem exists_frame_two {a b : AA p j} (h : LinearIndependent (ZMod p) ![reduceVecModP a, reduceVecModP b]) :
    ∃ g : FinitaryGLZModPow p j, fr g 0 = a ∧ fr g 1 = b := by
  have e : (fun i => reduceVecModP (![a, b] i)) = ![reduceVecModP a, reduceVecModP b] := by
    funext i
    fin_cases i <;> rfl
  exact (exists_frame ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end LiftCone
open LiftCone
theorem Eqv.rho_smul_apply_form {x : UniformVariablePoint W (j + 1)} (hx : Eqv x) (g : FinitaryGLZModPow p j) {a : AA p j} (ha : reduceVecModP a ≠ 0) :
    rho _ ιE g • x (fE a) = x (fE (g.1 a)) := by
  rw [hx _ _ (uniform_of_reduceVecModP_ne_zero ha), rho_form _ two_le_q]
theorem Eqv.off_frBlk [W.IsDense] {x : UniformVariablePoint W (j + 1)} (hx : Eqv x) (g : FinitaryGLZModPow p j) {i i' : ℕ} (h : i ≠ i') :
    (frBlk ιE g i).Off W (x (fE (fr g i'))) := by
  rw [Blk.Off, ← hx.rho_smul_apply_form g (reduceVecModP_eA_ne i'), frBlk, inv_smul_smul]
  refine ((hx.fix (uniform_form_basis i')).livesOn (I := {nm (p ^ (j + 1)) (ιE i')}) ?_).off ?_
  · rw [fE, form_single]
    intro ω ω' e
    rw [coord, coord, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (ιE.injective (congrArg Prod.snd e))

namespace LiftCone
theorem boxSum_of_subset_pair {X σ : Type} [MetricSpace X] [HCone X] [Hadamard X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    finsetBoxSum s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, finsetBoxSum]
    rcases perm with e | e <;> simp [e, box_comm (u a)]
  · rw [show s = {a} by grind, finsetBoxSum_singleton₂, hu b hb, box_zero]
  · rw [show s = {b} by grind, finsetBoxSum_singleton₂, hu a ha, zero_box]
  · rw [show s = ∅ by grind, finsetBoxSum_empty₃, hu a ha, hu b hb, box_zero]
theorem lev_coe {X : Type} [MetricSpace X] [HCone X] [Hadamard X] (n n' : X) (c : ℝ≥0) : lev n n' c = c • n := by
  simp [lev, Real.toNNReal_of_nonpos]
theorem theta_two (g : FinitaryGLZModPow p j) (a b : ℝ≥0) : Theta W ιE g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • FZ W (fE (fr g 0)) ⊞₂ b • FZ W (fE (fr g 1)) := by
  rw [Theta, boxSum_of_subset_pair zero_ne_one, (frBlk_is g 0).top, (frBlk_is g 1).top]
  · simp [lev_coe]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (lev_coe _ _ 0).trans (HCone.zero_smul _)
theorem theta_one (g : FinitaryGLZModPow p j) (a : ℝ≥0) : Theta W ιE g (Finsupp.single 0 (a : ℝ)) = a • FZ W (fE (fr g 0)) := by
  simpa using theta_two (W := W) g a 0
theorem theta_neg (g : FinitaryGLZModPow p j) (i : ℕ) : Theta W ιE g (Finsupp.single i (-1)) = (frBlk ιE g i).neg W := by
  rw [Theta, Finsupp.support_single _ (by norm_num), finsetBoxSum_singleton₂]
  simp [lev, Real.toNNReal_of_nonpos]
end LiftCone
theorem InFrameCone.mem {G : UniformVariablePoint W j} {g : FinitaryGLZModPow p j} {β} {u : W.M.F} (hu : InFrameCone G g β u) : u ∈ FrameConeClosure G g :=
  subset_closure ⟨β, hu⟩

end AbcFoundations.JetTheory
