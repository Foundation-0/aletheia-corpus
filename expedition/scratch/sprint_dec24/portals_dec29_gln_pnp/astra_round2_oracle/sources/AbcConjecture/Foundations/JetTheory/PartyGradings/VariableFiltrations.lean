module

public import AbcConjecture.Foundations.JetTheory.PartyGradings.Defs
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ : Type}

theorem Loc.exists_on {Z : NameSampleSpace → Γ} (h : Loc Z) : ∃ I, Var.IsVariableOn (Setoid.ker Z) I :=
  h.imp fun _ => dependsOn_iff_on.1
theorem ker_le_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : FunOf Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem ker_pair (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : Setoid.ker (pair Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem ent_ker {Z : NameSampleSpace → Γ} {I : Finset Name} (h : Var.IsVariableOn (Setoid.ker Z) I) : ent I (Setoid.ker Z) = H Z :=
  (H_eq_ent (dependsOn_iff_on.2 h)).symm
theorem g_F (g : Ren) {x : LeveledPartitionParty Name} (h : x.Plus) : g • W.F x = W.F (x.move g.1) := W.mv_F g h

theorem plus_F {Z : NameSampleSpace → Γ} (h : Loc Z) : (LeveledPartitionParty.F (Setoid.ker Z)).Plus := h.exists_on.imp fun _ => LeveledPartitionParty.isOn_F
theorem smul_varFiltration (g : Ren) {Z : NameSampleSpace → Γ} (h : Loc Z) : g • FZ W Z = FZ W (variableMap₂ g Z) := by
  rw [FZ, FZ, g_F g (plus_F h), LeveledPartitionParty.move_F, ker_varMove]
theorem varFiltration_congr {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : FunOf Z Z') (h' : FunOf Z' Z) : FZ W Z = FZ W Z' := by
  rw [FZ, FZ, le_antisymm (ker_le_of_funOf h') (ker_le_of_funOf h)]
theorem fix_varFiltration {Z : NameSampleSpace → Γ} (h : Loc Z) : Fix Z (FZ W Z) := fun g hg => by rw [smul_varFiltration g h, hg]
theorem equivariant_varFiltration [Fintype Γ] : Eqv (FZ W : (NameSampleSpace → Γ) → W.M.F) := fun g _ hE => smul_varFiltration g hE.1
theorem varFiltration_const (c : Γ) : FZ W (fun _ => c) = 0 := by
  rw [FZ, show Setoid.ker (fun _ : NameSampleSpace => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.F_zero
private theorem norm_F_sq {Z : NameSampleSpace → Γ} (h : Loc Z) : (LeveledPartitionParty.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.exists_on
  rw [(LeveledPartitionParty.isOn_F hI).norm_sq, (LeveledPartitionParty.oneChain_F hI le_rfl).2, ent_ker hI]
theorem law_varFiltration {Z : NameSampleSpace → Γ} (h : Loc Z) : (FZ W Z).law = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine Fil.law_unique _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (LeveledPartitionParty.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [FZ, FiniteLengthSystem.val_eq_length, W.length_step_of_plus (plus_F h), normalTail, ← norm_F_sq h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem norm_sq_varFiltration {Z : NameSampleSpace → Γ} (h : Loc Z) : nrm (FZ W Z) ^ 2 = H Z := by
  rw [FZ, (W.mean_F (plus_F h)).2, norm_F_sq h]
theorem inner_FZ_eq_entropy_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : FunOf Z' Z) :
    ip (FZ W Z) (FZ W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.exists_on
  have chain := LeveledPartitionParty.oneChain_F hI (ker_le_of_funOf h')
  rw [FZ, FZ, W.inner_eq_entropyInner_of_oneChain chain.1, chain.2, ent_ker (hI.trans (ker_le_of_funOf h'))]
theorem dist_sq_varFiltration_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : FunOf Z' Z) :
    dist (FZ W Z) (FZ W Z') ^ 2 = H Z - H Z' := by
  rw [dist_sq_eq, norm_sq_varFiltration h, norm_sq_varFiltration (h.funOf h'), inner_FZ_eq_entropy_of_funOf h h']
  ring
theorem dist_varFiltration_le {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (FZ W Z) (FZ W Z') ≤ √(H (pair Z Z') - H Z') + √(H (pair Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.pair h').exists_on
  have h₁ : Var.IsVariableOn (Setoid.ker Z) I := hI.trans ((ker_pair Z Z').le.trans inf_le_left)
  have h₂ : Var.IsVariableOn (Setoid.ker Z') I := hI.trans ((ker_pair Z Z').le.trans inf_le_right)
  rw [← ent_ker hI, ← ent_ker h₁, ← ent_ker h₂, ker_pair]
  exact W.dist_F_le h₁ h₂
theorem varFiltration_pair {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') :
    FZ W (pair Z Z') = FZ W Z ⊞₂ FZ W Z' ∧ ip (FZ W Z) (FZ W Z') = 0 := by
  have loc := h.1.pair h.2.1
  obtain ⟨I, hI⟩ := loc.exists_on
  have h₁ : Var.IsVariableOn (Setoid.ker Z) I := hI.trans ((ker_pair Z Z').le.trans inf_le_left)
  have h₂ : Var.IsVariableOn (Setoid.ker Z') I := hI.trans ((ker_pair Z Z').le.trans inf_le_right)
  have orth : ip (FZ W Z) (FZ W Z') = 0 := by
    have sq : dist (FZ W Z) (FZ W Z') ^ 2 = _ := W.dist_F_sq h₁ h₂
      (.inr (.inr (by rw [← ker_pair, ent_ker hI, ent_ker h₁, ent_ker h₂, h.H])))
    rw [← ker_pair, ent_ker hI, ent_ker h₁, ent_ker h₂, h.H, dist_sq_eq, norm_sq_varFiltration h.1, norm_sq_varFiltration h.2.1] at sq
    linarith
  have sum : nrm (FZ W Z ⊞₂ FZ W Z') ^ 2 = H Z + H Z' := by
    rw [nrm_box_sq, norm_sq_varFiltration h.1, norm_sq_varFiltration h.2.1, orth, mul_zero, add_zero]
  refine ⟨eq_box ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_) ?_, orth⟩
  · rw [sum, norm_sq_varFiltration loc, h.H]
  · rw [sum, inner_FZ_eq_entropy_of_funOf loc fun _ _ e => congrArg Prod.fst e, inner_FZ_eq_entropy_of_funOf loc fun _ _ e => congrArg Prod.snd e]

theorem g_mean (g : Ren) (y : W.M.F) : (g • y).law = y.law ∧ (g • y).mean = y.mean :=
  ⟨Fil.law_mapVal _ (W.act_length g Unit) (W.act.hom g).app_top y, W.mean_mv g y⟩
theorem g_keeps (g : Ren) {n n' y : W.M.F} (h : Fil.Keeps n n' y) : Fil.Keeps (g • n) (g • n') (g • y) := fun a => by
  have ind : Fil.ind ((g • y).step a) = g • Fil.ind (y.step a) :=
    (Fil.mapVal_ind _ (W.act_length g Unit) (W.act.hom g).app_top _).symm
  rw [Fil.KeepsSub, ind, inner_smul_invariant, inner_smul_invariant]
  exact h a
theorem g_opp (g : Ren) {n n' : W.M.F} (h : Fil.Opp n n') : Fil.Opp (g • n) (g • n') := by
  rw [Fil.Opp, ← g_box, h, g_zero]

end AbcFoundations.JetTheory
