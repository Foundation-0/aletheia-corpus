module

public import AbcConjecture.Foundations.JetTheory.Bands.MemberOperations
public import AbcConjecture.Foundations.Preliminaries.Filtrations.ParallelSets

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FlatFamily
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : Act Γ M) (g : Γ)
theorem act_isometry : Isometry (a.fil g) := isometry_mapFiltration₃ _ _
theorem inner_act_act (x y : M.F) : ip (a.fil g x) (a.fil g y) = ip x y := inner_mapFiltration₂ _ _ x y
theorem act_nrm (x : M.F) : nrm (a.fil g x) = nrm x := norm_mapFiltration₂ _ _ x
theorem act_box (x y : M.F) : a.fil g (x ⊞₂ y) = a.fil g x ⊞₂ a.fil g y := mapFiltration_box₂ _ _ x y
theorem act_smul (t : ℝ≥0) (x : M.F) : a.fil g (t • x) = t • a.fil g x := mapFiltration_smul₃ _ _ t x
theorem act_mean (x : M.F) : (a.fil g x).mean = x.mean := mean_mapFiltration₂ _ _ x
theorem act_keeps {x y z : M.F} (h : Fil.Keeps x y z) : Fil.Keeps (a.fil g x) (a.fil g y) (a.fil g z) :=
  (keeps_mapFiltration_iff _ _).2 h
end Action

theorem exists_frame₁ {v : Vec p} {ψ : Form p} (hψ : FinForm p ψ) (h : ψ v = 1) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = v ∧ coact g (eStar p 0) = ψ := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![v] ![ψ] (by simpa using hψ) (by simpa using h)
  exact ⟨g, hg 0⟩
theorem exists_form {v : Vec p} (hv : v ≠ 0) : ∃ ψ : Form p, FinForm p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := exists_dual_forms ![v] (by simpa using hv)
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem exists_move {v : Vec p} (hv : v ≠ 0) : ∃ g : FinitaryGL p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := exists_form hv
  exact (exists_frame₁ hψ h).imp fun _ hg => hg.1
theorem exists_pair {u v : Vec p} {φ ψ : Form p} (hφ : FinForm p φ) (hψ : FinForm p ψ) (h₁ : φ u = 1)
    (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ coact g (eStar p 1) = ψ := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![u, v] ![φ, ψ] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
theorem exists_frame₂ {j v : Vec p} {ψ : Form p} (hj : j ≠ 0) (hψ : FinForm p ψ) (h0 : ψ j = 0) (h : ψ v = 1) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ coact g (eStar p 1) = ψ := by
  obtain ⟨φ, hφ, h₁⟩ := exists_form hj
  have h₂ : (φ - φ v • ψ) j = 1 := by simp [h₁, h0]
  refine exists_pair (φ := φ - φ v • ψ) ⟨fun h₃ => by simp [h₃] at h₂, ?_⟩ hψ h₂ (by simp [h]) h0 h
  filter_upwards [hφ.2, hψ.2] with n h₄ h₅
  simp [h₄, h₅]
theorem exists_move_nodes {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = vecAt s ∧ g.1 (e p 1) = vecAt t := by
  have h₁ : formAt t (vecAt s) ≠ 0 := fun h₀ => h (formAt_vecAt.1 h₀).symm
  have h₂ : formAt s (vecAt t) ≠ 0 := fun h₀ => h (formAt_vecAt.1 h₀)
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_pair (u := vecAt s) (v := vecAt t)
    ((finForm_formAt t).smul (inv_ne_zero h₁)) ((finForm_formAt s).smul (inv_ne_zero h₂))
    (by simp [h₁]) (by simp [formAt_vecAt]) (by simp [formAt_vecAt]) (by simp [h₂])
  exact ⟨g, hg₀, hg₁⟩
theorem up_ne_zero (ι : ℕ ↪ ℕ) {v : Vec p} (hv : v ≠ 0) : upV ι v ≠ 0 :=
  fun h => hv (up_injective ι (h.trans (map_zero _).symm))
theorem ne_zero_of_form {v : Vec p} {ψ : Form p} (h : ψ v ≠ 0) : v ≠ 0 := fun h₀ => h (by rw [h₀, map_zero])
theorem zero_notMem_range_sh : 0 ∉ Set.range shE := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn
@[simp] theorem finitarySwap_basis (i j n : ℕ) : (finitarySwap p i j).1 (e p n) = e p (Equiv.swap i j n) := finitaryPerm_basis _ _ n
@[simp] theorem coact_finitarySwap_dualBasis (i j n : ℕ) : coact (finitarySwap p i j) (eStar p n) = eStar p (Equiv.swap i j n) :=
  coact_finitaryPerm_dualBasis _ _ n

variable {a : Act (FinitaryGL p) M} (G : Member a)
theorem sh_F (g : FinitaryGL p) {v} (hv : v ≠ 0) : a.fil (reidx p shE g) (G.F (upV shE v)) = G.F (upV shE (g.1 v)) := by
  rw [G.F_g _ _ (up_ne_zero shE hv), reidx_up]
theorem sh_H (g : FinitaryGL p) {ψ} (hψ : FinForm p ψ) :
    a.fil (reidx p shE g) (G.H (upF shE ψ)) = G.H (upF shE (coact g ψ)) := by
  rw [G.H_g _ _ (hψ.upF shE), ← coact_reindex_extendForm]
theorem sh_f (g : FinitaryGL p) (i : ℕ) : a.fil (reidx p shE g) (G.f (i + 1)) = G.F (upV shE (g.1 (e p i))) := by
  rw [← sh_F G g (e_ne_zero i), up_e, succEmbedding_apply]
theorem sh_h (g : FinitaryGL p) (i : ℕ) : a.fil (reidx p shE g) (G.h (i + 1)) = G.H (upF shE (coact g (eStar p i))) := by
  rw [← sh_H G g (finForm_eStar i), extendForm_dualBasis, succEmbedding_apply]
theorem sh_f_zero (g : FinitaryGL p) : a.fil (reidx p shE g) (G.f 0) = G.f 0 := by
  rw [G.F_g _ _ (e_ne_zero 0), reidx_e shE g zero_notMem_range_sh]
theorem sh_h_zero (g : FinitaryGL p) : a.fil (reidx p shE g) (G.h 0) = G.h 0 :=
  (G.H_g _ _ (finForm_eStar 0)).trans (congrArg G.H (reidx_eStar shE g zero_notMem_range_sh))
theorem opp_at (i : ℕ) : Fil.Opp (G.f i) (G.h i) := G.opp' (finForm_eStar i) (by simp)
theorem opp_up {v : Vec p} {ψ : Form p} (hψ : FinForm p ψ) (h : ψ v ≠ 0) :
    Fil.Opp (G.F (upV shE v)) (G.H (upF shE ψ)) := G.opp' (hψ.upF shE) (by rwa [extendForm_extendVec])
theorem F_up_norm {v : Vec p} {ψ : Form p} (h : ψ v ≠ 0) : G.F (upV shE ((ψ v)⁻¹ • v)) = G.F (upV shE v) := by
  rw [_root_.map_smul, G.F_smul _ _ (inv_ne_zero h)]
theorem keepsAt_f {i j : ℕ} (h : i ≠ j) : G.KeepsAt i (G.f j) :=
  G.compatible_self.keepsF (finForm_eStar i) (by simp) (e_ne_zero j) (.inl (by simp [h]))
theorem _root_.AbcFoundations.JetTheory.Member.Compat.keepsAt_h {X : Member a} (hc : X.Compat G) {i j : ℕ} (h : j ≠ i) :
    G.KeepsAt i (X.h j) := hc.keepsH (finForm_eStar i) (by simp) (finForm_eStar j) (.inl (by simp [h]))

theorem inner_eq_zero_of_frame (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.KeepsAt (ι i) ξ)
    (ht : ∀ i, ip ξ (G.h (ι i)) = t) : t = 0 := by
  have h₁ : t ≤ 0 := nonpos_of_norm_partialSum_sq_le (ξ := ξ) (fun n => (G.norm_iteratedBox_f_h_sq ι n).2.le) fun i => by
    rw [coneInner_comm, ht]
  have h₂ : -t ≤ 0 := nonpos_of_norm_partialSum_sq_le (ξ := ξ) (fun n => (G.norm_iteratedBox_f_h_sq ι n).1.le) fun i => by
    rw [coneInner_comm, ← ht i, (opp_at G (ι i)).inner_eq_neg_inner (hk i), neg_neg]
  linarith

end AbcFoundations.JetTheory.FlatFamily
