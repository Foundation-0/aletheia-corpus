module

public import AbcConjecture.Foundations.JetTheory.Bands.FiniteLevelFibers.Defs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
open Member
namespace FinFib

def pencil (u w : Vec p) (s : OnePoint (ZMod p)) : Vec p := s.elim w fun t => u + t • w
theorem lineAt_eq (v : Vec p) : lineAt v = pencil (e p 0) (upV shE v) := funext fun s => by cases s <;> rfl
theorem vecAt_eq : vecAt = pencil (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem lineAt_e : lineAt (e p 0) = vecAt := by rw [lineAt_eq, vecAt_eq, up_e, succEmbedding_apply]
theorem vecAt_zero : vecAt ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [vecAt]
theorem apply_pencil (g : FinitaryGL p) (u w : Vec p) (s) : g.1 (pencil u w s) = pencil (g.1 u) (g.1 w) s := by
  cases s <;> simp [pencil]
theorem eStar_zero_up (v : Vec p) : eStar p 0 (upV shE v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem lineAt_ne_zero {v : Vec p} (hv : v ≠ 0) (s) : lineAt v s ≠ 0 := by
  cases s with
  | infty => exact fun h => hv (up_injective shE (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [lineAt, eStar_zero_up] using congrArg (eStar p 0) h
theorem exists_e_zero {u : Vec p} {i : ℕ} (h : eStar p i u = 1) : ∃ g : FinitaryGL p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![u] ![eStar p i] (by simp [finForm_eStar]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem exists_e_vecAt (s : OnePoint (ZMod p)) : ∃ g : FinitaryGL p, g.1 (e p 0) = vecAt s := by
  cases s with
  | infty => exact exists_e_zero (i := 1) (by simp [vecAt])
  | coe s => exact exists_e_zero (i := 0) (by simp [vecAt])
theorem exists_e_pair {u w : Vec p} {i k : ℕ} (h₁ : eStar p i u = 1) (h₂ : eStar p i w = 0) (h₃ : eStar p k u = 0)
    (h₄ : eStar p k w = 1) : ∃ g : FinitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![u, w] ![eStar p i, eStar p k] (by simp [finForm_eStar])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem reidx_lineAt (g : FinitaryGL p) (v : Vec p) (s) : (reidx p shE g).1 (lineAt v s) = lineAt (g.1 v) s := by
  rw [lineAt_eq, lineAt_eq, apply_pencil, reidx_up, reidx_e shE g (by simp)]

theorem exists_three (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem exists_dilation {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem exists_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem exists_move (s : OnePoint (ZMod p)) : ∃ (g : FinitaryGL p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : Member a) c, a.fil g (Y.F (vecAt c)) = Y.F (vecAt (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_three ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_three s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := FinitaryGL.exists_nodes h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.F_g g _ (vecAt_ne_zero c), eq, Y.F_smul r _ hr, hπ]

variable (X : Member a)
theorem reidx_f (g : FinitaryGL p) : a.fil (reidx p shE g) (X.f 0) = X.f 0 := by
  rw [f, X.F_g _ _ (e_ne_zero 0), reidx_e shE g (by simp)]
theorem reidx_h (g : FinitaryGL p) : a.fil (reidx p shE g) (X.h 0) = X.h 0 :=
  (X.H_g _ _ (finForm_eStar 0)).trans (congrArg X.H (reidx_eStar shE g (by simp)))
theorem swap_f (i k n : ℕ) : a.fil (finitarySwap p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.F_g _ _ (e_ne_zero n), finitarySwap, finitaryPerm_basis]
theorem swap_h (i k n : ℕ) : a.fil (finitarySwap p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.H_g _ _ (finForm_eStar n)).trans (congrArg X.H (coact_finitaryPerm_dualBasis _ _ n))
theorem F_lineAt_smul {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : Vec p) (s) :
    X.F (lineAt (r • v) s) = X.F (lineAt v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, lineAt, _root_.map_smul, X.F_smul r _ hr]
  | coe s => simp only [h₂, lineAt, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem swap_leg_dual {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.fil (finitarySwap p 0 1) (X.dual.leg s) = X.leg (γ • s) := by
  have form := finForm_toForm (vecAt_ne_zero s)
  have vec := toVec_ne_zero (finForm_formAt s)
  rw [leg, leg, dual_F, dual_H X (finForm_formAt s), Act.fil, mapFiltration_smul₃, mapFiltration_box₂, box_comm]
  change _ • (a.fil _ _ ⊞₂ a.fil _ _) = _
  rw [X.F_g _ _ vec, X.H_g _ _ form]
  have he (n) : (finitarySwap p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := finitaryPerm_basis _ _ n
  have hs (n) : eStar p n ∘ₗ (finitarySwap p 0 1).1.symm.toLinearMap = eStar p (Equiv.swap 0 1 n) := coact_finitaryPerm_dualBasis _ _ n
  cases s with
  | infty => simp [h₁, vecAt, formAt, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (eStar p 1) h
    have vec : toVec (formAt (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← toVec_toForm ne, toForm_add, toForm_smul, toForm_smul, toForm_e, toForm_e, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.F_smul (-1) (vecAt _) neg, ← X.H_smul (-1) (formAt _) neg]
    simp [vecAt, formAt, he, hs, toForm_add, toForm_smul, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem l_keeps_f (i : ℕ) : X.KeepsAt 0 (X.f i) := by
  refine X.compatible_self.keepsF (finForm_eStar 0) (by simp) (e_ne_zero i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem l_keeps_h (i : ℕ) : X.KeepsAt 0 (X.h i) := by
  refine X.compatible_self.keepsH (finForm_eStar 0) (by simp) (finForm_eStar i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem l_par_f (i : ℕ) : Par (X.f 0) (X.h 0) (X.f i) := (X.opp.keeps_iff _).1 (l_keeps_f X i)
theorem l_par_h (i : ℕ) : Par (X.f 0) (X.h 0) (X.h i) := (X.opp.keeps_iff _).1 (l_keeps_h X i)
theorem l_keeps_V : X.KeepsAt 0 X.V := (X.opp.keeps_iff _).2 (Par.box X.opp (l_par_f X 0) (l_par_f X 1))
theorem l_keeps_V' : X.KeepsAt 0 X.V' := (X.opp.keeps_iff _).2 (Par.box X.opp (l_par_h X 0) (l_par_h X 1))
theorem V_keeps_F (s) : Fil.Keeps X.V X.V' (X.F (vecAt s)) := (X.compatible_self.V_keeps_leg s).2.1
theorem V_par_f : Par X.V X.V' (X.f 0) := by
  have := V_keeps_F X (0 : ZMod p)
  rw [vecAt_zero] at this
  exact (X.opp_V.keeps_iff _).1 this
theorem V_par_h : Par X.V X.V' (X.h 0) := (X.opp_V.keeps_iff _).1 (X.compatible_self.V_keeps_leg OnePoint.infty).2.2
theorem f_one_eq : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [box_comm, V, box_comm (X.f 0), Par.cancel X.opp (l_par_f X 1)]
theorem h_one_eq : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [box_comm, V', box_comm (X.h 0), Par.cancel ((box_comm _ _).trans X.opp) (l_par_h X 1).symm]
theorem inner_V_leg_eq_zero (s) : ip X.V (X.leg s) = 0 := by
  have par (s) : Par X.V X.V' (X.leg s) := (X.opp_V.keeps_iff _).1 (X.compatible_self.V_keeps_leg s).1
  have pair {s t} (h : s ≠ t) : ip X.V (X.leg s) + ip X.V (X.leg t) = 0 := by
    rw [← Par.inner_box_left_of_parallel X.opp_V (par s) (par t), show X.leg s ⊞₂ X.leg t = 0 from X.leg_opp h, coneInner_zero_right]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_three s
  linarith [pair h₁, pair h₂, pair h₃]
theorem inner_F_V_eq_norm_sq (s) : ip (X.F (vecAt s)) X.V = nrm (X.f 0) ^ 2 := by
  have par : Par X.V X.V' (X.leg s) := (X.opp_V.keeps_iff _).1 (X.compatible_self.V_keeps_leg s).1
  have nrmV : nrm X.V ^ 2 = 2 * nrm (X.f 0) ^ 2 := by
    rw [V, nrm_box_sq, X.inner_F_F_eq_zero, X.nrm_F (e_ne_zero 1)]; ring
  rw [← (X.leg_box_V s).1, coneInner_comm, Par.inner_box_left_of_parallel X.opp_V par ((par_self X.opp_V).smul _), inner_V_leg_eq_zero,
    coneInner_smul_right, coneInner_self, nrmV]
  push_cast; ring
theorem inner_F_f_two_eq_zero (s) : ip (X.F (vecAt s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : FinitaryGL p, g.1 (e p 0) = vecAt s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact exists_e_pair (i := 1) (k := 2) (by simp [vecAt]) (by simp) (by simp [vecAt]) (by simp)
    | coe s => exact exists_e_pair (i := 0) (k := 2) (by simp [vecAt]) (by simp) (by simp [vecAt]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.F_g _ _ (e_ne_zero 0), ← X.F_g _ _ (e_ne_zero 1), Act.fil, Act.fil, inner_mapFiltration₂, X.inner_F_F_eq_zero]
theorem inner_F_h_two_eq_zero (s) : ip (X.F (vecAt s)) (X.h 2) = 0 := by
  classical
  rw [h, X.compatible_self.inner_line_hyperplane (finForm_eStar 2) (vecAt_ne_zero s), ite_eq_left (by cases s <;> simp [vecAt])]

end FinFib
end AbcFoundations.JetTheory
