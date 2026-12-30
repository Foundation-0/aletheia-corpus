module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.Curve
public import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
open Member
namespace FinFib

def fibAt (X : Member a) (j : ℕ) (c : Cells M) (v : Vec p) : M.F :=
  (cAll fun s => X.F (lineAt v s)).curveFiltrationGradedFiber j (0 : K) c
structure Fine (X : Member a) (j : ℕ) (c : Cells M) (η : ℝ) : Prop where
  inv : ∀ g, a.fil (reidx p shE g) c.z = c.z ∧ a.fil (reidx p shE g) c.z' = c.z'
  keeps : ∀ x, X.KeepsAt 0 x → Fil.Keeps c.z c.z' x
  near : dist (((Lev.frob K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  near' : dist (((Lev.frob K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem cells_congr₂ {n n' m m' : M.F} (h : Fil.Opp n n') (h' : Fil.Opp m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    cell₃ p h j θ ϱ = cell₃ p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem fine_cells (hM : M.mass = 1) (X : Member a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    Fine X j (cell₃ p X.opp j θ ϱ) (dist (X.f 0) ((X.f 0).clip ϱ) + 2 / p ^ j) := by
  have Q : (Lev.frob K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => cells_keeps X.opp j θ ϱ, ?_, ?_⟩
  · have opp := (opp_mapFiltration_iff (a.hom (reidx p shE g)) (a.lg _ Unit)).2 X.opp
    have h := cells_hom (p := p) X.opp j θ ϱ _ _ opp
    rw [cells_congr₂ (p := p) opp X.opp (reidx_f X g) (reidx_h X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (dist_cells_le X.opp j θ ϱ hM hθ).1
  · rw [Q]; exact (dist_cells_le X.opp j θ ϱ hM hθ).2

variable (X : Member a) (j : ℕ) (c : Cells M)
theorem fibAt_e : fibAt X j c (e p 0) = (cAll fun s => X.F (vecAt s)).curveFiltrationGradedFiber j (0 : K) c := by rw [fibAt, lineAt_e]
theorem nrm_lineStar : nrm X.lineStar = sR fun s => X.F (vecAt s) := rfl
theorem fibAt_smul {r : ZMod p} (hr : r ≠ 0) (v : Vec p) : fibAt X j c (r • v) = fibAt X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := exists_dilation hr
  simp only [fibAt, F_lineAt_smul X hr h₁ h₂]
  rw [← rat_zero (p := p), gradedFiber_rationalCurve_mobius (fun s => X.F (lineAt v s)), h₂, mul_zero]
theorem law_fibAt : (fibAt X j c (e p 0)).law = X.lineStar.law := by rw [fibAt_e, law_gradedFiber_rationalCurve, lineStar]
theorem nrm_fibAt : nrm (fibAt X j c (e p 0)) = nrm X.lineStar := by rw [fibAt_e, norm_gradedFiber_rationalCurve, nrm_lineStar]
theorem mean_fibAt : (fibAt X j c (e p 0)).mean = 0 := by
  rw [Fil.mean, law_fibAt, ← Fil.mean, lineStar, mean_hAll]
  exact Finset.sum_eq_zero fun s _ => X.mean_F (vecAt_ne_zero s)
theorem tail_fibAt (A : ℝ≥0) : dist (fibAt X j c (e p 0)) ((fibAt X j c (e p 0)).clip A) =
    dist X.lineStar (X.lineStar.clip A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Fil.dist_clip_sq, Fil.dist_clip_sq, law_fibAt]
theorem stable_cells (θ : ℝ) (ϱ : ℕ) (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) {n n' : N.F} (hn : Fil.Opp n n')
    (hk : ∀ x, Fil.Keeps n n' (FiniteLengthSystem.mapFiltration₂ φ hφ x)) : ∑ s, ip (FiniteLengthSystem.mapFiltration₂ φ hφ (X.F (vecAt s))) n ≤
      ip (FiniteLengthSystem.mapFiltration₂ φ hφ (fibAt X j (cell₃ p X.opp j θ ϱ) (e p 0))) n := by
  have opp := (opp_mapFiltration_iff φ hφ).2 X.opp
  obtain ⟨hz, hz'⟩ := cells_hom (p := p) X.opp j θ ϱ φ hφ opp
  rw [fibAt_e, gradedFiber_rationalCurve_hom _ _ _ _ φ hφ _ hz hz']
  exact sum_inner_le_inner_gradedFiber _ _ _ (cells_keeps opp j θ ϱ (keeps_symm opp hn (hk _) (hk _)).1)

namespace Fine
variable {X j c} {η : ℝ} (h : Fine X j c η)
include h
theorem fibAt_g (g : FinitaryGL p) {v : Vec p} (hv : v ≠ 0) :
    a.fil (reidx p shE g) (fibAt X j c v) = fibAt X j c (g.1 v) := by
  rw [fibAt, Act.fil, gradedFiber_rationalCurve_hom _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, fibAt]
  congr 2
  funext s
  exact (X.F_g _ _ (lineAt_ne_zero hv s)).trans (congrArg X.F (reidx_lineAt g v s))
theorem pos {Z : M.F} (hZ : X.KeepsAt 0 Z) : ∑ s, ip (X.F (vecAt s)) Z ≤ ip (fibAt X j c (e p 0)) Z := by
  rw [fibAt_e]; exact sum_inner_le_inner_gradedFiber _ _ _ (h.keeps Z hZ)
theorem inner_fibAt_V_and_par : ip (fibAt X j c (e p 0)) X.V = (p + 1) * nrm (X.f 0) ^ 2 ∧ Par X.V X.V' (fibAt X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := inner_gradedFiber_level_eq_sum j (0 : K) X.opp_V (V_keeps_F X) (h.keeps _ (l_keeps_V X))
    (h.keeps _ (l_keeps_V' X))
  rw [← fibAt_e] at eq par
  simp only [inner_F_V_eq_norm_sq, sum_nodes_const] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem defect_le {y : M.F} (hy : Fil.Keeps c.z c.z' y) : defect (X.f 0) (X.h 0) y ≤ 2 * η * nrm y := by
  set δ := ((Lev.frob K p).Q j)⁻¹
  have par : Par (δ • c.z) (δ • c.z') y := Par.smul_left ((c.opp.keeps_iff y).1 hy) δ
  have h₁ := (product_sub_product_le y _ _).trans (mul_le_mul_of_nonneg_left h.near (nrm_nonneg y))
  have h₂ := (product_sub_product_le y _ _).trans (mul_le_mul_of_nonneg_left h.near' (nrm_nonneg y))
  rw [Par] at par
  rw [defect]; linarith
theorem defect_zero : defect (X.f 0) (X.h 0) (fibAt X j c (e p 0)) ≤ 2 * η * nrm X.lineStar := by
  rw [← nrm_fibAt X j c]; exact h.defect_le (CurveFiltration.keeps_curveFiltrationGradedFiber _ _ _ _)
theorem inner_fibAt_f_one : ip (fibAt X j c (e p 0)) (X.f 1) =
    ip (fibAt X j c (e p 0)) (X.h 0) + (p + 1) * nrm (X.f 0) ^ 2 := by
  rw [f_one_eq, Par.inner_box_of_parallel X.opp_V (V_par_h X) h.inner_fibAt_V_and_par.2, h.inner_fibAt_V_and_par.1]
theorem defect_one :
    defect (X.f 1) (X.h 1) (fibAt X j c (e p 0)) = defect (X.f 0) (X.h 0) (fibAt X j c (e p 0)) := by
  have par := h.inner_fibAt_V_and_par.2
  rw [defect, defect, h.inner_fibAt_f_one, h_one_eq,
    Par.inner_box_of_parallel ((box_comm _ _).trans X.opp_V) (V_par_f X).symm par.symm, ← h.inner_fibAt_V_and_par.1]
  rw [Par] at par
  linarith
theorem defect_two : defect (X.f 2) (X.h 2) (fibAt X j c (e p 0)) ≤ 0 := by
  have h₁ := h.pos (l_keeps_f X 2)
  have h₂ := h.pos (l_keeps_h X 2)
  simp only [inner_F_f_two_eq_zero, inner_F_h_two_eq_zero, Finset.sum_const_zero] at h₁ h₂
  rw [defect]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem nonneg : 0 ≤ η := dist_nonneg.trans h.near
theorem kept (i : ℕ) (hi : i ≤ 2) : defect (X.f i) (X.h i) (fibAt X j c (e p 0)) ≤ 2 * η * nrm X.lineStar := by
  have := h.nonneg
  have := nrm_nonneg X.lineStar
  interval_cases i
  · exact h.defect_zero
  · exact h.defect_one.trans_le h.defect_zero
  · exact h.defect_two.trans (by positivity)
theorem abs_inner_fibAt_add_sub_le : |ip (fibAt X j c (e p 0)) (X.f 0) + ip (fibAt X j c (e p 0)) (X.f 1) - (p + 1) * nrm (X.f 0) ^ 2| ≤
    2 * η * nrm X.lineStar := by
  have h₁ := h.defect_zero
  have h₂ := X.opp.ip_add_ip_nonpos (fibAt X j c (e p 0))
  rw [defect] at h₁
  rw [h.inner_fibAt_f_one, abs_le]
  constructor <;> linarith
end Fine

theorem con_node (Y : Member a) (s : OnePoint (ZMod p)) :
    CurveFiltration.con (rat p s) (Y.F (vecAt s)) (cAll fun s => X.F (vecAt s)) =
      CurveFiltration.con (0 : K) (Y.f 0) (cAll fun s => X.F (vecAt s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := exists_move (a := a) s
  have curve : (cAll fun s => X.F (vecAt s)).hom (a.hom g) (a.lg g Unit) =
      (cAll fun s => X.F (vecAt s)).filtrationMobius (γ.map (algebraMap (ZMod p) K)) := by
    rw [← cAll_hom, ← rationalCurve_mobius]
    exact congrArg cAll (funext (hg X))
  have label : FiniteLengthSystem.mapFiltration₂ (a.hom g) (a.lg g Unit) (Y.f 0) = Y.F (vecAt s) := by
    rw [← h₀, ← hg Y, vecAt_zero, Act.fil]
  rw [← CurveFiltration.con_hom _ (0 : K) (Y.f 0) (a.hom g) (a.lg g Unit), curve, label, (CurveFiltration.mobius_spec _ 0 _ _ _).2.2,
    ← rat_zero (p := p), ← rat_smul, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem dist_node {Y : Member a} (hY : X.KeepsAt 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (vecAt s)) (Y.F (vecAt s)) = nrm (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := exists_e_vecAt s
  have opp : X.h 0 ⊞₂ X.f 0 = 0 := (box_comm _ _).trans X.opp
  rw [← hg, ← X.F_g g _ (e_ne_zero 0), ← Y.F_g g _ (e_ne_zero 0), Act.fil, Act.fil, (isometry_mapFiltration₃ _ _).dist_eq,
    ← Par.dist_box opp (l_par_f X 0).symm (Par.symm ((X.opp.keeps_iff _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.opp, nrm]
variable {X j c} in
theorem Fine.var {η : ℝ} (h : Fine X j c η) {Y : Member a} (hY : X.KeepsAt 0 (Y.f 0)) :
    Y.theta ≤ X.theta + 2 * (p + 1) * ip (fibAt X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * nrm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * nrm X.lineStar := by
  set ξ : StrongCurve₂ p M := cAll fun s => X.F (vecAt s)
  set δ := ((Lev.frob K p).Q j)⁻¹
  have env := ((isHarderNarasimhan_rationalNodeCurve fun s => X.F (vecAt s)).env (isHarderNarasimhan_rationalNodeCurve fun s => Y.F (vecAt s))).2
  simp only [Deg_onRat, sum_rationalNodes, onRat_rat, con_node, dist_node X hY, sum_nodes_const, nrm_cAll] at env
  have S := nrm_nonneg X.lineStar
  have h7 := ξ.contact_sub_le_inner_curveFiltrationGradedFiber j (0 : K) c (Y.f 0)
  rw [degen_fil_eq c (h.keeps _ hY), ← fibAt_e, coneInner_comm] at h7
  have lip := ξ.con_lip (0 : K) (δ • c.z) (X.f 0)
  rw [nrm_cAll, ← nrm_lineStar] at lip
  have lip' := product_sub_product_le (fibAt X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := dist_box (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [nrm_fibAt] at lip'
  have con : CurveFiltration.con (0 : K) (Y.f 0) ξ - CurveFiltration.con (0 : K) (X.f 0) ξ ≤
      ip (fibAt X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * nrm X.lineStar := by
    nlinarith [mul_le_mul_of_nonneg_right h.near S, mul_le_mul_of_nonneg_left (box.trans h.near') S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [theta, theta, nrm_lineStar Y, nrm_lineStar X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end FinFib
end AbcFoundations.JetTheory
