module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.StarFibers
import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
open Member
namespace FinFib
variable (X : Member a)

def planeLabel (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (upV shE (vecAt i) + r • e p 0)
def starAt (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (planeLabel X i)
def offAt (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (planeLabel X OnePoint.infty r') fun s => planeLabel X s (r + s * r')

section Labels
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem nrm_planeLabel (i r) : nrm (planeLabel X i r) = nrm (X.f 0) := by
  refine X.nrm_F fun h => ?_
  cases i with
  | infty => simpa [vecAt] using congrArg (eStar p 2) h
  | coe s => simpa [vecAt] using congrArg (eStar p 1) h
theorem exists_starAt_eq : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, starAt X (X.f 0) i = fun t => X.F (lineAt (vecAt i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_inversion (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, starAt, lineAt]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, starAt, lineAt, planeLabel]
    · rw [h₃ t ht, ← X.F_smul t _ ht]
      simp [starAt, lineAt, planeLabel, smul_inv_smul₀ ht, add_comm]
theorem offAt_eq (r r' : ZMod p) :
    offAt X r r' = fun t => X.F (pencil (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [offAt, planeLabel, pencil, vecAt]
  | coe t =>
    simp only [offAt, planeLabel, pencil, vecAt, OnePoint.elim_some, map_add, _root_.map_smul, up_e, succEmbedding_apply]
    congr 1
    module
theorem sum_dist_starAt (y y' : M.F) (i) : ∑ t, dist (starAt X y i t) (starAt X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end Labels

theorem sR_pencil (g : FinitaryGL p) : sR (fun s => X.F (pencil (g.1 (e p 0)) (g.1 (e p 1)) s)) = nrm X.lineStar := by
  rw [nrm_lineStar, ← sR_hom (fun s => X.F (vecAt s)) (a.hom g) (a.lg g Unit)]
  refine congrArg sR (funext fun s => ?_)
  rw [← apply_pencil, ← vecAt_eq, ← X.F_g g _ (vecAt_ne_zero s), Act.fil]
theorem sR_offAt (r r' : ZMod p) : sR (offAt X r r') = nrm X.lineStar := by
  obtain ⟨g, h₁, h₂⟩ := exists_e_pair (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [offAt_eq, ← h₁, ← h₂, sR_pencil]

namespace Fine
variable {X} {j : ℕ} {c : Cells M} {η : ℝ} (h : Fine X j c η)
include h
theorem nrm_vecAt (i) : nrm (fibAt X j c (vecAt i)) = nrm X.lineStar := by
  obtain ⟨g, hg⟩ := exists_e_vecAt i
  rw [← hg, ← h.fibAt_g g (e_ne_zero 0), Act.fil, norm_mapFiltration₂, nrm_fibAt]
theorem le_sR_starAt (i) : nrm X.lineStar - η ≤ sR (starAt X (((Lev.frob K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := exists_starAt_eq X
  have lip := sR_le_add_sum (starAt X (X.f 0) i) (starAt X (((Lev.frob K p).Q j)⁻¹ • c.z) i)
  rw [sum_dist_starAt, dist_comm, eq, mobius_harderNarasimhanNorm_comp_smul fun s => X.F (lineAt (vecAt i) s), ← norm_gradedFiber_rationalCurve _ j (0 : K) c,
    ← fibAt, h.nrm_vecAt] at lip
  linarith [h.near]
theorem dist_gradedFiber_starAt_le (i) : dist ((cAll (starAt X (((Lev.frob K p).Q j)⁻¹ • c.z) i)).curveFiltrationGradedFiber j OnePoint.infty c)
    (fibAt X j c (vecAt i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := exists_starAt_eq X
  have fib : fibAt X j c (vecAt i) = (cAll (starAt X (X.f 0) i)).curveFiltrationGradedFiber j OnePoint.infty c := by
    rw [eq, ← rat_infty (p := p), gradedFiber_rationalCurve_mobius fun s => X.F (lineAt (vecAt i) s), hγ, rat_zero, fibAt]
  rw [fib]
  exact (CurveFiltration.dist_gradedFiber_le ..).trans ((dist_cAll_le ..).trans ((sum_dist_starAt ..).trans_le h.near))
theorem theta_le : nrm (hAll (fun i => (cAll (starAt X (((Lev.frob K p).Q j)⁻¹ • c.z) i)).curveFiltrationGradedFiber j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((Lev.frob K p).Q j)⁻¹ • c.z') ≤
    sR (fun s => fibAt X j c (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((Lev.frob K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (cAll (starAt X (δ • c.z) i)).curveFiltrationGradedFiber j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have opp : Fil.Opp (δ • c.z') (δ • c.z) := opp_smul ((box_comm _ _).trans c.opp) δ
  have keeps (i) : Fil.Keeps (δ • c.z') (δ • c.z) (H i) :=
    (opp.keeps_iff _).2 (Par.smul_left (Par.symm ((c.opp.keeps_iff _).1 (CurveFiltration.keeps_curveFiltrationGradedFiber _ _ _ _))) δ)
  have near (i) : dist (H i ⊞₂ t • δ • c.z') (fibAt X j c (vecAt i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (dist_box ..).trans (add_le_add (h.dist_gradedFiber_starAt_le i) ?_)
    rw [HCone.dist_smul]
    exact mul_le_mul_of_nonneg_left h.near' t.2
  have keep := hAll_keep H opp keeps t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← sR]
  refine (sR_le_add_sum _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => near i).trans_eq ?_))
  rw [sum_nodes_const, mul_add, ← mul_assoc, ht']; ring
theorem sR_labels_le : sR (fun s => fibAt X j c (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * nrm X.lineStar + p * nrm (X.f 0) := by
  have label (s) : nrm (fibAt X j c (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      nrm X.lineStar + p / (p + 1) * nrm (X.f 0) := by
    have := dist_box (fibAt X j c (vecAt s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [box_zero, ← nrm, ← nrm, ← nrm, h.nrm_vecAt, nrm_smul, X.nrm_H (finForm_eStar 0)] at this
    exact_mod_cast this
  refine (sR_le_sum _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [sum_nodes_const]; field_simp
theorem plane : (p ^ 2 + p + 1) * (X.theta - p * nrm (X.f 0) ^ 2) ≤
    sR (fun s => fibAt X j c (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * nrm X.lineStar) + p * (2 * η * nrm (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * nrm X.lineStar + p * nrm (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((Lev.frob K p).Q j)⁻¹
  have count : ∑ i, nrm (cAll (starAt X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', nrm (cAll (offAt X r r')) ^ 2 -
      p * (nrm (δ • c.z) ^ 2 + ∑ i, ∑ r, nrm (planeLabel X i r) ^ 2) ≤
      nrm (hAll (fun i => (cAll (starAt X (δ • c.z) i)).curveFiltrationGradedFiber j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := JetTheory.plane j c (planeLabel X) OnePoint.infty
  have hη := h.nonneg
  have hS := nrm_nonneg X.lineStar
  have hf := nrm_nonneg (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : nrm X.lineStar ^ 2 - 2 * η * nrm X.lineStar ≤ nrm (cAll (starAt X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.le_sR_starAt i
    rw [← nrm_cAll] at h₁
    nlinarith [nrm_nonneg (cAll (starAt X (δ • c.z) i)), sq_nonneg (nrm X.lineStar - nrm (cAll (starAt X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : nrm (δ • c.z) ^ 2 ≤ (nrm (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (nrm_nonneg _) ?_ 2
    unfold nrm
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.near]
  have upper := pow_le_pow_left₀ (nrm_nonneg _) h.theta_le 2
  have bound := mul_le_mul_of_nonneg_left h.sR_labels_le (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [nrm_cAll (offAt X _ _), sR_offAt, nrm_planeLabel, sum_nodes_const] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [theta]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end Fine

end FinFib
end AbcFoundations.JetTheory
