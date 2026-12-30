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

section General
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_degen_box (d : FiniteLengthSystem.Degen M N) (x y : M.F) :
    dist (d.fil (x ⊞₂ y)) (d.fil x ⊞₂ d.fil y) ^ 2 ≤ 2 * (ip (d.fil x) (d.fil y) - ip x y) := by
  have self (u v : M.F) : ip (u ⊞₂ v) u = nrm u ^ 2 + ip u v := by
    rw [ip, dist_comm, dist_box_self, nrm_box_sq]; ring
  have h₁ := inner_le_inner_degen d (x ⊞₂ y) x
  have h₂ := inner_le_inner_degen d (x ⊞₂ y) y
  have h₃ := coneInner_box_superadditive (d.fil (x ⊞₂ y)) (d.fil x) (d.fil y)
  rw [self] at h₁
  rw [box_comm x, self, box_comm y, coneInner_comm y] at h₂
  rw [dist_sq_eq, nrm_box_sq, degen_nrm, degen_nrm, degen_nrm, nrm_box_sq]
  linarith
variable (c : Cells M) {x x' : M.F} (hx : Fil.Keeps c.z c.z' x) (hx' : Fil.Keeps c.z c.z' x') (y : M.F)
include hx
theorem inner_le_inner_cut : ip y x ≤ ip (c.degen.fil y) x := by
  simpa only [degen_fil_eq c hx] using inner_le_inner_degen c.degen y x
include hx'
theorem defect_cut : defect x x' (c.degen.fil y) ≤ defect x x' y := by
  rw [defect, defect]; linarith [inner_le_inner_cut c hx y, inner_le_inner_cut c hx' y]
omit hx in
theorem inner_cut_le_add_defect (opp : Fil.Opp x x') : ip (c.degen.fil y) x ≤ ip y x + defect x x' y := by
  rw [defect]; linarith [inner_le_inner_cut c hx' y, opp.ip_add_ip_nonpos (c.degen.fil y)]
end General

structure Common (X : Member a) (c : Cells M) : Prop where
  inv : ∀ g, a.fil (reidx p shE g) c.z = c.z ∧ a.fil (reidx p shE g) c.z' = c.z'
  keeps : ∀ i ≤ 1, Fil.Keeps c.z c.z' (X.f i) ∧ Fil.Keeps c.z c.z' (X.h i)
namespace Common
variable {X : Member a} {c : Cells M} (h : Common X c) {η : ℝ} (Φ : Fib X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem act_cut (g : FinitaryGL p) (y : M.F) :
    a.fil (reidx p shE g) (c.degen.fil y) = c.degen.fil (a.fil (reidx p shE g) y) :=
  degen_hom c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem keeps_two (i : ℕ) (hi : i ≤ 2) : Fil.Keeps c.z c.z' (X.f i) ∧ Fil.Keeps c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.keeps i (by omega)
  have swap : reidx p shE (finitarySwap p 0 1) = finitarySwap p 1 2 := reindex_finitarySwap shE 0 1
  obtain ⟨hz, hz'⟩ := h.inv (finitarySwap p 0 1)
  have hf := swap_f X 1 2 1
  have hh := swap_h X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(keeps_mapFiltration_iff _ _).2 (h.keeps 1 le_rfl).1, (keeps_mapFiltration_iff _ _).2 (h.keeps 1 le_rfl).2⟩
theorem kept (i : ℕ) (hi : i ≤ 2) : defect (X.f i) (X.h i) (c.degen.fil Φ.H₀) ≤ η :=
  (defect_cut c (h.keeps_two i hi).1 (h.keeps_two i hi).2 _).trans (Φ.kept i hi)
theorem abs_inner_degen_add_sub_le : |ip (c.degen.fil Φ.H₀) (X.f 0) + ip (c.degen.fil Φ.H₀) (X.f 1) - (p + 1) * nrm (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.keeps 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.keeps 1 le_rfl
  have opp : Fil.Opp (X.f 1) (X.h 1) := X.opp' (finForm_eStar 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.ipV
  rw [abs_le]
  constructor <;> linarith [inner_le_inner_cut c f₀ Φ.H₀, inner_le_inner_cut c f₁ Φ.H₀, inner_cut_le_add_defect c h₀ Φ.H₀ X.opp,
    inner_cut_le_add_defect c h₁ Φ.H₀ opp, Φ.kept 0 (by omega), Φ.kept 1 (by omega)]
omit h in
theorem fib_vecAt (s) : defect (X.f 0) (X.h 0) (Φ.H (vecAt s)) ≤ η ∧ nrm (Φ.H (vecAt s)) ≤ nrm X.lineStar + η := by
  obtain ⟨g, hg⟩ := exists_e_vecAt s
  rw [← hg, ← Φ.H_g g _ (e_ne_zero 0)]
  refine ⟨?_, by rw [Act.fil, norm_mapFiltration₂]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← reidx_f X g, ← reidx_h X g]
  simpa only [defect, Act.fil, inner_mapFiltration₂] using Φ.kept 0 (by omega)
theorem dist_label {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.degen.fil (Φ.H (vecAt s) ⊞₂ t • X.h 0)) (c.degen.fil (Φ.H (vecAt s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.keeps 0 zero_le_one
  have box := dist_degen_box c.degen (Φ.H (vecAt s)) (t • X.h 0)
  have rise := inner_cut_le_add_defect c f₀ (Φ.H (vecAt s)) ((box_comm _ _).trans X.opp)
  have def₀ := (fib_vecAt Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [degen_smul, degen_fil_eq c h₀, coneInner_smul_right, coneInner_smul_right] at box
  rw [defect] at rise def₀
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem plane (hM : M.mass = 1) : (p ^ 2 + p + 1) * (X.theta - p * nrm (X.f 0) ^ 2) ≤
    sR (fun s => c.degen.fil (Φ.H (vecAt s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (nrm X.lineStar + η + nrm (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.plane
  set T := sR fun s => Φ.H (vecAt s) ⊞₂ t • X.h 0
  set T' := sR fun s => c.degen.fil (Φ.H (vecAt s)) ⊞₂ t • X.h 0
  have near : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (sR_le_degen hM c.degen _).trans ((sR_le_add_sum _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.dist_label Φ ht s).trans_eq (sum_nodes_const _)
  have label (s) : nrm (Φ.H (vecAt s) ⊞₂ t • X.h 0) ≤ nrm X.lineStar + η + nrm (X.f 0) := by
    have := dist_box (Φ.H (vecAt s)) (t • X.h 0) 0 0
    rw [box_zero, ← nrm, ← nrm, ← nrm, nrm_smul, X.nrm_H (finForm_eStar 0)] at this
    linarith [(fib_vecAt Φ s).2, mul_le_of_le_one_left (nrm_nonneg (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (nrm X.lineStar + η + nrm (X.f 0)) :=
    (sR_le_sum _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (sum_nodes_const _))
  have hT : 0 ≤ T := nrm_nonneg _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left near hT, sq_nonneg (T - T')]
end Common

theorem inner_hom_le_inner_cut (c : Cells M) (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) {n n' : N.F} (hn : Fil.Opp n n')
    (hk : ∀ x, Fil.Keeps n n' (FiniteLengthSystem.mapFiltration₂ φ hφ x)) (y : M.F) :
    ip (FiniteLengthSystem.mapFiltration₂ φ hφ y) n ≤ ip (FiniteLengthSystem.mapFiltration₂ φ hφ (c.degen.fil y)) n := by
  obtain ⟨c', hz, hz'⟩ := exists_cells_hom c φ hφ
  rw [degen_hom c φ hφ c' hz hz']
  exact inner_le_inner_cut c' (keeps_symm c'.opp hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem eventually_le {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end FinFib
end AbcFoundations.JetTheory
