module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Places.Words
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace TwistBound

section Lattice
variable {L : Type} [RkLat L] {δ : ℝ}

def evenHalf (hδ : 0 < δ) (w : Fil L) : Fil L := ((1 / 2 : ℝ≥0) • w).round δ 0 hδ
def oddHalf (hδ : 0 < δ) (w : Fil L) : Fil L := (((1 / 2 : ℝ≥0) • w).addConst (δ / 2)).round δ 0 hδ

theorem evenHalf_step (hδ : 0 < δ) (w : Fil L) (a : ℝ) :
    (evenHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [evenHalf, Fil.round_step, Fil.smul_step (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem oddHalf_step (hδ : 0 < δ) (w : Fil L) (a : ℝ) :
    (oddHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [oddHalf, Fil.round_step, Fil.addConst_step, Fil.smul_step (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem ceil_mul_div (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem mesh_of_half (hδ : 0 < δ) {r : ℕ} {w y : Fil L} (hw : Mesh w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : Mesh y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, ceil_mul_div hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, ceil_mul_div hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem mesh_evenHalf (hδ : 0 < δ) {r : ℕ} {w : Fil L} (hw : Mesh w δ (r * δ + r * δ)) :
    Mesh (evenHalf hδ w) δ (r * δ) :=
  mesh_of_half hδ hw le_rfl zero_le_one fun a => by rw [evenHalf_step, sub_zero]

theorem mesh_oddHalf (hδ : 0 < δ) {r : ℕ} {w : Fil L} (hw : Mesh w δ (r * δ + r * δ)) :
    Mesh (oddHalf hδ w) δ (r * δ) :=
  mesh_of_half hδ hw zero_le_one le_rfl (oddHalf_step hδ w)

theorem sum_even_add_sum_odd (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem integral_halves (hδ : 0 < δ) {r : ℕ} {w : Fil L} (hw : Mesh w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((evenHalf hδ w).step a)) + ∫ a, χ ((oddHalf hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(mesh_evenHalf hδ hw).integral_step hδ χ h₀ h₁ le_rfl, (mesh_oddHalf hδ hw).integral_step hδ χ h₀ h₁ le_rfl,
    hw.integral_step hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← sum_even_add_sum_odd (fun i => χ (w.step (i * δ))) r]
  simp only [evenHalf_step, oddHalf_step, ceil_mul_div hδ]

theorem half_box (y z : Fil L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : mass L = 1)
include hm

theorem norm_ctr_round_le_add (hδ : 0 < δ) (x : Fil L) : nrm (x.round δ 0 hδ).ctr ≤ nrm x.ctr + δ := by
  have near := (Fil.dist_centered_le₂ hm _ _).trans (Fil.dist_round (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at near
  linarith [dist_triangle (x.round δ 0 hδ).ctr x.ctr 0, show nrm x.ctr = dist x.ctr 0 from rfl,
    show nrm (x.round δ 0 hδ).ctr = dist (x.round δ 0 hδ).ctr 0 from rfl]

theorem norm_ctr_le_of_mesh {y : Fil L} {R : ℝ} (hR : 0 ≤ R) (hy : Mesh y δ R) : nrm y.ctr ≤ R := by
  have := Fil.nrm_sq_le_of_range hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (Fil.norm_centered_le hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem nrm_sq_le_of_near_mid {y z u : Fil L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : Mesh y δ R) (hz : Mesh z δ R)
    (hu : nrm u.ctr ≤ nrm (mid y z).ctr + δ) :
    nrm u.ctr ^ 2 ≤ (nrm y.ctr ^ 2 + nrm z.ctr ^ 2) / 2 - dist y.ctr z.ctr ^ 2 / 4 + 3 * R * δ := by
  have R0 : 0 ≤ R := hδ.le.trans hR
  have cn := Fil.norm_centered_midpoint_sq_le hm y z
  have ry := pow_le_pow_left₀ (nrm_nonneg _) (norm_ctr_le_of_mesh hm R0 hy) 2
  have rz := pow_le_pow_left₀ (nrm_nonneg _) (norm_ctr_le_of_mesh hm R0 hz) 2
  have rm : nrm (mid y z).ctr ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.ctr z.ctr)]) R0).2
  have := pow_le_pow_left₀ (nrm_nonneg _) hu 2
  nlinarith

theorem nrm_evenHalf_le (hδ : 0 < δ) (y z : Fil L) : nrm (evenHalf hδ (y ⊞₂ z)).ctr ≤ nrm (mid y z).ctr + δ := by
  rw [evenHalf, half_box]; exact norm_ctr_round_le_add hm hδ _

theorem nrm_oddHalf_le (hδ : 0 < δ) (y z : Fil L) : nrm (oddHalf hδ (y ⊞₂ z)).ctr ≤ nrm (mid y z).ctr + δ := by
  rw [oddHalf, half_box, ← Fil.centered_addConst hm (mid y z) (δ / 2)]; exact norm_ctr_round_le_add hm hδ _
end Lattice

variable {A : Arith} (d : Degree A) (ν : A.Twist)

def Grid (A : Arith) (δ R : ℝ) : Set A.M.F := {y | A.Fin' y ∧ Mesh y δ R}

def psi (Λ : ℝ) (y : A.M.F) : ℝ := -d.Dnu ν y - Λ / 2 * nrm y.ctr ^ 2

theorem mass_one (A : Arith) : mass (A.M.Sub Unit) = 1 := A.mass

theorem fin_evenHalf {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (fw : A.Fin' w) : A.Fin' (evenHalf hδ w) :=
  (fw.smul _).round 0 hδ

theorem fin_oddHalf {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (fw : A.Fin' w) : A.Fin' (oddHalf hδ w) :=
  ((fw.smul _).addConst _).round 0 hδ

theorem Dnu_halves {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (fw : A.Fin' w) (hw : Mesh w δ (r * δ + r * δ)) :
    d.Dnu ν (evenHalf hδ w) + d.Dnu ν (oddHalf hδ w) = d.Dnu ν w := by
  rw [d.Dnu_eq_integral ν fw, d.Dnu_eq_integral ν (fin_evenHalf hδ fw), d.Dnu_eq_integral ν (fin_oddHalf hδ fw),
    ← integral_halves hδ hw (d.degTw ν) (d.degTw_bot ν) (d.degTw_top ν), neg_add]

theorem exists_psi_mid {C δ Λ : ℝ} (hC : d.BoxLaw C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ Grid A δ (r * δ)) (hz : z ∈ Grid A δ (r * δ)) :
    ∃ u ∈ Grid A δ (r * δ), (psi d ν Λ y + psi d ν Λ z) / 2 + Λ * dist y.ctr z.ctr ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ psi d ν Λ u := by
  have fw := hy.1.box hz.1
  have hw := Mesh.box hδ hy.2 hz.2
  have box := d.Dnu_box ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have halves := Dnu_halves d ν hδ fw hw
  have even := mul_le_mul_of_nonneg_left
    (nrm_sq_le_of_near_mid (mass_one A) hδ hr hy.2 hz.2 (nrm_evenHalf_le (mass_one A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (nrm_sq_le_of_near_mid (mass_one A) hδ hr hy.2 hz.2 (nrm_oddHalf_le (mass_one A) hδ y z)) hΛ
  rcases le_total (d.Dnu ν (evenHalf hδ (y ⊞₂ z))) (d.Dnu ν (oddHalf hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨fin_evenHalf hδ fw, mesh_evenHalf hδ hw⟩, ?_⟩
    simp only [psi]
    linarith
  · refine ⟨_, ⟨fin_oddHalf hδ fw, mesh_oddHalf hδ hw⟩, ?_⟩
    simp only [psi]
    linarith

end TwistBound
end AbcFoundations
