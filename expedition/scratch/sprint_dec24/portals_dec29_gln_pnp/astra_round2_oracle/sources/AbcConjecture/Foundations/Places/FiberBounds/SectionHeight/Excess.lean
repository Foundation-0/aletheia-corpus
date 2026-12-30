module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Bounds
import AbcConjecture.Foundations.Places.FiltrationHeights.Local
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace SectionHeight
open HCone Arith HarderNarasimhan PP.Sub
variable {A : Arith} {k : ℕ} (E : IntegerNodeData A k) {P : Nat.Primes} {E' E'' : Data (A.res P).M k}

theorem isRed_unique (h : E.IsRed P E') (h' : E.IsRed P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem totalRange_reduction (h : E.IsRed P E') : E'.RR = E.RR := by rw [Data.RR, h.2.2, Data.RR]

theorem off_of_red (h : E.IsRed P E') {p : ℤ × ℤ} (hp : E'.Off (p.1, p.2)) : E.Off (qq p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [qq, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.gz v 0 0 * p.1 + E.gz v 0 1 * p.2 = 0 := by
      simp only [Data.lin, E.cast, qq, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [Data.lin, h.1] using congrArg (Int.cast : ℤ → Kbar P) int

def defect (E' : Data (A.res P).M k) (e : ℕ) : ℝ := FiniteLengthSystem.lg (E'.Gam e) - FiniteLengthSystem.lg (E.Gam e)

theorem defect_nonneg (h : E.IsRed P E') (e : ℕ) : 0 ≤ defect E E' e :=
  sub_nonneg.2 (A.reduction_length P (E.Gam e) ▸ FiniteLengthSystem.length_mono₂ (red_Gam_le E h e))

open Classical in
def exc (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.IsRed P E' then ∑ j ∈ Finset.range (2 * E.RR), defect E h.choose (j + 1) else 0

theorem excess_eq_sum_defect (h : E.IsRed P E') : exc E P = ∑ j ∈ Finset.range (2 * E.RR), defect E E' (j + 1) := by
  have ex : ∃ E', E.IsRed P E' := ⟨E', h⟩
  rw [exc, dite_eq_left ex, isRed_unique E ex.choose_spec h]

theorem excess_nonneg₂ (P : Nat.Primes) : 0 ≤ exc E P := by
  rw [exc]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => defect_nonneg E h.choose_spec _, le_rfl]

theorem excess_le_sum_tauAt (d : Degree A) (P : Nat.Primes) :
    exc E P ≤ ∑ j ∈ Finset.range (2 * E.RR), A.tauAt P (gt E (j + 1)) (src E (j + 1)) := by
  rw [exc]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => length_Gamma_sub_le_tauAt E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem nrm_sq_red (h : E.IsRed P E') {p : ℚ × ℚ} {p' : Kbar P × Kbar P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    nrm (E'.hn.fib p') ^ 2 = nrm (E.hn.fib p) ^ 2 + 2 * exc E P := by
  have below := E.sum_length_sections hp
  have above := E'.sum_length_sections hp'
  simp only [totalRange_reduction E h, h.2.1, reduceFil_mean, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [excess_eq_sum_defect E h, defect, Finset.sum_sub_distrib]
  linarith

theorem rel_ev_le (h : E.IsRed P E') (p : ℤ × ℤ) (e : ℕ) :
    ValLat.rel ((E'.Gam e).map (evRow ((p.1 : Kbar P), (p.2 : Kbar P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.Gam e).map (evRow (qq p) e))) ≤ defect E E' e := by
  have low := (A.red_map P (evRow p e) (E.Gam e)).1
  rw [show intCastMatrix₂ ℚ (evRow p e) = evRow (qq p) e from evRow_map (Int.castRingHom ℚ) p e,
    show intCastMatrix₂ (Kbar P) (evRow p e) = evRow ((p.1 : Kbar P), (p.2 : Kbar P)) e from
      evRow_map (Int.castRingHom (Kbar P)) p e] at low
  refine (ValLat.rel_anti_right _ low).trans ?_
  rw [← FiniteLengthSystem.toReal_rel, defect, ← A.reduction_length P (E.Gam e), ← FiniteLengthSystem.toReal_rel_of_le (red_Gam_le E h e)]
  exact ENNReal.toReal_mono (FiniteLengthSystem.rel_ne_top _ _) (PreLen.rel_map_le _ _ _ _)

theorem fib_step_sub {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (D : Data M k) {p : K × K} (hp : D.Off p) (j : ℕ) :
    (D.fib p).step (D.RR - j) = (D.Gam (j + 1)).map (evRow p (j + 1)) := by
  have idx : D.idx (D.RR - j) = j + 1 := by
    rw [Data.idx, show (D.RR - j : ℝ) = ((D.RR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.fib_step hp]
  exact congrArg (fun e => (D.Gam e).map (evRow p e)) idx

theorem dist_sq_red (h : E.IsRed P E') {p : ℤ × ℤ} (hp' : E'.Off (p.1, p.2)) :
    dist (A.reduceFiltration P (E.fib (qq p))) (E'.fib (p.1, p.2)) ^ 2 ≤ 4 * E.RR * exc E P := by
  have hp := off_of_red E h hp'
  have hx : Mesh (E'.fib (p.1, p.2)) 1 E.RR :=
    mesh_iff_intLab.2 (totalRange_reduction E h ▸ E'.hnCurve_fiber_of_off hp' ▸ E'.intLab_fib hp'.1)
  have hy : Mesh (A.reduceFiltration P (E.fib (qq p))) 1 E.RR :=
    mesh_reduceFiltration P (mesh_iff_intLab.2 (E.hnCurve_fiber_of_off hp ▸ E.intLab_fib hp.1))
  have mean : (E'.fib (p.1, p.2)).mean = (A.reduceFiltration P (E.fib (qq p))).mean := by
    rw [reduceFil_mean, ← E.hnCurve_fiber_of_off hp, ← E'.hnCurve_fiber_of_off hp', E.mean_fib hp.1, E'.mean_fib hp'.1]
    simp only [h.2.1, reduceFil_mean]
  have l1 : ∫ a, ValLat.rel ((E'.fib (p.1, p.2)).step a) ((A.reduceFiltration P (E.fib (qq p))).step a) ≤ exc E P := by
    rw [integral_of_mesh one_pos (r := E.RR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValLat.rel_of_le (by rw [hy.within.low a (mul_one (E.RR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ValLat.rel_of_le (by rw [hx.2.2 a (mul_one (E.RR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [sum_levels _ fun a => ValLat.rel ((E'.fib (p.1, p.2)).step a) ((A.reduceFiltration P (E.fib (qq p))).step a), excess_eq_sum_defect E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [reduceFil_step, fib_step_sub E.toData hp, ← totalRange_reduction E h, fib_step_sub E' hp']
    exact rel_ev_le E h p _
  have law := (Fil.dist_sq_le_of_within hx.within hy.within).1
  rw [Fil.integral_abs_sub_of_mean_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.RR.cast_nonneg (α := ℝ))]

end SectionHeight
end AbcFoundations
