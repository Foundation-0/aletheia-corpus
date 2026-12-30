module

public import AbcConjecture.Foundations.JetTheory.TripodFiberFormula
public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount
public import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel
import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount.Means
import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount.FanoPlane

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

section HarderNarasimhanInequalities
open AbcFoundations.JetTheory HCone
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem curve_test (hM : M.mass = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → FiberFiltration M) (h0 : ∀ v, (a v).mean = 0 ∧ (r v).mean = 0 ∧ (q v).mean = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (HCone.nrm (hInf p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • hInf p N' q v) * HCone.nrm (hInf p N' q s) +
        ∑ t ∈ N', HCone.ip (q t) (r v)) -
      HCone.nrm (hInf p N' q s) * (∑ t ∈ N', HCone.nrm (q t) - HCone.nrm (hInf p N' q s)) ≤
    HCone.ip (hInf p N (fun v => a v ⊞₂ r v) s) (hInf p N' q s) := by
  have hg := isHarderNarasimhan_strongCurve p N' q
  have hh := isHarderNarasimhan_strongCurve p N fun v => a v ⊞₂ r v
  have h3' : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := HarderNarasimhan.CurveFiltration.inner_le_inner_fiber (hC p N' q) (hC p N fun v => a v ⊞₂ r v) s
  rw [hC_fib, hC_fib] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [HCone X] (x y : X), HCone.ip x y = HCone.ip y x := fun x y => by
    unfold HCone.ip; rw [dist_comm]; ring
  have self : ∀ x : StrongCurve₂ p M, HCone.ip x x = HCone.nrm x ^ 2 := fun x => by unfold HCone.ip; simp
  rw [← nrm_hC]
  have hdg : (hC p N' q).dg ≤ HCone.nrm (hC p N' q) * (∑ t ∈ N', HCone.nrm (q t) - HCone.nrm (hC p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', HarderNarasimhan.CurveFiltration.con t (q t) (hC p N' q) ≤ ∑ t ∈ N', HCone.nrm (hC p N' q) * HCone.nrm (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := HarderNarasimhan.CurveFiltration.con_lip (hC p N' q) t (q t) 0
        rw [HarderNarasimhan.CurveFiltration.con_zero_left] at this
        unfold HCone.nrm at *
        linarith
    unfold HarderNarasimhan.CurveFiltration.Deg at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have hv : ∀ v ∈ N, HCone.nrm (hC p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • hInf p N' q v) * HCone.nrm (hC p N' q) +
      ∑ t ∈ N', HCone.ip (q t) (r v) ≤ HarderNarasimhan.CurveFiltration.con v (a v ⊞₂ r v) (hC p N' q) := fun v hv => by
    have c₁ := strongCurve_contact_bound p N' q (by omega) (Finset.disjoint_left.1 hd hv) ξ hξ hξ0 (hC p N' q)
    have c₂ := HarderNarasimhan.CurveFiltration.con_lip (hC p N' q) v (ξ⁻¹ • hInf p N' q v) (a v)
    have c₃ := HarderNarasimhan.CurveFiltration.con_box (hC p N' q) v (a v) (r v)
    have c₄ := hg.le (HarderNarasimhan.CurveFiltration.cst _ (r v)) (by unfold HarderNarasimhan.CurveFiltration.HasFiniteCurveDegree; rw [HarderNarasimhan.CurveFiltration.curveDegree_const]; simp)
    rw [HarderNarasimhan.CurveFiltration.Deg_cst] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum hv
  unfold HarderNarasimhan.CurveFiltration.Deg at h₁
  rw [comm (hInf p N _ s)]
  linarith

open Classical in
theorem three_nodes (hM : M.mass = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → FiberFiltration M) : HCone.nrm (hInf p {s, t, u} z s) ^ 2 ≤
      HCone.ip (z s) (hInf p {s, t, u} z s) + HCone.ip (z t ⊞₂ z u) (hInf p {s, t, u} z s) := by
  have hh := isHarderNarasimhan_strongCurve p {s, t, u} z
  have e := hh.eq
  unfold HarderNarasimhan.CurveFiltration.Deg at e
  rw [Finset.sum_insert (by simp [hst, hsu]), Finset.sum_pair htu] at e
  have h₁ := HarderNarasimhan.CurveFiltration.con_le_fib (hC p {s, t, u} z) s (z s)
  have h₂ := two_nodes p htu (z t) (z u) hh.fin
  have h₃ := HarderNarasimhan.CurveFiltration.inner_le_inner_fiber (hC p {s, t, u} z) (HarderNarasimhan.CurveFiltration.cst _ (z t ⊞₂ z u)) s
  rw [HarderNarasimhan.CurveFiltration.cst_fib, hC_fib] at h₃
  rw [hC_fib] at h₁
  have comm : HCone.ip (hInf p {s, t, u} z s) (z t ⊞₂ z u) = HCone.ip (z t ⊞₂ z u) (hInf p {s, t, u} z s) := by
    unfold HCone.ip; rw [dist_comm]; ring
  rw [← nrm_hC]
  linarith

open Classical in
noncomputable def tri (x y z : FiberFiltration M) : FiberFiltration M :=
  hInf p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem nrm_tri_swap (x y z : FiberFiltration M) : HCone.nrm (tri p x y z) = HCone.nrm (tri p y x z) :=
  PlaneCount.nrm_swap_zero_one (by simp) (by simp) (by simp) _
theorem nrm_tri_swap' (x y z : FiberFiltration M) : HCone.nrm (tri p x y z) = HCone.nrm (tri p x z y) :=
  PlaneCount.nrm_swap_one_infty (by simp) (by simp) (by simp) _
end HarderNarasimhanInequalities

open AbcFoundations.JetTheory HCone in
theorem fanoPlane_count {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FiniteLengthSystem.{0} K} (hM : M.mass = 1)
    (z : Fin 4 → Fin 4 → FiberFiltration M) (hz : ∀ i j, z i j = z j i) :
    HCone.nrm (tri 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + HCone.nrm (tri 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      HCone.nrm (tri 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + HCone.nrm (tri 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (HCone.nrm (z 0 1 ⊞₂ z 2 3) ^ 2 + HCone.nrm (z 0 2 ⊞₂ z 1 3) ^ 2 + HCone.nrm (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (HCone.nrm (z 0 1) ^ 2 + HCone.nrm (z 0 2) ^ 2 + HCone.nrm (z 0 3) ^ 2 + HCone.nrm (z 1 2) ^ 2 +
        HCone.nrm (z 1 3) ^ 2 + HCone.nrm (z 2 3) ^ 2) ≤
    HCone.nrm (tri 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → FiberFiltration M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := PlaneCount.plane_two (tri 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [PlaneCount.sum_onePoint, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, nrm_tri_swap' 2 (z 0 1) (z 1 2), nrm_tri_swap' 2 (z 0 2),
    nrm_tri_swap 2 (z 0 2) (z 2 3), nrm_tri_swap 2 (z 0 3), nrm_tri_swap' 2 (z 1 3), nrm_tri_swap 2 (z 1 3)]
  linarith

end AbcFoundations.Heights
