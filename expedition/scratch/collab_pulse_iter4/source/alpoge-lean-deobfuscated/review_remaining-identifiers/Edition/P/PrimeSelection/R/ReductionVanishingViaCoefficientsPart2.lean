/- Reading edition
Proves reduction maps vanish on low-weight monomials by turning vectors into coefficient
polynomials via a dual functional, showing the action matches polynomial multiplication
modulo high weight, and applying duality projections.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.SubmoduleModel MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 GeometricPoint2 StripData coordLevel coordinatesOverSlots)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial truncatedSpace TruncatedDual truncatedAnnihilator dualIndexWeight dualWeightLE dualWeightGE WittDualityData weightBelow translatedWeightAbove indicatorWeight2 integerWittPoint)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem dual_index_weight_eq_sum_indicator [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : WittMultiIndex dep) :
    dualIndexWeight p ω a = ∑ l, ω l * dualIndexWeight p (indicatorWeight2 {l}) a := by
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [indicatorWeight2, Ne.symm hl]) (by simp)]
  simp only [indicatorWeight2, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem dualWeight_nonneg (a : WittMultiIndex dep) : 0 ≤ dualIndexWeight p 1 a := by
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem dualWeight_pos [Fact p.Prime] {a : WittMultiIndex dep} (ha : a ≠ 0) : 0 < dualIndexWeight p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem mul_mem_dualWeightGE {K : Type} [CommRing K] {N : ℝ} (φ : CoordPolynomial K dep) {g : CoordPolynomial K dep}
    (hg : g ∈ dualWeightGE p dep K 1 N) : φ * g ∈ dualWeightGE p dep K 1 N := by
  have hs : IsUpperSet {a : WittMultiIndex dep | N ≤ dualIndexWeight p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ dualIndexWeight p 1 (a + c)
    simp only [dualIndexWeight, map_add]
    exact (show N ≤ dualIndexWeight p 1 a from ha).trans (le_add_of_nonneg_right (dualWeight_nonneg c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem mem_of_unit_mul_mem [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : CoordPolynomial K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ dualWeightGE p dep K 1 N) : g ∈ dualWeightGE p dep K 1 N := by
  classical
  rw [dualWeightGE, mem_restrictSupport_iff] at h ⊢
  by_contra hNonzero
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 hNonzero
  obtain ⟨c, hc, hcMinWeight⟩ := (g.support.filter fun a => dualIndexWeight p 1 a < N).exists_min_image (dualIndexWeight p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, hcWeightLt⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 hcWeightLt)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have hWeightAdd : dualIndexWeight p 1 (x + y) = dualIndexWeight p 1 x + dualIndexWeight p 1 y := map_add (Finsupp.weight _) x y
      have hlt : dualIndexWeight p 1 y < dualIndexWeight p 1 c := by
        rw [← hxy]
        change dualIndexWeight p 1 y < dualIndexWeight p 1 (x + y)
        linarith [dualWeight_pos (p := p) hx]
      exact absurd (hcMinWeight y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans hcWeightLt⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem weightedCoordSum_eq_sum (ω : ι → ℝ) (t : CoordIndex dep → ℕ) :
    weightedCoordSum p ω t = ∑ l, ω l * ∑ β ∈ coordinatesOverSlots dep {l}, scaledCoord2 p t β := by
  simp only [weightedCoordSum, coordinatesOverSlots, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : CoordIndex dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem dualWeight_eq_of_level_sums {a : WittMultiIndex dep} {t : CoordIndex dep → ℕ}
    (h : ∀ l, dualIndexWeight p (indicatorWeight2 {l}) a = ∑ β ∈ coordinatesOverSlots dep {l}, scaledCoord2 p t β) (ω : ι → ℝ) :
    dualIndexWeight p ω a = weightedCoordSum p ω t := by
  rw [dual_index_weight_eq_sum_indicator, weightedCoordSum_eq_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem weightedCoordSum_indicator (T : Finset ι) (t : CoordIndex dep → ℕ) :
    weightedCoordSum p (indicatorWeight2 T) t = ∑ β ∈ coordinatesOverSlots dep T, scaledCoord2 p t β := by
  simp [weightedCoordSum, coordinatesOverSlots, indicatorWeight2, Finset.sum_filter]
end Degrees

section Reduction2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : GradedWittAction p dep} {h : ℕ}

private def coeffPolynomial (ρ : Z.Reduction2 h) (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W) (v : Z.N.toSubmoduleModel.W) :
    CoordPolynomial (PrimeFieldClosure2 p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.toSubmoduleModel.endomorphismAlgebra => f (g.1 v)) (by simp) ρ.π)

private theorem coeffPolynomial_coeff (ρ : Z.Reduction2 h) (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W)
    (v : Z.N.toSubmoduleModel.W) (a : WittMultiIndex dep) : (coeffPolynomial ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem coeffPolynomial_add (ρ : Z.Reduction2 h) (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W)
    (v w : Z.N.toSubmoduleModel.W) :
    coeffPolynomial ρ f (v + w) = coeffPolynomial ρ f v + coeffPolynomial ρ f w := by
  ext a
  simp [coeffPolynomial_coeff]

private theorem coeffPolynomial_smul (ρ : Z.Reduction2 h) (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W) (c : PrimeFieldClosure2 p)
    (v : Z.N.toSubmoduleModel.W) : coeffPolynomial ρ f (c • v) = C c * coeffPolynomial ρ f v := by
  ext a
  simp [coeffPolynomial_coeff, coeff_C_mul]

private theorem coeffPolynomial_X_sub_mem (ρ : Z.Reduction2 h) (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W)
    (v : Z.N.toSubmoduleModel.W) {N : ℝ} (hN : N ≤ h) (β : CoordIndex dep) :
    coeffPolynomial ρ f ((Z.ϱ (X β)).1 v) - X β * coeffPolynomial ρ f v ∈ dualWeightGE p dep (PrimeFieldClosure2 p) 1 N := by
  classical
  rw [dualWeightGE, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.toSubmoduleModel.endomorphismAlgebra => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, coeffPolynomial_coeff, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, coeffPolynomial_coeff]

private theorem coeffPolynomial_action_sub_mem (ρ : Z.Reduction2 h) (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W) {N : ℝ}
    (hN : N ≤ h) (φ : CoordPolynomial (PrimeFieldClosure2 p) dep) :
    ∀ v, coeffPolynomial ρ f ((Z.ϱ φ).1 v) - φ * coeffPolynomial ρ f v ∈ dualWeightGE p dep (PrimeFieldClosure2 p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.endomorphismAlgebra c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.endomorphismAlgebra c).1 v = c • v from rfl, coeffPolynomial_smul,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, coeffPolynomial_add]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (mul_mem_dualWeightGE φ (coeffPolynomial_X_sub_mem ρ f v hN β))
      using 1
    ring

private theorem proj_coeffPolynomial_action {π : ∀ N : ℝ, CoordPolynomial (PrimeFieldClosure2 p) dep →ₗ[PrimeFieldClosure2 p] TruncatedDual p dep (PrimeFieldClosure2 p) N}
    {E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure2 p) dep} (hd : WittDualityData p dep (PrimeFieldClosure2 p) π E) (ρ : Z.Reduction2 h)
    (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W) {N : ℝ} (hN : N ≤ h) (hNLePrime : N ≤ p) (φ : CoordPolynomial (PrimeFieldClosure2 p) dep)
    (v : Z.N.toSubmoduleModel.W) : π N (coeffPolynomial ρ f ((Z.ϱ φ).1 v)) = π N (φ * coeffPolynomial ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N hNLePrime]
  exact coeffPolynomial_action_sub_mem ρ f hN φ v

private theorem coeffPolynomial_mem_support (ρ : Z.Reduction2 h) (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W)
    {s : Set (CoordIndex dep → ℕ)} {x : Unit → Z.N.toSubmoduleModel.W} (hx : x ∈ (Z.G.sub2 s).1) {Q : Set (WittMultiIndex dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, dualIndexWeight p ω a = weightedCoordSum p ω t) → a ∈ Q) :
    coeffPolynomial ρ f (x ()) ∈ restrictSupport (PrimeFieldClosure2 p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra hNotMem18
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.setProj s = 0 := by
    simp only [AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ProjectorGrading.setProj, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra hNonzero
      exact hNotMem18 (hQ a t ht (dualWeight_eq_of_level_sums (ρ.degree a t hNonzero)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [coeffPolynomial_coeff]
  change f ((ρ.π a).1 ((Z.G.setProj s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem proj_coeffPolynomial_high_zero {π : ∀ N : ℝ, CoordPolynomial (PrimeFieldClosure2 p) dep →ₗ[PrimeFieldClosure2 p] TruncatedDual p dep (PrimeFieldClosure2 p) N}
    {E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure2 p) dep} (hd : WittDualityData p dep (PrimeFieldClosure2 p) π E) (ρ : Z.Reduction2 h)
    (f : Module.Dual (PrimeFieldClosure2 p) Z.N.toSubmoduleModel.W) {N : ℝ} (hNLePrime : N ≤ p) {x : Unit → Z.N.toSubmoduleModel.W}
    (hx : x ∈ (Z.G.sub2 {t | N ≤ weightedCoordSum p 1 t}).1) : π N (coeffPolynomial ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N hNLePrime]
  exact coeffPolynomial_mem_support ρ f hx fun a t ht hat => by
    change N ≤ dualIndexWeight p 1 a
    rw [hat 1]
    exact ht
end Reduction2

section CMFieldProperties2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, CoordPolynomial (PrimeFieldClosure2 p) dep →ₗ[PrimeFieldClosure2 p] TruncatedDual p dep (PrimeFieldClosure2 p) N} {E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure2 p) dep}

private theorem proj_eval_mul_vanishes (hd : WittDualityData p dep (PrimeFieldClosure2 p) π E) {N : ℝ} (hNLePrime : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : CoordPolynomial (PrimeFieldClosure2 p) dep} (hg : g ∈ dualWeightLE p dep (PrimeFieldClosure2 p) (indicatorWeight2 T) θ)
    {F : CoordPolynomial (PrimeFieldClosure2 p) dep}
    (hF : F ∈ truncatedSpace p dep (PrimeFieldClosure2 p) N) (hFMem4 : F ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) z) (indicatorWeight2 T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      truncatedAnnihilator p dep (PrimeFieldClosure2 p) N (translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) z) (indicatorWeight2 T) θ) := by
    rw [← hd.map_mul_dualWeightLE_eq_annihilator N hNLePrime z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (PrimeFieldClosure2 p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hFMem4

private theorem proj_dualWeight_vanishes (hd : WittDualityData p dep (PrimeFieldClosure2 p) π E) {N : ℝ} (hNLePrime : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : CoordPolynomial (PrimeFieldClosure2 p) dep} (hg : g ∈ dualWeightGE p dep (PrimeFieldClosure2 p) τ γ)
    {F : CoordPolynomial (PrimeFieldClosure2 p) dep}
    (hF : F ∈ truncatedSpace p dep (PrimeFieldClosure2 p) N) (hFApply : F ∈ weightBelow p dep (PrimeFieldClosure2 p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ truncatedAnnihilator p dep (PrimeFieldClosure2 p) N (weightBelow p dep (PrimeFieldClosure2 p) τ γ) := by
    rw [← hd.map_dualWeightGE_eq_annihilator N hNLePrime τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hFApply

omit [Fintype ι] in
private theorem exprSubmodule_le_weightBelow (N N' : ℝ) (K : LatticeExpression (Constraint ι (ι → ℤ))) :
    exprSubmodule p dep N N' K ≤ weightBelow p dep (PrimeFieldClosure2 p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} {X : GeometricPoint2 p Ω (coordLevel dep) κ} {P : StripData} {η : ℝ}
  {model3 : PointedWittLift X P η E} {h : ℕ}

private theorem proj_coeffPolynomial_expr_zero (hd : WittDualityData p dep (PrimeFieldClosure2 p) π E) (ρ : model3.Reduction2 h)
    (f : Module.Dual (PrimeFieldClosure2 p) model3.N.toSubmoduleModel.W) {e : ℝ} (hLowerLeHeight : (1 - e) * P.N ≤ h) (hNLePrime : (1 - e) * P.N ≤ p)
    (hO : model3.L.lift (X.exceptionalCell P) ≤ model3.G.sub2 {t | (1 - e) * P.N ≤ weightedCoordSum p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → model3.L.lift (initialNodeLabel X P (.c ω γ)) ≤
      model3.G.sub2 {t | (γ - e) * P.N ≤ weightedCoordSum p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ weightedCoordSum p 1 t})
    (hT : ∀ T : Finset ι, ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : LatticeExpression (Constraint ι (ι → ℤ))) :
    K.everyAtom Admissible3 → ∀ x ∈ (K.eval model3.transportModel).1, ∀ F (hF : F ∈ truncatedSpace p dep (PrimeFieldClosure2 p) ((1 - e) * P.N)),
      F ∈ exprSubmodule p dep P.N ((1 - e) * P.N) (K.map (of_radius_le e)) →
        π _ (coeffPolynomial ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF hFMem
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((model3.G.sub2 {t | ∑ β ∈ coordinatesOverSlots dep T, (scaledCoord2 p t β - P.Δ + 6) ≤
        θ * P.N}).mapEnd (model3.ϱ (E z))).1 ⊔ (model3.L.lift (X.exceptionalCell P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have hFMem2 : F ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) z) (indicatorWeight2 T) ((θ + e) * P.N) ⊓
        weightBelow p dep (PrimeFieldClosure2 p) 1 ((1 - e) * P.N) := hFMem
      have hFMem4 := (Submodule.mem_inf.1 hFMem2).1
      change π _ (coeffPolynomial ρ f ((model3.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [coeffPolynomial_add, map_add, LinearMap.add_apply, proj_coeffPolynomial_high_zero hd ρ f hNLePrime (hO ho),
        LinearMap.zero_apply, add_zero, proj_coeffPolynomial_action hd ρ f hLowerLeHeight hNLePrime]
      refine proj_eval_mul_vanishes hd hNLePrime z T _ ?_ hF hFMem4
      refine coeffPolynomial_mem_support ρ f hw fun a t ht hat => ?_
      change dualIndexWeight p (indicatorWeight2 T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ coordinatesOverSlots dep T, (scaledCoord2 p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, weightedCoordSum_indicator]
      have hTAtT := hT T
      rw [mul_sub] at hTAtT
      rw [add_mul]
      linarith
    | c ω γ =>
      have hFMem2 : F ∈ weightBelow p dep (PrimeFieldClosure2 p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        weightBelow p dep (PrimeFieldClosure2 p) 1 ((1 - e) * P.N) := hFMem
      have hMemLeft := (Submodule.mem_inf.1 hFMem2).1
      have hg := coeffPolynomial_mem_support ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        dualIndexWeight p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ dualIndexWeight p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ dualIndexWeight p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ dualIndexWeight p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have hPiEqZero : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ hNLePrime]
        exact hg'
      rw [← hgg, map_add, hPiEqZero, add_zero]
      exact proj_dualWeight_vanishes hd hNLePrime _ (fun l => (ω l).2) _ hg hF hMemLeft
  | sup x y ihx ihy =>
    intro hK v hWitness F hF hFMem
    have hv' : v ∈ (x.eval model3.transportModel).1 ⊔ (y.eval model3.transportModel).1 := hWitness
    have hFMem2 : F ∈ exprSubmodule p dep P.N ((1 - e) * P.N) (x.map (of_radius_le e)) ⊓
      exprSubmodule p dep P.N ((1 - e) * P.N) (y.map (of_radius_le e)) := hFMem
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (coeffPolynomial ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [coeffPolynomial_add, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 hFMem2).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 hFMem2).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v hWitness F hF hFMem
    have hv' : v ∈ (x.eval model3.transportModel).1 ⊓ (y.eval model3.transportModel).1 := hWitness
    have hFMem2 : F ∈ exprSubmodule p dep P.N ((1 - e) * P.N) (x.map (of_radius_le e)) ⊔
      exprSubmodule p dep P.N ((1 - e) * P.N) (y.map (of_radius_le e)) := hFMem
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hFMem2
    have h₁ := exprSubmodule_le_weightBelow _ _ _ hF₁
    have h₂ := exprSubmodule_le_weightBelow _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : truncatedSpace p dep (PrimeFieldClosure2 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end CMFieldProperties2

theorem lowWeightProjectionVanishes : vanishingReduction := by
  intro scale eventually_low_gap_top p _ ι _ _ dep n a e σ S ρ z K U hK hKProp hU hUK c hc
  obtain ⟨h80, hScaleBound, h2, hScaleSq, -, -, hScaleSize, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, hAuxEstimate⟩ := eventually_low_gap_top p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := gridCorner (Fintype.card (CoordIndex dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (CoordIndex dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.eBounds
  have hOneLeCardMulN : (1 : ℝ) ≤ Fintype.card (CoordIndex dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have hNNonneg : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le hNNonneg
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have hNLePrime : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have hLowerLeHeight : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((coordinatesOverSlots dep T).card : ℝ) ≤ Fintype.card (CoordIndex dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hDeltaNonneg : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard hDeltaNonneg, (coordinatesOverSlots dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.le_iff_mem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.mem_bot2]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (PrimeFieldClosure2 p)]
  intro f
  have key : coeffPolynomial ρ f (x ()) ∈ dualWeightGE p dep (PrimeFieldClosure2 p) 1 ((1 - e) * P.N) := by
    refine mem_of_unit_mul_mem (hd.constantCoeff_e_eq_one z) ?_
    rw [← hd.ker _ hNLePrime, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ exprSubmodule p dep P.N ((1 - e) * P.N) (K.map (of_radius_le e)) ⊔
      (translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) z) (indicatorWeight2 Finset.univ) (2 * e * P.N) ⊓
        weightBelow p dep (PrimeFieldClosure2 p) 1 ((1 - e) * P.N)) := hKProp hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := exprSubmodule_le_weightBelow _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : truncatedSpace p dep (PrimeFieldClosure2 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : coeffPolynomial ρ f (x ()) ∈ dualWeightLE p dep (PrimeFieldClosure2 p) (indicatorWeight2 Finset.univ) (2 * e * P.N) :=
      coeffPolynomial_mem_support ρ f (hU hx) fun a t ht hat => by
        change dualIndexWeight p (indicatorWeight2 Finset.univ) a ≤ 2 * e * P.N
        have h1 : indicatorWeight2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicatorWeight2]
        rw [hat, h1]
        exact ht
    rw [proj_eval_mul_vanishes hd hNLePrime z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← proj_coeffPolynomial_action hd ρ f hLowerLeHeight hNLePrime]
    exact proj_coeffPolynomial_expr_zero hd ρ f hLowerLeHeight hNLePrime hO hAuxEstimate hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra hNonzero
  exact not_le.2 hc (((mem_restrictSupport_iff (PrimeFieldClosure2 p)).1 key)
    (mem_support_iff.2 (by rwa [coeffPolynomial_coeff])))

end ArithmeticCore.PrimeBounds
