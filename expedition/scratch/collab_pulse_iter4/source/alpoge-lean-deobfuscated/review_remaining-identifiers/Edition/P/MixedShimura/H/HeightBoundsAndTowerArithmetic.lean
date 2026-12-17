/- Reading edition
Bounds growth rates and dimension defects for points in bounded relation blocks, gives
degree bounds after splitting off a last variable, and records arithmetic inequalities for
the tower bound function.
-/

import P.MixedShimura.A.AlgebraicClosureAndBoundedPolynomials
import P.SpecialSubvarieties.B.BoundedExceptionalCoordinateSlices
import P.MixedShimura.O.OptimalSubvarietiesDefect
import P.MixedShimura.C.ClosedSetLatticeEmbeddings
import P.MixedShimura.E.ExponentialAlgebraicSetAndCountability

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MvPolynomial ZilberPink3
open GrowthBounds (ScaleAtLeast65536 E IsCutOutByHomogeneousEquations CoordDual Le le_E_succ_of_Le le_E_one_of_Le le_E E_mono_index E_comp)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {M : ℕ}
theorem central_lie_bot_le (l : auxiliaryForms) (𝔥 : Lie (g + r)) : modular_uniform_below_budget g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem defect_add_dim_le_orbit_dim (l : auxiliaryForms) (L : RationalPeriodMap g M) {𝔥 : Lie (g + r)} {T} (a : IsAdmissibleExtension 𝔥 T) {W} (h : W ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) :
    logDetDefect M W + complexDimension2 M W ≤ hFinMod 𝔥 T := by
  have := Nat.sInf_le (s := {n | ∃ S, SpecialPointSystem M S ∧ W ⊆ S ∧ complexDimension2 M S = n}) ⟨_, ⟨𝔥, T, a, central_lie_bot_le l 𝔥, rfl⟩, h, (L.auxInput4 r 𝔥 T a).2.1⟩
  simp only [F.sectionMassDefect, sub_add_cancel]
  exact_mod_cast this
theorem sd_le_defect_add_dim (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (L : RationalPeriodMap g M) {W : Set (CoordinateFamily (g + r))} (s : W ⊆ siegelBlockMatrices g r) {x} (h : x ∈ W) :
    (sd x : ℤ) ≤ logDetDefect M W + complexDimension2 M W := by
  obtain ⟨𝔭, -, hp⟩ := (l.hMatrixInput g r).2.1
  obtain ⟨_, ⟨𝔥, T, a, -, rfl⟩, u, e⟩ := Nat.sInf_mem (s := {n | ∃ S, SpecialPointSystem M S ∧ W ⊆ S ∧ complexDimension2 M S = n})
    ⟨_, _, ⟨𝔭, x, (hp x (s h)).1, central_lie_bot_le l 𝔭, rfl⟩, fun y hy => mem_orbit_hull _ ((hp x (s h)).2.1.ge (s hy)), rfl⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := u h
  obtain ⟨𝔨, c⟩ := exists_conjugate_lie2 G γ 𝔥
  obtain ⟨-, t1, -, t2⟩ := (eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l hγ) c).2.2 y hy.1
  have m := locus_dim_mono ((t1 (a.mem_lie_domain_iff_admissible.1 hy)).partner_le l) (act2 γ.1 y)
  rw [t2, a.mixed_dim_eq_kernel_add_projected l (a.mem_lie_domain_iff_admissible.1 hy), ← (L.auxInput4 r 𝔥 T a).2.1, e] at m
  simp only [F.sectionMassDefect, sub_add_cancel]
  exact_mod_cast m
theorem defect_add_dim_add_inf_dim_le (l : auxiliaryForms) (L : RationalPeriodMap g M) {𝔩 : Lie (g + r)} {τ₀ q} (n : TorsionMatrixCompatibility 𝔩 τ₀) {V} (h : V ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔩 τ₀))
    (hq : q ∈ lieLocus 𝔩 τ₀) : logDetDefect M V + complexDimension2 M V + hFinMod (𝔩 ⊓ partner q) q ≤ hFinMod 𝔩 τ₀ + sd q := by
  obtain ⟨x1, hPointSpec, hPointBound⟩ := (l.hPartitionInput g r 𝔩 τ₀ n).2.1 q hq
  have a := ((l.hMatrixInput g r).2.2 q hq.1).1
  obtain ⟨s1, s2⟩ := ((l.hPartitionInput g r 𝔩 q x1).2.2.2.1 _ (a.left_combined_of_linear_input l)).2.2.2.2 ((((l.hMatrixInput g r).2.2 q hq.1).2.2.2.1 𝔩 x1.2.1).1 x1)
  have := defect_add_dim_le_orbit_dim l L (a.up le_sup_right s1.2.1) (h.trans (orbit_hull_mono _ (hPointSpec.ge.trans (locus_mono le_sup_left q))))
  unfold sd
  omega
theorem growthRate_le_of_mem_block (k : Inputs2) {w Z : ℕ} {x : CoordinateFamily (g + r)} (h : x ∈ blockTest g r M w Z) (x0 : co M x ≠ 0) : growthRate F.AlgNumbers (co M x) ≤ w := by
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 x0
  by_contra hn
  obtain ⟨j, hj⟩ := ((k.hRK _ _ F.AlgNumbers _ _ x0 x0).1 c₀ h₀ (w + 1)).1 (by omega)
  obtain ⟨f, hFunctionCondition, -, ⟨e, f1⟩, f2⟩ := h.2 (Fin.cons c₀ j)
  refine hFunctionCondition (map_injective (algebraMap ℤ F.AlgNumbers) (algebraMap ℤ F.AlgNumbers).injective_int
    ((ZilberPink3.A.eq_zero_of_homogeneous_aeval_one_cons_eq_zero hj (f1.map _) ?_).trans (map_zero _).symm))
  have : (Fin.cons 1 fun i => co M x (j i) / co M x c₀ : Fin (w + 1 + 1) → ℂ) = (co M x c₀)⁻¹ • (co M x ∘ Fin.cons c₀ j) :=
    funext fun i => Fin.cases (inv_mul_cancel₀ h₀).symm (fun i => div_eq_inv_mul _ _) i
  rw [aeval_map_algebraMap, this, ← eval_map_int_cast_eq_aeval2, toFiltration_smul2 (f1.map _), eval_map_int_cast_eq_aeval2, f2, mul_zero]
theorem exists_algebraic_specialization (G : GeometricAndArithmeticHypotheses) (k : Inputs2) (b : factorization3) (L : RationalPeriodMap g M) {w Z : ℕ} (K : Subfield ℂ) [IsAlgClosed K]
    (c : F.Closed2 (siegelBlockMatrices g r) (F.formsOver (co M) F.AlgNumbers) (blockTest g r M w Z)) {x} (h : x ∈ blockTest g r M w Z) :
    ∃ W, OptimalWithin2 M (blockTest g r M w Z) W ∧ x ∈ W ∧ logDetDefect M W + complexDimension2 M W + growthRate K (co M x) ≤ sd x + w := by
  obtain ⟨⟨𝒯, hFamilySpec⟩, -⟩ := b.hDefMatrix g r M _ _ L.good
  have no := (G.f.hFieldInput _ _ _ _ _ hFamilySpec).1
  obtain ⟨g1, g2, hGenericCriterion⟩ := L.gen r K inferInstance x h.1
  have hGenericAtX := hGenericCriterion (projectiveLocus M K x) (mem_own_locus _ _ h.1) subset_rfl
  obtain ⟨W, hWAdmissible, hWOptimal, hWMeasureLe⟩ := exists_optimal_with_defect_le (SpecialSet2 := SpecialPointSystem M) (⟨Nat.sSup_mem ⟨0, MixedShimura2.K.ClosedLatticeEmbedding.chains_mono (MixedShimura2.ProjectiveTransfer.closed_subset_ambient g1.1)
    (MixedShimura2.K.ClosedLatticeEmbedding.zero_mem_chains g1)⟩ no.bdd, fun _ => le_csSup no.bdd⟩ : IsGreatest (F.chains2 (siegelBlockMatrices g r) (F.coordForm (co M)) (siegelBlockMatrices g r)) _)
    g1 (point_closure_subset_of_mem_closed (closed_of_coeff_set_subset (algebraic_numbers_le_alg_closed K) c) h)
  have hWMeasureLeX : logDetDefect M W ≤ logDetDefect M (projectiveLocus M K x) := hWMeasureLe
  obtain ⟨y, hYMemW, y2⟩ := (G.f.binaryTag _ _ _ _ _ hFamilySpec).1 W F.AlgNumbers hWAdmissible.1 (Algebraic.countable ℚ ℂ |>.mono fun _ h => mem_algebraicClosure_iff.1 h)
  have hWInvariantLeY : complexDimension2 M W ≤ complexDimension2 M (projectiveLocus M F.AlgNumbers y) := (G.f.hNSucc _ _ _ no).2.2.2.1 _ _ y2
  have hGenericY := (L.gen r F.AlgNumbers inferInstance y (hWAdmissible.2.1 hYMemW).1).2.1
  have hYEstimate := growthRate_le_of_mem_block k (hWAdmissible.2.1 hYMemW) (hFamilySpec.ne _ (hWAdmissible.2.1 hYMemW).1)
  exact ⟨W, hWAdmissible, hWOptimal (mem_own_locus _ _ h.1), by omega⟩
def appendLastRow {m v : ℕ} (y : Fin m × Fin v → ℂ) (u : Fin v → ℂ) (x : Fin (m + 1) × Fin v) : ℂ :=
  Fin.lastCases (u x.2) (fun i => y (i, x.2)) x.1
theorem degree_bound_of_split_last {m v D : ℕ} {Φ : (Fin (m + 1) × Fin v → ℂ) → ℂ} (h : ProductDatumExists D Φ) :
    (∀ u, ProductDatumExists D fun y => Φ (appendLastRow y u)) ∧ ∀ y, ProductDatumExists D fun u => Φ (appendLastRow y u) := by
  refine ⟨fun u => ?_, fun y => ?_⟩
  · convert h.sub2 fun x => Fin.lastCases (.inl (u x.2)) (fun i => .inr (i, x.2)) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [appendLastRow]
  · convert h.sub2 fun x => Fin.lastCases (.inr x.2) (fun i => .inl (y (i, x.2))) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [appendLastRow]
theorem splitLast_reassemble {m v : ℕ} (y : Fin (m + 1) × Fin v → ℂ) : appendLastRow (fun x => y (x.1.castSucc, x.2)) (fun i => y (Fin.last m, i)) = y := by
  ext ⟨i, x⟩
  induction i using Fin.lastCases <;> simp [appendLastRow]
theorem ProductDatumExists.mono {σ : Type} {d d' : ℕ} {f : (σ → ℂ) → ℂ} (h : ProductDatumExists d f) (l : d ≤ d') : ProductDatumExists d' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem hasEliminationPolynomials.mono {R R' : ℕ} (h : hasEliminationPolynomials g r M R) (l : R ≤ R') : hasEliminationPolynomials g r M R' := fun c =>
  let ⟨𝓔, a, b⟩ := h c
  ⟨𝓔, fun f x => ⟨(a f x).1.mono l (pow_le_pow_right₀ one_le_two l), (a f x).2⟩, b⟩

theorem auxiliary_bounds_le_tower {R μ j v n e M : ℕ} (b : GrowthBounds.ScaleAtLeast65536 R) (h1 : μ ≤ R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) (h5 : e ≤ R) (h6 : M ≤ R) :
    8 * M ^ 2 ≤ E 1 R ∧ μ + j * v + 2 + j * n ≤ E 1 R ∧ (e + 1) ^ (v + 1) ≤ E 1 R ∧ 1 + (v + 1) * e ≤ E 1 R ∧ 1 + j ≤ E 1 R :=
  ⟨le_E_one_of_Le b (Le.mul Le.discriminant_estimates_le_bound (Le.pow (Le.pairSub h6) Le.discriminant_estimates_le_bound)), le_E_one_of_Le b (Le.add (Le.add (Le.add (Le.pairSub h1)
    (Le.mul (Le.pairSub h2) (Le.pairSub h3))) Le.discriminant_estimates_le_bound) (Le.mul (Le.pairSub h2) (Le.pairSub h4))),
    le_E_one_of_Le b (Le.pow (Le.add (Le.pairSub h5) Le.discriminant_estimates_le_bound) (Le.add (Le.pairSub h3) Le.discriminant_estimates_le_bound)),
    le_E_one_of_Le b (Le.add Le.discriminant_estimates_le_bound (Le.mul (Le.add (Le.pairSub h3) Le.discriminant_estimates_le_bound) (Le.pairSub h5))), le_E_one_of_Le b (Le.add Le.discriminant_estimates_le_bound (Le.pairSub h2))⟩
theorem hLogHouseBound {R n : ℕ} (b : GrowthBounds.ScaleAtLeast65536 R) (h : n ≤ R) : (R + 2) ^ ZilberPink3.A.levelStepCount n ≤ E 1 R ∧ R + 1 ≤ E 1 R ∧ (R + 1) ^ n ≤ E 1 R :=
  ⟨le_E_one_of_Le b (Le.pow (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.mul (Le.pow Le.discriminant_estimates_le_bound (Le.mul (Le.add (Le.pairSub h) Le.discriminant_estimates_le_bound)
    (Le.add (Le.pairSub h) Le.discriminant_estimates_le_bound))) (Le.pow (Le.add (Le.pairSub h) Le.discriminant_estimates_le_bound) Le.discriminant_estimates_le_bound))), le_E_one_of_Le b (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound),
    le_E_one_of_Le b (Le.pow (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.pairSub h))⟩
theorem quadratic_bounds_le_tower {R j v n : ℕ} (b : GrowthBounds.ScaleAtLeast65536 R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) :
    R * R + R * R + j * v ≤ E 1 R ∧ j * n + 1 ≤ E 1 R ∧ (j + 1) * R ≤ E 1 R :=
  ⟨le_E_one_of_Le b (Le.add (Le.add (Le.mul (Le.pairSub le_rfl) (Le.pairSub le_rfl)) (Le.mul (Le.pairSub le_rfl) (Le.pairSub le_rfl)))
    (Le.mul (Le.pairSub h2) (Le.pairSub h3))), le_E_one_of_Le b (Le.add (Le.mul (Le.pairSub h2) (Le.pairSub h4)) Le.discriminant_estimates_le_bound),
    le_E_one_of_Le b (Le.mul (Le.add (Le.pairSub h2) Le.discriminant_estimates_le_bound) (Le.pairSub le_rfl))⟩
theorem hErr {Z R c n e : ℕ} (b : GrowthBounds.ScaleAtLeast65536 Z) (h1 : R ≤ Z) (h2 : c ≤ Z) (h3 : n ≤ Z) (h4 : e ≤ Z) :
    2 * (n * e + c * ((2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ R * Z)) + 1 ≤ E 1 Z :=
  le_E_one_of_Le b (Le.add (Le.mul Le.discriminant_estimates_le_bound (Le.add (Le.mul (Le.pairSub h3) (Le.pairSub h4)) (Le.mul (Le.pairSub h2) (Le.mul (Le.pow
    (Le.add (Le.add (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)) (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub le_rfl))) Le.discriminant_estimates_le_bound)
    (Le.pow (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.pairSub h1))) (Le.pairSub le_rfl))))) Le.discriminant_estimates_le_bound)
end MixedShimura2.periodMatrix3
