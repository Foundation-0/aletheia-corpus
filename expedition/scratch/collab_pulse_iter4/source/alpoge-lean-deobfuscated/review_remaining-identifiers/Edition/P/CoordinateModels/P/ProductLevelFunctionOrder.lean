/- Reading edition
Studies direct sums of level functions on product-valued random variables, proving
equivalence, nondegeneracy, monotonicity, limits, scaling and reindexing properties of the
order, together with projection identities for nested pairs.
-/

module

public import P.PrimeCoordinates.S.ShiftedStepFibreInterpolation
import P.PrimeCoordinates.I.IndependenceAndDeterminacy

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
open MetricCone PrimeCoordinates EquivariantIndependence
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def productLevelFunction (x : (SampleDomain → Γ) → W.M.F) (y : (SampleDomain → Δ) → W.M.F) (E : SampleDomain → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem nondegenerate_pair_of_reindex {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : SampleDomain → Γ} {B : SampleDomain → Δ}
    {A' : SampleDomain → Γ'} {B' : SampleDomain → Δ'} (h : Uniform2 (pair2 (pair2 A B) (pair2 A' B'))) :
    Uniform2 (pair2 (pair2 A A') (pair2 B B')) :=
  h.comp (uniform_fibers_equiv (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (SampleDomain → Γ) → W.M.F} {y y' : (SampleDomain → Δ) → W.M.F}
theorem eqv_product (hx : Eqv x) (hy : Eqv y) : Eqv (productLevelFunction x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := nondegenerate_pair_iff.1 hE
  rw [productLevelFunction, smul_box2, hx g _ a, hy g _ b]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem le_of_tendsto2 {xs : ℕ → (SampleDomain → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, Uniform2 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := nondegenerate_pair_iff.1 hE
  have t := fun (D : SampleDomain → Γ) (hD : Uniform2 D) =>
    (continuous_box.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem le_of_smul_le_smul {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem le_congr_right_of_nondegenerate {x'' : (SampleDomain → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, Uniform2 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (nondegenerate_pair_iff.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem le_comp_addEquiv (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (uniform_fibers_equiv (e.toEquiv.prodCongr e.toEquiv)))

theorem le_of_comp_addEquiv (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using le_comp_addEquiv e.symm h

end Limits

variable [W.IsDense]
theorem inFixedPolar_box_of_nondegenerate (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) {A : SampleDomain → Γ} {B : SampleDomain → Δ} (u : Uniform2 (pair2 A B)) :
    InFixedPolar (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := nondegenerate_pair_iff.1 u
  (invariantPart_and_polar_box_of_indep i (hx.outputNode A a) (hx.eqv.perm_apply_eq_of_fixes_torsion a) (hy.eqv.perm_apply_eq_of_fixes_torsion b)).2 (hy.outputNode B b)

theorem symmetric_product (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) : EquivariantPolarFamily (productLevelFunction x y) :=
  ⟨eqv_product hx.eqv hy.eqv, fun _ hE => inFixedPolar_box_of_nondegenerate hx hy hE⟩

theorem box_interchange_of_nondegenerate (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : Eqv y') {A A' : SampleDomain → Γ}
    {B B' : SampleDomain → Δ} (h : Uniform2 (pair2 (pair2 A B) (pair2 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (nondegenerate_pair_iff.1 u) (nondegenerate_pair_iff.1 u')
  exact (indep_product_formulas i (hx.outputNode A a) (hy.outputNode B b) (inFixedPolar_box_of_nondegenerate hx hy u)
    ((hx.eqv.perm_apply_eq_of_fixes_torsion a).mono (fst_factors_through_pair _ _)) ((hy.eqv.perm_apply_eq_of_fixes_torsion b).mono (snd_factors_through_pair _ _))
    ((hx'.perm_apply_eq_of_fixes_torsion a').mono (fst_factors_through_pair _ _)) ((hy'.perm_apply_eq_of_fixes_torsion b').mono (snd_factors_through_pair _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem product_mono (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (productLevelFunction x y) (productLevelFunction x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := nondegenerate_pair_iff.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_of_reindex hE)
  simp only [productLevelFunction, Prod.fst_add, Prod.snd_add]
  rw [box_interchange_of_nondegenerate hx hy hx' hy' (nondegenerate_pair_iff.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    box_interchange_of_nondegenerate hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem stabilizerProj_product_box (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : EquivariantPolarFamily y') {A A' : SampleDomain → Γ}
    {B B' : SampleDomain → Δ} (h : Uniform2 (pair2 (pair2 A B) (pair2 A' B'))) :
    stabilizerProj (pair2 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_of_reindex h)
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (nondegenerate_pair_iff.1 u) (nondegenerate_pair_iff.1 u')
  have hPairBoxA := (stabilizer_fixed_closed_subcone (pair2 A A')).1.box _
    ((hx.eqv.perm_apply_eq_of_fixes_torsion a).mono (fst_factors_through_pair _ _)) _ ((hx'.perm_apply_eq_of_fixes_torsion a').mono (snd_factors_through_pair _ _))
  have hPairBoxB := (stabilizer_fixed_closed_subcone (pair2 B B')).1.box _
    ((hy.eqv.perm_apply_eq_of_fixes_torsion b).mono (fst_factors_through_pair _ _)) _ ((hy'.eqv.perm_apply_eq_of_fixes_torsion b').mono (snd_factors_through_pair _ _))
  rw [box_interchange_of_nondegenerate hx hy hx' hy'.eqv h, box_comm, proj_box_eq_of_indep i.symm (fun _ _ e => e)
    (inFixedPolar_box_of_nondegenerate hy hy' u') hPairBoxB hPairBoxA, stabilizerProj]
  exact CompleteCATZeroSpace.proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hPairBoxA

omit [Fintype Γ] [W.IsDense] in
theorem stabilizerProj_add_left (A A' : SampleDomain → Γ) (u : W.M.F) :
    stabilizerProj (pair2 (fun ω => A ω + A' ω) A') u = stabilizerProj (pair2 A A') u :=
  stabilizer_proj_eq_of_mutual_dep (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem le_left_of_product_le (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : EquivariantPolarFamily y')
    (h : Le (productLevelFunction x y) (productLevelFunction x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := exists_nondegenerate_indep (Δ × Δ) hA.1
  have u : Uniform2 (pair2 (pair2 A fun ω => (F ω).1) (pair2 A' fun ω => (F ω).2)) :=
    nondegenerate_pair_of_reindex (nondegenerate_pair_iff.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := nondegenerate_pair_iff.1 u
  have s := shift v j fun c => c
  have e := congrArg (stabilizerProj (pair2 (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [productLevelFunction, Prod.fst_add, Prod.snd_add] at e
  rwa [stabilizerProj_product_box hx hy hx' hy' (nondegenerate_pair_iff.2 ⟨s.1, w, s.2⟩), stabilizerProj_add_left,
    stabilizerProj_product_box hx hy hx' hy' u] at e

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
