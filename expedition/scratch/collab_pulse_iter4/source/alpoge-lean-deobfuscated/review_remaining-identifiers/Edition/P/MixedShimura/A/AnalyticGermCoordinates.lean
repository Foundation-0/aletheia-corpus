/- Reading edition
Defines coordinate index types and frame matrices for analytic germs of admissible points,
proves analyticity of local coordinate maps and stability of weakly special loci under
translates, and states germ existence.
-/

import P.MixedShimura.M.ModuleImportScaffold

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

variable {M : ℕ}
abbrev GermCoordIndex (𝒥 : AnalyticCoordinateData g r M) := EuclideanPlane (g + r) ⊕ PreservesUpper g r M ⊕ Fin 𝒥.n
abbrev TaggedCoordinateIndex (G ω : ℕ) := Bool × Option (Fin ω) × EuclideanPlane G
abbrev ExtendedGermCoordIndex (𝒥 : AnalyticCoordinateData g r M) (n ω : ℕ) := (GermCoordIndex 𝒥 ⊕ TaggedCoordinateIndex (g + r) ω) ⊕ (Fin n × GermCoordIndex 𝒥) ⊕ Fin ω ⊕ (Fin n × PreservesUpper g r M)
def ratio_scalar_descends {𝒥 : AnalyticCoordinateData g r M} {n ω : ℕ} (x : ExtendedGermCoordIndex 𝒥 n ω → ℂ) (ε : Bool) : CoordinateFamily (g + r) := Matrix.of fun i j =>
  x (inl (inr (ε, none, (i, j)))) + ∑ s, x (inr (inr (inl s))) * x (inl (inr (ε, some s, (i, j))))
structure Germ {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (𝔮 : Lie (g + r)) (p : CoordinateFamily (g + r)) (K : Subfield ℂ) (𝒥 : AnalyticCoordinateData g r M)
    (z ω : ℕ) {u : ℕ} (S : Fin u → ReducedFourVertexData r ℚ) (T : CoordinateFamily (g + r)) (x : ExtendedGermCoordIndex 𝒥 (z + u) ω → ℂ) : Prop where
  adm : IsAdmissibleExtension 𝔮 T
  mem : T ∈ 𝒥.Ω
  loc : T ∈ D.pointClosureOver F.AlgNumbers p
  val : ∀ k, x (inl (inl k)) = 𝒥.η T k
  rel : T * ratio_scalar_descends x true = ratio_scalar_descends x false
  det : (ratio_scalar_descends x true).det ≠ 0
  tan : ∀ P, Over K P → eval (fun k => x (inl k)) P = 0 → ∀ j,
    ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0
  exists_symm_witness : ∀ j, ∃ Δ : CoordinateFamily (g + r), Δ.IsSymm ∧ ∀ k, x (inr (inl (j, k))) = exists_periodic_growth_bound 𝒥.η T Δ k
  index_coord_eq : ∀ i k, x (inr (inl (Fin.natAdd z i, inr (inl k)))) =
    ((indexQuadraticForm (S i) k - indexQuadraticForm (S i) 𝒥.c₀ : ℚ) : ℂ) * x (inl (inl (inr (inl k))))
  inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0
  min : ∀ 𝒳 : Set (Set (CoordinateFamily (g + r))), 𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, TorsionMatrixCompatibility 𝔩 T ∧ X = lieLocus 𝔩 T) →
    (∀ T' ∈ siegelBlockMatrices g r, co M T' 𝒥.c₀ ≠ 0 →
      (∀ f, IsPolynomialOver K f → f (F.embed2 (co M) 𝒥.c₀ T) = 0 → f (F.embed2 (co M) 𝒥.c₀ T') = 0) → T' ∈ ⋃₀ 𝒳) →
    ∃ X ∈ 𝒳, T ∈ X ∧ ∀ 𝔩, TorsionMatrixCompatibility 𝔩 T → X ⊆ lieLocus 𝔩 T → ω ≤ hFinMod (𝔩 ⊓ specialHull 𝔲 T) T

theorem analytic_and_hasDerivAt_eta (b1 : hBOne) (𝒥 : AnalyticCoordinateData g r M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → EntryFunction (g + r)} {w : E}
    (hB : AnalyticAt ℂ B w) (h : ∀ᶠ s in 𝓝 w, Matrix.of (B s) ∈ 𝒥.Ω) (k : GermCoordIndex 𝒥) :
    AnalyticAt ℂ (fun s => 𝒥.η (Matrix.of (B s)) k) w ∧ ∀ y, HasDerivAt (fun t : ℂ => 𝒥.η (Matrix.of (B (w + t • y))) k)
      (exists_periodic_growth_bound 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w y)) k) 0 := by
  obtain ⟨m1, hMCondition, -, ψ, a1, a2⟩ := 𝒥.op _ h.self_of_nhds
  have hm := h.mono fun s hs => (𝒥.op _ hs).1
  obtain ⟨Ψ, p1, p2⟩ : ∃ Ψ : EntryFunction (g + r) → ℂ, AnalyticAt ℂ Ψ (B w) ∧
      ∀ᶠ T' : CoordinateFamily (g + r) in 𝓝[siegelBlockMatrices g r] (Matrix.of (B w)), 𝒥.η T' k = Ψ T' := by
    rcases k with k | k | k
    · exact ⟨fun T' => T' k.1 k.2, analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (analyticAt_id : AnalyticAt ℂ (fun (T' : EntryFunction (g + r)) i j => T' i j) (B w)) k.1) k.2,
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, analyticAt_normalized_theta b1 m1 hMCondition k, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨fun T' => ψ T' k, analyticAt_pi_iff.1 a1 k, a2.mono fun T' e => congrFun e k⟩
  have t : Tendsto (fun s => Matrix.of (B s)) (𝓝 w) (𝓝[siegelBlockMatrices g r] (Matrix.of (B w))) :=
    tendsto_nhdsWithin_iff.2 ⟨hB.continuousAt, hm⟩
  have e : (fun s => 𝒥.η (Matrix.of (B s)) k) =ᶠ[𝓝 w] Ψ ∘ B := t.eventually p2
  have hCompProperty := (p1.comp hB).congr e.symm
  refine ⟨hCompProperty, fun y => ?_⟩
  have e2 : (fun t : ℂ => 𝒥.η (Matrix.of (B w) + t • Matrix.of (fderiv ℂ B w y)) k) =ᶠ[𝓝 0]
      fun t => Ψ (B w + t • fderiv ℂ B w y) :=
    (tendsto_line_within m1 (fderiv_symm_of_eventually_symm hB.differentiableAt (hm.mono fun _ a => a.1) y)).eventually p2
  rw [exists_periodic_growth_bound, e2.deriv_eq, (hasDerivAt_line_of_differentiable p1.differentiableAt _).deriv]
  have := hasDerivAt_line_of_differentiable hCompProperty.differentiableAt y
  rwa [e.fderiv_eq, fderiv_comp w p1.differentiableAt hB.differentiableAt] at this

theorem image_weakly_special_translate (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {γ : SubFamily (g + r)} (hγ : FixesLowVectors γ)
    {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : (∃ 𝔩 T', TorsionMatrixCompatibility 𝔩 T' ∧ act2 γ.1 '' lieLocus (specialHull 𝔲 T) T = lieLocus 𝔩 T') ∧
    (T ∈ act2 γ.1 '' lieLocus (specialHull 𝔲 T) T → act2 γ.1 '' lieLocus (specialHull 𝔲 T) T ⊆ lieLocus (specialHull 𝔲 T) T) := by
  have A := (((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨t1, t2, hTCondition, hTRelation⟩ := (eq_zero_of_posDef_adjoint_trace G l hγ (conj_transport_special_hull G l hγ 𝔲 hT)).2.2 T hT
  refine ⟨⟨_, _, t1 (A.left_combined_of_linear_input l), hTCondition⟩, fun h => ?_⟩
  rw [hTCondition] at h ⊢
  have A' := (t2 A).mem_lie_domain_iff_admissible.1 h
  rw [← (t2 A).lie_domain_eq_of_admissible A']
  refine ((l.hPartitionInput g r _ T (A'.left_combined_of_linear_input l)).2.2.2.1 _ (A.left_combined_of_linear_input l)).2.2.2.1.2 ?_
  rw [(t2 A).mixed_dim_eq_kernel_add_projected l A', hTRelation]
  exact locus_dim_mono (le_inf (sup_le (A'.partner_le l) le_sup_right) le_rfl) T

def GermExistenceStatement : Prop := ∀ {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}, Good g M c 𝒯 →
  ∀ {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲}, D.Spec → ∀ {𝔮 : Lie (g + r)}, modular_uniform_below_budget g 𝔲 ≤ 𝔮 → ∀ {𝒮 : Set (AnalyticCoordinateData g r M)},
    (∀ T ∈ siegelBlockMatrices g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω) → ∀ {u : ℕ} {S : Fin u → ReducedFourVertexData r ℚ}, (∀ i, S i ∈ 𝔲) →
    (∀ a : Fin u → ℂ, ∑ i, a i • local_rules (realMatrix (S i)) = 0 → ∀ i, a i = 0) → ∀ {p : CoordinateFamily (g + r)}, IsAdmissibleExtension 𝔮 p →
      ∃ 𝒥 ∈ 𝒮, ∃ ω ∈ Set.Iic (hFinMod 𝔮 p), ∃ T x, Germ D 𝔮 p 𝒥.k₀ 𝒥 (D.algebraicCoordinateDimension p) ω S T x
end MixedShimura2
