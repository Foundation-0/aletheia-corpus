/- Reading edition
Builds SchemeDimensionModel F for positively homogeneous Flat F via PartitionFiltrationModel,
disjoint ProductExtension, and iterated atTop and hyperUltrafilter limits.
-/

module

public import P.Auxiliary.Q.QuantilePairingsForPartitionPathSums
public import P.Auxiliary.S.SchemeTensorLogarithmicLimit
public import P.Auxiliary.D.DisjointPathIndexWitness
public import P.Auxiliary.D.DisjointSupportedDimensionProducts
public import P.Auxiliary.C.ColumnDimensionIntegralLimit
public import P.Auxiliary.P.PreorderedMatrixFunctionalWitness

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem exists_witness_of_pos_homogeneous (F : Flat) (hF : F.PositivelyHomogeneous) : Nonempty (SchemeDimensionModel F) := by
  obtain ⟨r, hr, hs⟩ := exists_eigen_rank_limit F
  have h0 : PartitionFiltrationModel r := ⟨hs, hr.move, hr.gaussianRealizable_quantileInner_of_comparable, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_realization
  obtain ⟨m⟩ := h0.exists_filtration_model ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (ProductExtension r I I') := fun _ _ hd => nonempty_disjoint_index_witness hF hr h0 hd
  refine ⟨⟨m.W.N, h0.mass2 m, m.F, h0.dim_column_span_move_eq m, h0.gaussian_step_intersections m, h0.add' m,
      disjoint_dim_product_of_product_extensions h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E hWitness
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have hOuterLimit := tendsto_log_scheme_integrated_dim h0 m w.A s ⟨fun i => ⟨(hWitness.1 i).1, (hWitness.1 i).2.1⟩, hWitness.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => normalizedSchemeValue (ofFlat F.toTensorValuation
      (schemeLabels E j L)) s I j L) hyperUltrafilter
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (schemeValue r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [normalizedSchemeValue]
    · have := ((hr.schemeTensor hF s I E hWitness (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold normalizedSchemeValue; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ), normalizedSchemeValue (ofFlat F.toTensorValuation
      (schemeLabels E j L)) s I j L ∈ U := by
    filter_upwards [inner, hOuterLimit (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end AuxiliaryTheory.PlanarValuation
