module

public import AbcConjecture.Foundations.Tiling.LevelZero
public import AbcConjecture.Foundations.Tiling.TilePencil
public import AbcConjecture.Foundations.Tiling.Symbols
public import AbcConjecture.Foundations.Tiling.ProductLaw
public import AbcConjecture.Foundations.Tiling.JoinLimit
public import AbcConjecture.Foundations.Tiling.Realization

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

theorem zeroModel_exists (F : Flat) (hF : F.Homog) : Nonempty (ZeroModel F) := by
  obtain ⟨r, hr, hs⟩ := exists_partyRank F
  have h0 : Level0 r := ⟨hs, hr.move, hr.chain, hr.add⟩
  obtain ⟨ρ⟩ := r.exists_windowRealization
  obtain ⟨m⟩ := h0.exists_model0 ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (SymbolProductModel r I I') := fun _ _ hd => exists_symbolProductModel hF hr h0 hd
  refine ⟨⟨m.W.N, h0.mass m, m.F, h0.move' m, h0.normal m, h0.add' m, productLaw h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E hv
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have hJ := tendsto_joinDeg h0 m w.A s ⟨fun i => ⟨(hv.1 i).1, (hv.1 i).2.1⟩, hv.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => tileVal (toIntegralFunctional F.toPFun (tilePlace E j L)) s I j L) hy
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (sysVal r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [tileVal]
    · have := ((hr.tile hF s I E hv (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold tileVal; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (hy : Filter ℕ), tileVal (toIntegralFunctional F.toPFun (tilePlace E j L)) s I j L ∈ U := by
    filter_upwards [inner, hJ (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end AbcFoundations.Tiling
