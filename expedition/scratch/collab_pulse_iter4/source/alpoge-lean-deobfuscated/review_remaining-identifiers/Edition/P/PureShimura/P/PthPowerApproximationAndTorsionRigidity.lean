/- Reading edition
Shows the base field is closed, that integral elements are approximated by p-th powers
modulo p via residue field representatives, and assembles the torsion reduction rigidity
statement.
-/

import P.PureShimura.C.ComplexModelOfValuedFrameworks
import P.PureShimura.P.PthPowerDecompositionOfPowerSeries

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace PureShimura2.MainAssembly2.ValuedFieldModels
open PureShimura2.uniformHeightOrSubspace.DiscriminantPrimeFactorBound Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem isClosed_field (u : AdicBranch.Upper p) : @IsClosed (BoundedEquationFamily u) _ (u.K : Set ℂ) := isSeqClosed_iff_isClosed.1 fun x a hx t => by
  obtain ⟨b, hDistLt4, hNormLe38⟩ := u.torsion_bound_of_projection_inputs x (((cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).comp
    (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))
  have e : a = b := tendsto_nhds_unique t ((tendsto_iff_norm_sub_tendsto_zero (E := BoundedEquationFamily u)).2 hDistLt4)
  rw [e]
  exact hNormLe38 hx
theorem exists_pth_power_approx_of_residues {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] {K : Subfield C}
    (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) {a : C} (a1 : ‖a‖ ≤ 1) : ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ < 1 := by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
  obtain ⟨b, hbMem15, hDistLt4⟩ := res t t1
  have hNormLe38 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact norm_sub_le_of_le5 t1 hDistLt4.le
  refine ⟨b, hbMem15, hNormLe38, lt_of_le_of_lt ?_ hDistLt4⟩
  simpa using norm_prod_sub_pow_le (Finset.range p) (fun _ => t) (norm_nonneg _) hNormLe38 fun _ => ⟨t1, le_rfl⟩
theorem exists_pth_power_mod_p2 (u : AdicBranch.Upper p) (a : u.W) : ∃ b, (p : u.W) ∣ a - b ^ p := by
  obtain ⟨a0, a1⟩ := (u.hW a).1 a.2
  obtain ⟨b, hbMem15, hDistLt4, hNormLe38⟩ : ∃ b ∈ u.K, u.v.ν b ≤ 1 ∧ u.v.ν (a - b ^ p) < 1 := exists_pth_power_approx_of_residues (C := BoundedEquationFamily u) u.exists_poly_derivation_extends.2 a1
  have m := sub_mem a0 (pow_mem hbMem15 p)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  refine ⟨⟨b, (u.hW b).2 ⟨hbMem15, hDistLt4⟩⟩, ⟨_, (u.hW _).2 ⟨div_mem m (natCast_mem u.K p), ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
  rw [map_div₀, div_le_one (u.v.ν.pos p0), u.v.hp.2]
  exact u.exists_poly_derivation_extends.1 _ m hNormLe38
theorem cyclotomic_of_mem_fixingTowerSet {u : AdicBranch.Upper p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {σ : AdicBranch.IsIntegralAutomorph} (h : σ ∈ fixingTowerSet u e t) (c : AdicBranch.IsCyclotomicCharacter2 (p := p) σ 1) :
    ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), σ a = a := by
  rintro a ((⟨f, rfl⟩ | ⟨j, rfl⟩) | ⟨j, z⟩)
  exacts [h.1 f, h.2 j, (c j a z).trans (root_eq_pow_one_appr j a z).symm]

theorem torsion_reduction_rigidity3 : TorsionReductionRigidity := fun p hp u e t O _ hTorsion hRoots u' s b r hBound ht r1 st h hG hχ mv => by
  obtain ⟨y, hYMem, hYSpec, y2⟩ := sector_and_auxiliary_inputs (C := BoundedEquationFamily u') hp.1 (norm_prime_lt_one3 u') (exists_pth_power_mod_p2 u) e t hRoots.1 hRoots.2 s u'.K (isClosed_field u')
    (fun a ha x => (u'.exists_poly_derivation_extends.1 a ha x).trans_eq u'.v.hp.2.symm) (fun f => ⟨(u'.hW _).1 (hBound f).1, (hBound f).2⟩) ht hTorsion.alg b r1 h
    (cyclotomic_of_mem_fixingTowerSet hG hχ) (fun a ha => ⟨st h hG a ha, st h.symm ⟨fun f => h.symm_apply_eq.2 (hG.1 f).symm,
      fun j => h.symm_apply_eq.2 (hG.2 j).symm⟩ a ha⟩) mv
  exact ⟨y, (hTorsion.int y).2 hYSpec, fun σ a c d => (Subfield.closure_le (t := RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ))).2
    (fun z hz => hz.elim (cyclotomic_of_mem_fixingTowerSet a c z) (d z)) hYMem, y2⟩
theorem twisted_wronskian_coset_rigidity : ImpliesTorsionReductionRigidity := fun _ _ _ => torsion_reduction_rigidity3

end PureShimura2.MainAssembly2.ValuedFieldModels
