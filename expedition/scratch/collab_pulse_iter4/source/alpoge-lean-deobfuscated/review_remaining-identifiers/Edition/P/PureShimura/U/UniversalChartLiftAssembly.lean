/- Reading edition
Combines finiteness, lifting, étale, integrality, initial structure, and level deepening
inputs to prove the universal chart lift data statement.
-/

import P.PureShimura.D.DerivationConstantsSubring
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.C.ChartLiftingAndCosetStatements
import P.PureShimura.E.EnvironmentLevelLiftingAndAssembly
import P.PureShimura.C.ConnectionUniquenessProofs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.N
open Matrix LatticeModel LatticeModel.TriBits IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L : ℕ} {a : LevelStructure2 e L} {A : Type} [CommRing A] {U : LocalChart4 e}
theorem core_structure_of_uniqueness (w : boundedFiberWitnesses) : X.LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) X.KeyAssumptions := X.core_structure_of_uniqueness PureShimura2.IsPrimrecBoundedIndex.parallelTransportUnique_holds PureShimura2.IsPrimrecBoundedIndex.transportPullback_holds PureShimura2.IsPrimrecBoundedIndex.gaugeNormalFormUnique_holds PureShimura2.IsPrimrecBoundedIndex.frobeniusStructureUnique_holds w
variable (ha : a ∈ e.𝒜 L)
include ha
omit ha
theorem universal_chart_lift_data (output : boundedFiberWitnesses) (el : liftingProperty) (quarterMin : AdmissibleExtension) (eps : EtaleDiagonalIdempotent) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (e3 : ChartDerivationBasis) (inc : GroupMembershipDescends) (chart_frobenius_lift_theorem : InitialStructureAndFrobeniusCriterion) (congruence_lifting_assembly : LevelStructureDeepening) : UniversalChartLiftData := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  ((core_structure_of_uniqueness output).conj2 ((X.lift_from_weight_family inc).conj2 ((X.lift_from_weight_family chart_frobenius_lift_theorem).conj2 (X.lift_from_weight_family congruence_lifting_assembly)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, chart_frobenius_lift_theorem⟩, _, congruence_lifting_assembly⟩ M hCoprime19 a ha => by
  classical
  have w := exists_rat_point_near output e.toLoc
  obtain ⟨-, -, hLoc, -, hBij, -, pathValue, -⟩ := output.2 p e.toLoc
  obtain ⟨B, y, hyProp, b⟩ := standardProductBasis (W := e.W) quarterMin w.1 ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2
  obtain ⟨n, ε, z, h⟩ := constantLift w e1 e2 e3 B
  have hRangeMem : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (pIdeal p A) A → natSmulCancels A → ∀ c ∈ sets2 a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (exists_idempotent_eq_one2 h.1 q v).elim fun i t => ⟨_, (h.at t (coe_coeff_ne_zero ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => hRangeMem _ _ x hLoc.2 connected_of_isDomain c k, fun A _ j x P q => hRangeMem A j x P.2 (connected_of_ideal_prime P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.On2 ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (hyProp i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨hcMem, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact eq_on_idempotent_component ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((connected_of_isDomain.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.comp_j_eq v).trans j).trans (filteredWindow (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, hvSpec⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι hcMem hLoc.2
      obtain ⟨i₀, t⟩ := exists_idempotent_eq_one2 h.1 connected_of_isDomain v₀
      have t : ∀ c ∈ sets2 a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (coe_coeff_ne_zero ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ sets2 a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.preserves_pairing_of_additivity w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.approxData.phi _ a ha).1) κ.lift13 hBij.1 h (sets2 a) (fun _ => coe_coeff_ne_zero ha y)
            (fun c k i => a.eq_one_of_pow_eq_one_of_reduction.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := iota_injective2 _ (q.trans (t c m))
        refine ((isUnit_of_not_p_dvd w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (coe_coeff_ne_zero ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.comp_j_eq r).symm⟩, fun r' ⟨q, q'⟩ => u _ (hvSpec _ ⟨q, (h1.comp_j_eq _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := constantLift w e1 e2 e3 U
    obtain ⟨i, t⟩ := exists_idempotent_eq_one2 h.1 (connected_of_ideal_prime c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (filteredWindow (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (coe_coeff_ne_zero ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : harm B U π := ⟨j, fun i => (congrArg π (hyProp i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) hLoc.2 (u.map e.ι)
    obtain ⟨r, hrSpec, k⟩ := up hLoc.2 el eps w e1 e3 (fun c m => (X.exists_pow_span_le _ hLoc.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (pathValue c).imp fun _ => (X.hMax2 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using p_dvd_map_of_p_dvd ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, hESpec, u'⟩ := e.approxData.contraction2 M hCoprime19 a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (isUnit_of_p_dvd_sub_unit hLoc.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp hrSpec) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.comp_j_eq _).trans (filteredWindow s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ hLoc.2
    obtain ⟨z', rfl⟩ := k ζ j' (isUnit_of_p_dvd_sub_unit hLoc.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.comp_j_eq _).symm.trans j', hESpec, h2.map z'⟩
  · have ok := Witness.selectedChart_withinBounds e ha l
    obtain ⟨I, rfl⟩ := (chart_frobenius_lift_theorem _ _ _ ok _ rfl _ U w κ.lift13).1 x nb.1 hu
    exact congruence_lifting_assembly _ _ _ ok _ rfl _ U w κ.lift13 I k (inner_frame_apply_eq_matrix_sum ha κ e1 inc l I))
end PureShimura2.FrobeniusChartsAndTransfer.N
