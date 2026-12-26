/- Reading edition
Shows binomial row factor matrices commute with ring maps and bounds sums of local
dimension gains over pairs above a prime by a global height-type quantity.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.J.JetSymmetricPowerMatrixBounds
public import P.Auxiliary.M.MatrixGraphSubobjectDegree
public import P.ZeroEstimates.R.ReductionOfExtremesAndTensorSums
public import P.AuxiliaryBounds.R.RegularizedRowFactorBlocks
public import P.Auxiliary.R.RelativeSizeCalculusDimension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace RowFactorDimension

theorem binomial_row_factor_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (SupportReduction.binomialRowFactor t).map f = SupportReduction.binomialRowFactor (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [SupportReduction.binomialRowFactor]
  · by_cases hij : i = j <;> simp [SupportReduction.binomialRowFactor, Matrix.one_apply, hij]

theorem dim_comap_eq_dim_block_sum_sub_dim_map {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    FiniteRankModel.size2 (Λ.comap2 t) = FiniteRankModel.size2 ((⊤ : M.Sub ι).blockSum Λ) -
      FiniteRankModel.size2 (((⊤ : M.Sub ι).blockSum Λ).map (SupportReduction.binomialRowFactor t)) := by
  have h1 := FiniteRankModel.dim_eq_map_add_ker (SupportReduction.binomialRowFactor t) ((⊤ : M.Sub ι).blockSum Λ)
  have h2 := SupportReduction.dim_graph_eq_dim_comap t Λ
  unfold SupportReduction.evalGraphClosure at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem dim_sections_le_tau (p : Place2 L) {k : ℕ} (E : h.ExpansionData k) (E' : LocalModels.Data2 (h.A.res p.1.P).M k) (hE : E.IsReduction p E')
    (e : ℕ) (hfin : (h.matrixBlock p).tau2 (SupportReduction.binomialRowFactor (jetSymPowMatrix E.mappedLift E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R)) ≠ ∞) :
    FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) ≤
      ((h.matrixBlock p).tau2 (SupportReduction.binomialRowFactor (jetSymPowMatrix E.mappedLift E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.sectionSubmodule e = (SupportReduction.lam E.z E.R).comap2 ((jetSymPowMatrix E.mappedLift E.R e).map (algebraMap (𝓞 L) L)) :=
    product_le_sections_eq_comap (algebraMap (𝓞 L) L) E.toData2 E.mappedLift E.cast E.one e
  have h2 : E'.sectionSubmodule e = (SupportReduction.lam E'.z E'.R).comap2 ((jetSymPowMatrix E.mappedLift E'.R e).map p.1.ι) :=
    product_le_sections_eq_comap p.1.ι E' E.mappedLift hg E.one e
  have hΛ : SupportReduction.lam E'.z E.R = (h.res p).red (SupportReduction.lam E.z E.R) := by
    unfold SupportReduction.lam
    rw [ReductionData6.red_sigmaTensor]
    congr 1
    funext i
    rw [hz]
    simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := jetSymPowMatrix E.mappedLift E.R e
  set Λ := SupportReduction.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).blockSum Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).blockSum ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).red_add, ReductionData6.red_top2]
  have hReducedMapLe : ((h.res p).red S).map ((SupportReduction.binomialRowFactor t).map p.1.ι) ≤
      (h.res p).red (S.map ((SupportReduction.binomialRowFactor t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).red_shift_bounds _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((SupportReduction.binomialRowFactor t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((SupportReduction.binomialRowFactor t).map p.1.ι)) ≤ (h.matrixBlock p).tau2 (SupportReduction.binomialRowFactor t) S :=
    (h.res p).mapImage _ S
  have a1 := dim_comap_eq_dim_block_sum_sub_dim_map (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := dim_comap_eq_dim_block_sum_sub_dim_map (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← binomial_row_factor_map] at a1
  rw [← binomial_row_factor_map] at a2
  have a3 := (h.res p).dim_red S
  have hRestrictionMapBound := (h.res p).dim_red (S.map ((SupportReduction.binomialRowFactor t).map (algebraMap (𝓞 L) L)))
  have hRelAux := FiniteRankModel.rel_toReal_eq_dim_sub hReducedMapLe
  have hRelToRealLe := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

theorem local_dimension_gain_sum_le (P : Nat.Primes) {k : ℕ} (E : h.ExpansionData k) (hGenerated9 : h.W.Generated (SupportReduction.lam E.z E.R))
    (s : Finset (Place2 L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : Place2 L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : LocalModels.Data2 (h.A.res p.1.P).M k, E.IsReduction p E' ∧
      g p = FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) :
    ∑ p ∈ s, g p ≤
      h.A.localDefect P (SupportReduction.binomialRowFactor (reg2 h.ω (jetSymPowMatrix E.mappedLift E.R e)))
        (SubmoduleModel.Sub.blockSum ⊤ (h.e (SupportReduction.JetIndex E.R) (SupportReduction.lam E.z E.R))) := by
  set t := jetSymPowMatrix E.mappedLift E.R e
  set Λ := SupportReduction.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).blockSum Λ
  have hW : h.A.Generated (SubmoduleModel.Sub.blockSum (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (SupportReduction.JetIndex E.R) Λ)) :=
    ArithmeticModel.generated_direct_sum ArithmeticModel.generated_top (h.generated_e _ hGenerated9)
  have hfin : h.A.localMapDefect P (SupportReduction.binomialRowFactor (reg2 h.ω t))
      (SubmoduleModel.Sub.blockSum ⊤ (h.e (SupportReduction.JetIndex E.R) Λ)) ≠ ∞ :=
    ArithmeticModel.extendedLocalDefect_ne_top P (h.deg.summable _ _ hW)
  have hA : h.A.localMapDefect P (reg2 h.ω (SupportReduction.binomialRowFactor t)) (h.e _ S) =
      h.A.localMapDefect P (SupportReduction.binomialRowFactor (reg2 h.ω t)) (SubmoduleModel.Sub.blockSum ⊤ (h.e (SupportReduction.JetIndex E.R) Λ)) := by
    rw [RowFactorRegularization.extension_blockSum_top h.toExt Λ, RowFactorRegularization.reg_binomialRowFactor]
    exact ArithmeticModel.extendedLocalDefect_reindex P (Equiv.sumProdDistrib (Fin e) (SupportReduction.JetIndex E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.base_change3 P s hs (SupportReduction.binomialRowFactor t) S
  rw [hA] at hsum
  have hLocalValueNeTop : ∀ p ∈ s, (h.matrixBlock p).tau2 (SupportReduction.binomialRowFactor t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [ArithmeticModel.localDefect_eq_toReal]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.matrixBlock p).tau2 (SupportReduction.binomialRowFactor t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', hWitnessProperty, hgp⟩ := hg p hp
        rw [hgp]
        exact dim_sections_le_tau h p E E' hWitnessProperty e (hLocalValueNeTop p hp)
    _ = (∑ p ∈ s, (h.matrixBlock p).tau2 (SupportReduction.binomialRowFactor t) S).toReal := (ENNReal.toReal_sum hLocalValueNeTop).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end RowFactorDimension

end ZeroEstimates.Field
