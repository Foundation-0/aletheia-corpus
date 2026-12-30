import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ}

private def halfConj (J : Mat g ℝ) : Mat g ℝ →ₗ[ℝ] Mat g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma halfConj_apply (J a : Mat g ℝ) :
    halfConj J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [halfConj, mul_assoc]

private lemma halfConj_mem {J : Mat g ℝ} {L : Submodule ℝ (Mat g ℝ)} (hJ : J * J = -1)
    (hN : Normal J L) {a : Mat g ℝ} (ha : a ∈ L) : halfConj J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [hJ, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, hJ, mul_neg_one]
  have key : halfConj J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [halfConj_apply]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma halfConj_mem_anticommuting {J : Mat g ℝ} (hJ : J * J = -1) (a : Mat g ℝ) :
    halfConj J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, hJ, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, hJ, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, halfConj_apply, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma halfConj_of_mem_anticommuting {J a : Mat g ℝ} (hJ : J * J = -1) (ha : a ∈ pp J) :
    halfConj J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, hJ, neg_one_mul, neg_neg]
  rw [halfConj_apply, h]
  module

private lemma finrank_eq_trace {J : Mat g ℝ} {L : Submodule ℝ (Mat g ℝ)} (hJ : J * J = -1)
    (hN : Normal J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((halfConj J).restrict fun _ ha => halfConj_mem hJ hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((halfConj J).restrict fun _ ha => halfConj_mem hJ hN ha) :=
    { map_mem := fun x => ⟨halfConj_mem hJ hN x.2, halfConj_mem_anticommuting hJ x⟩
      map_id := fun x hx => Subtype.ext (halfConj_of_mem_anticommuting hJ hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma trace_eq_sum {J : Mat g ℝ} {L : Submodule ℝ (Mat g ℝ)} (π : Mat g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, halfConj J a ∈ L) :
    LinearMap.trace ℝ L ((halfConj J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (halfConj J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((halfConj J).restrict hL _)]
  rfl

theorem projectionTraceContinuousIntegral_holds : ProjectionTraceContinuousIntegral := by
  intro g X _ s J L hs hJc hJ x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (halfConj (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [halfConj_apply]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn hJc
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [finrank_eq_trace (hJ z hz).1 (hJ z hz).2, trace_eq_sum π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end SiegelZilberPink.AxSchanuelOnArc
