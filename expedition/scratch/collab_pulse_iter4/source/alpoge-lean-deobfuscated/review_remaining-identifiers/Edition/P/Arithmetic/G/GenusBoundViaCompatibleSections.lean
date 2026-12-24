/- Reading edition
Counts linearly independent compatible residue sections against finrank and degrees to
bound genus by residue genus, combining a Riemann–Roch type inequality with the regular
functions bundle.
-/

import P.Arithmetic.C.ComponentSectionBranchEvaluation

noncomputable section
namespace ArithmeticCore.Pipeline
namespace GenusBound
open coordinateData.V Module IsLocalRing IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem finsum_eq_sum_subtype {M : Type} [AddCommMonoid M] [Fintype ↥(residualTranscendenceLocus W f)] (g : ResidualTranscendentalValuation L W → M) :
    ∑ᶠ V ∈ residualTranscendenceLocus W f, g V = ∑ V : ↥(residualTranscendenceLocus W f), g V.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem finrank_pi_eq_sum {k ι : Type} [Field k] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (h : ∀ i, FiniteDimensional k (M i)) :
    finrank k (∀ i, M i) = ∑ i, finrank k (M i) := Module.finrank_pi_fintype k

def sectionsToResidues (c : Preliminaries5 W f) : towerBound4 c →ₗ[ResidueField W] ((V : ↥(residualTranscendenceLocus W f)) → V.1.residueField4) :=
  LinearMap.pi fun V => (riemannRochSpace (c.E V.1)).subtype.comp (LinearMap.proj V)

variable [IsAlgClosed (ResidueField W)] [∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4]

theorem card_le_finrank_of_linearIndependent (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W)) (hN : ∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f)
    [Fintype ↥(residualTranscendenceLocus W f)] {n : ℕ} (y : Fin n → ∀ V : ResidualTranscendentalValuation L W, V.residueField4) (hy : ∀ i, c.IsCompatibleSection (y i))
    (hi : LinearIndependent (ResidueField W) fun i (V : residualTranscendenceLocus W f) => y i V.1) :
    n ≤ finrank (ResidueField W) ((fiberConstantSubmodule f N).comap (evalAtBranchesMap c N hN)) := by
  let z : Fin n → towerBound4 c := fun i V => ⟨y i V.1, (hy i).1 V.1 V.2⟩
  have hz : ∀ i, z i ∈ (fiberConstantSubmodule f N).comap (evalAtBranchesMap c N hN) := fun i b b' e => by
    rw [eval_at_branches_map_apply, eval_at_branches_map_apply]
    exact (hy i).2 b.1 b'.1 (hN _ b.2) (hN _ b'.2) e
  have h1 : LinearIndependent (ResidueField W) z := LinearIndependent.of_comp (sectionsToResidues c) hi
  have h2 : LinearIndependent (ResidueField W)
      fun i => (⟨z i, hz i⟩ : ↥((fiberConstantSubmodule f N).comap (evalAtBranchesMap c N hN))) :=
    LinearIndependent.of_comp ((fiberConstantSubmodule f N).comap (evalAtBranchesMap c N hN)).subtype h1
  simpa using h2.fintype_card_le_finrank

variable [CharZero (ResidueField W)]

theorem finrank_add_genus_le_degree (hIndexJ : LargeDegreeDimensionAndApproximation) (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W)) (hN : ∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f)
    [Fintype ↥(residualTranscendenceLocus W f)] (hd : ∀ V ∈ residualTranscendenceLocus W f, 2 * V.g - 1 + (N.card : ℤ) ≤ (c.E V).degree) :
    (finrank (ResidueField W) ((fiberConstantSubmodule f N).comap (evalAtBranchesMap c N hN)) : ℤ) + ∑ V : ↥(residualTranscendenceLocus W f), (V.1.g - 1) + N.card ≤
      ∑ V : ↥(residualTranscendenceLocus W f), (c.E V.1).degree + (N.image fun b => b.localizedCoordinateSubring f).card := by
  have hr : LinearMap.range (evalAtBranchesMap c N hN) ⊔ fiberConstantSubmodule f N = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup_left ?_
    refine mem_range_eval_of_supported_on_set hIndexJ c N hN Set.univ (fun V hV _ => ?_) v fun b hb => absurd (Set.mem_univ _) hb
    have h1 := hd V hV
    have h2 := Finset.card_filter_le N fun b => b.1 = V
    omega
  have h1 := finrank_comap_add_eq_of_sup_range_eq_top (evalAtBranchesMap c N hN) (fiberConstantSubmodule f N) hr
  have h2 := finrank_agreement_le_card f N
  have h3 : finrank (ResidueField W) (↥N → ResidueField W) = N.card := by simp
  have h4 : finrank (ResidueField W) (towerBound4 c) = ∑ V : ↥(residualTranscendenceLocus W f), divisorSpaceDimension (c.E V.1) :=
    finrank_pi_eq_sum (fun V : ↥(residualTranscendenceLocus W f) => ↥(riemannRochSpace (c.E V.1))) fun _ => inferInstance
  have h5 : ((∑ V : ↥(residualTranscendenceLocus W f), divisorSpaceDimension (c.E V.1) : ℕ) : ℤ) + ∑ V : ↥(residualTranscendenceLocus W f), (V.1.g - 1) =
      ∑ V : ↥(residualTranscendenceLocus W f), (c.E V.1).degree := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have a := hd V.1 V.2
    have e : V.1.g = genus2 (ResidueField W) V.1.residueField4 := rfl
    have := (hIndexJ (ResidueField W) V.1.residueField4).1 (c.E V.1) (by omega)
    omega
  omega

end GenusBound
open GenusBound coordinateData.V Module IsLocalRing IntermediateField
open scoped Classical

theorem genus_bound_of_regular_functions (h : HypRegularFunctions) : SpecializationDegreeInequality := by
  intro K L _ _ _ _ _ _ W hW f hf c N hN
  obtain ⟨hA, hC, hV, -⟩ := h.basic K L W hW
  have := fun V : ResidualTranscendentalValuation L W => (hV V).1
  have : Fintype ↥(residualTranscendenceLocus W f) := (h.closure K L W hW f hf).1.fintype
  obtain ⟨hS, ⟨p, -, hpD, pE⟩, hT⟩ := h.sections K L W hW f hf
  have hF := (h.frame K L W hW f hf).1
  have tr : ∀ V ∈ residualTranscendenceLocus W f, Transcendental (ResidueField W) (V.reduce2 f) := fun V hm => ((hV V).2.2.1 f).1 hm
  have pd : ∀ V ∈ residualTranscendenceLocus W f, (p.E V).degree = finrank (ResidueField W)⟮V.reduce2 f⟯ V.residueField4 := fun V hm => by
    rw [pE V hm, degree_pole_divisor_eq_finrank (tr V hm)]
  have p1 : ∀ V ∈ residualTranscendenceLocus W f, 1 ≤ (p.E V).degree := fun V hm => by
    rw [pd V hm]
    have := finite_dimensional_over_parameter (tr V hm)
    exact_mod_cast finrank_pos
  have hDegSum : ∑ V : ↥(residualTranscendenceLocus W f), (p.E V.1).degree = p.D.degree := by
    rw [hpD, degree_pole_divisor_eq_finrank hf, ← hF, finsum_eq_sum_subtype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun V _ => pd V.1 V.2
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, 0 ≤ n ∧ ∀ V ∈ residualTranscendenceLocus W f, 2 * V.g - 1 + (N.card : ℤ) - (c.E V).degree ≤ n := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun V : ↥(residualTranscendenceLocus W f) =>
      2 * V.1.g - 1 + (N.card : ℤ) - (c.E V.1).degree).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun V hm' => (hm ⟨⟨V, hm'⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨d, -, hdEq, hdE⟩ := hT c p n
  have de : ∀ V, (d.E V).degree = (c.E V).degree + n * (p.E V).degree := fun V => by
    rw [hdE, map_add, map_zsmul, smul_eq_mul]
  have hDegEq : d.D.degree = c.D.degree + n * p.D.degree := by rw [hdEq, map_add, map_zsmul, smul_eq_mul]
  have h1 := finrank_add_genus_le_degree h.hCombination4 d N hN fun V hm => by
    have a := hn V hm
    have b := mul_le_mul_of_nonneg_left (p1 V hm) n0
    rw [de]
    linarith
  obtain ⟨e, -, -, hLattice, heSpec⟩ := h.lattice K L W hW f hf (riemannRochSpace d.D) inferInstance
  have he : ∀ i, InSubringSpan W.toSubring e (e i) := fun i =>
    ⟨Pi.single i 1, fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _, by simp [Pi.single_apply]⟩
  have h2 := card_le_finrank_of_linearIndependent d N hN (fun i V => V.reduce2 (e i))
    (fun i => ((hS d).2 (e i) ((heSpec _).1 (he i)).1 ((heSpec _).1 (he i)).2).2) hLattice
  have h3 := degree_add_one_le_dimension_add_genus d.D
  have h4 : ∑ V : ↥(residualTranscendenceLocus W f), (d.E V.1).degree =
      ∑ V : ↥(residualTranscendenceLocus W f), (c.E V.1).degree + n * p.D.degree := by
    rw [← hDegSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ => de V.1
  have h5 : (divisorSpaceDimension d.D : ℤ) ≤ finrank (ResidueField W) ((fiberConstantSubmodule f N).comap (evalAtBranchesMap d N hN)) := by exact_mod_cast h2
  rw [finsum_eq_sum_subtype, finsum_eq_sum_subtype]
  linarith

end ArithmeticCore.Pipeline
