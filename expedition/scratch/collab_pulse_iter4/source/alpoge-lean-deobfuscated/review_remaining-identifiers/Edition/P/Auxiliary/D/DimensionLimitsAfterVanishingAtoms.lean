/- Reading edition
Shows that dimensions of rational lattice expressions converge whenever integrated step
dimensions converge, after discarding atoms forced to vanish, and that
dimension-preserving homomorphisms leave integrated step dimensions unchanged.
-/

module
public import P.Auxiliary.I.IntegratedColumnDimension

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory.GaussianLimits
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem exists_integer_span_presentation (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : FiniteRankModel.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → SubmoduleModel.Sub.columnImageSpan v (fun k => (a k).elim ⊤ (indexedStep y)) =
        columnSpan v' fun k => (a' k).elim ⊤ (indexedStep fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := exists_int_matrix_combine.{u} v
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k =>
    (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k => if (a k).elim False fun p => Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy => ?_⟩
  rw [hw, columnSpan_eq_span_cast]
  unfold SubmoduleModel.Sub.columnImageSpan
  refine Finset.sup_congr rfl fun k _ => ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, intMatrixCast]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, indexedStep, hy b, Filtration2.zero_step, SubmoduleModel.Sub.mapVector, intMatrixCast,
      show Matrix.of (fun (_ : ρ) (_ : Unit) => (0 : ℚ)) = 0 from rfl]

theorem tendsto_dim_span_of_tendsto {I : Type*} (l : Filter I) (M : I → FiniteRankModel.{u} ℚ) (hM : ∀ i, (M i).mass2 = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteRankModel.{u} ℚ) (hN : N.mass2 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (hInPolar : ∀ a, ¬Z a → ∀ b, (z a).extendedGroupLaw {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      HasStandardBasisColumns v → Tendsto (fun i => integratedStepDimension v (fun k => y i (a k)) β) l (𝓝 (integratedStepDimension v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteRankModel.size2 (M := M i) (SubmoduleModel.Sub.columnImageSpan v fun k => (a k).elim ⊤ (indexedStep (y i)))) l
      (𝓝 (FiniteRankModel.size2 (M := N) (SubmoduleModel.Sub.columnImageSpan v fun k => (a k).elim ⊤ (indexedStep z)))) := by
  obtain ⟨v', a', hs⟩ := exists_integer_span_presentation.{u} Z v a
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b => y i b.1
  let z' : {a // ¬Z a} → N.F := fun b => z b.1
  have key : Tendsto (fun i => FiniteRankModel.size2 (columnSpan v' fun k => (a' k).elim ⊤ (indexedStep (y' i)))) l
      (𝓝 (FiniteRankModel.size2 (columnSpan v' fun k => (a' k).elim ⊤ (indexedStep z')))) := by
    refine tendsto_column_dim_of_integral_limits l M hM y' N hN z' (fun b => hInPolar b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k => (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i => by rw [hs (M i) (y i) (hy i)]

theorem integral_stat_map_eq {K : Type} [Field K] {M N : FiniteRankModel.{u} K} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun k => FiniteRankModel.mapFiltration φ (hφ Unit) (y k)) β = integratedStepDimension v y β := by
  have e : ∀ U : κ → M.Sub Unit, columnSpan v (fun k => φ.app Unit (U k)) = φ.app ρ (columnSpan v U) := fun U => by
    simp only [columnSpan, hφ.app_iSup, SubmoduleModel.Hom.app_vectorImage]
  simp only [integratedStepDimension, normalizedStepDimension, FiniteRankModel.isoTransfer_step, e, hφ ρ]

end AuxiliaryTheory.GaussianLimits
