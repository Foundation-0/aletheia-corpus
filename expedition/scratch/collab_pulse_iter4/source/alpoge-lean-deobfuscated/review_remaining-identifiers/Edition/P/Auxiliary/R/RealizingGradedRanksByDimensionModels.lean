/- Reading edition
Shows spans of scaled unit subobjects behave well under identity and block matrices,
homomorphisms and products, and constructs dimension models whose relative heights realize
prescribed graded rank values on finite label sets.
-/

module
public import P.Auxiliary.G.GradedRankModelsWithExpandedLabels

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GradedRankModels
open SubmoduleModel SubmoduleModel.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem mem_lineSub_iff {v : ρ → R} {U : M.Sub Unit} {x : ρ → M.W} :
    x ∈ (mapVector v U).1 ↔ ∃ y ∈ U.1, (fun k => v k • y ()) = x := by
  simp [mapVector, Sub.map, funext_iff, arithmeticAction_apply]

theorem span_one_eq_pow [DecidableEq ρ] (V : M.Sub Unit) : columnImageSpan (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  have hMemPowIff : ∀ x : ρ → M.W, x ∈ (V.pow ρ).1 ↔ ∀ k, (fun _ : Unit => x k) ∈ V.1 := fun x => by
    simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  apply le_antisymm
  · refine Finset.sup_le fun i _ x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_lineSub_iff.1 hx
    exact (hMemPowIff _).2 fun k => V.1.smul_mem ((1 : Matrix ρ ρ R) k i) hy
  · intro x hx
    rw [show x = ∑ k, fun j => (1 : Matrix ρ ρ R) j k • x k by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Finset.le_sup (f := fun i => mapVector (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ k)
      (mem_lineSub_iff.2 ⟨_, (hMemPowIff x).1 hx k, rfl⟩)

theorem span_from_cols_one_eq_sup_pow [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    columnImageSpan (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = columnImageSpan v U ⊔ V.pow ρ := by
  rw [← span_one_eq_pow]
  simp only [columnImageSpan, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem app_span {N : SubmoduleModel.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (columnImageSpan v U) = columnImageSpan v fun i => ψ.app Unit (U i) := by
  simp only [columnImageSpan, Hom.app_finset_sup, Hom.app_vectorImage]

variable {I : Type} {N : I → SubmoduleModel.{u} R}

theorem span_pi_sub (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    columnImageSpan v (fun i => piSub fun p => U p i) = piSub fun p => columnImageSpan v (U p) := by
  simp only [columnImageSpan, mapVector, ← piSub_map]
  exact (map_finset_sup (⟨⟨piSub, piSub_sup⟩, piSub_bot⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg piSub (funext fun p => Finset.sup_apply _ _ p))

theorem pi_sub_pow (V : ∀ p, (N p).Sub Unit) : (piSub V).pow ρ = piSub fun p => (V p).pow ρ := by
  simp only [pow_eq_finset_inf_comap, ← piSub_comap]
  exact (map_finset_inf (⟨⟨piSub, piSub_inf⟩, piSub_top⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg piSub (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : ShiftData T)

theorem exists_model_at_tower_stage (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteRankModel.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, ImportedBelow 𝓛 (l i)) →
      FiniteRankModel.size2 (M := M) (columnImageSpan v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, hU, -, hlg⟩ := (extendedGradedRank τ 𝓛 n).exists_surjective_strict_of_complete
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun v l hV hl => ?_⟩
  have h := hlg (fun i => (l i : WithTop T)) v
  rw [← Finset.sup_univ_eq_iSup] at h
  rw [columnImageSpan, h, ← rank_eq_original_of_below τ 𝓛 n hV hl v]
  rfl

theorem exists_model_realizing_rank (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteRankModel.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (columnImageSpan v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, hlg⟩ := exists_model_at_tower_stage τ 𝓛 n
  refine ⟨M, U, hU, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → FiniteRankModel.size2 (M := M) (columnImageSpan v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← span_from_cols_one_eq_sup_pow, ← τ.rank_append_shifted_identity φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : FiniteRankModel.size2 (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.rank_empty_columns φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [columnImageSpan, hr, FiniteRankModel.dim_pow] using h
  rw [FiniteRankModel.rel_eq_ofReal, ValuedLattice.rel_eq_val_sup_sub, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, key v l hl, FiniteRankModel.dim_pow, hw1,
    add_sub_cancel_right]

end AuxiliaryTheory.GradedRankModels
