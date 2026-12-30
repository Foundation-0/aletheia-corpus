module

public import AbcConjecture.Foundations.Places.Tags.SylvesterRank.FiniteTagSets

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.TagRank
open PP PP.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : PP.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem span_one [DecidableEq ρ] (V : M.Sub Unit) : span (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_col.1 hx
    exact mem_pow.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => col (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine mem_col.2 ⟨x i, mem_pow.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem span_window [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    span (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = span v U ⊔ V.pow ρ := by
  rw [← span_one, span, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem app_span {N : PP.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (span v U) = span v fun i => ψ.app Unit (U i) := by
  simp only [span, map_finset_sup, Function.comp_def, ψ.app_col]

variable {I : Type} {N : I → PP.{u} R}

private theorem eq_piSub {A : (pi N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (pi N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (piSub S) = S p) → π.app ρ A = S p) :
    A = piSub S := by
  obtain ⟨S', rfl⟩ := piSub_bijective.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := exists_projHom (N := N) p
  rw [← h p π hπ, hπ]

theorem span_piSub (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    span v (fun i => piSub fun p => U p i) = piSub fun p => span v (U p) :=
  eq_piSub fun p π hπ => by simp only [app_span, hπ]

theorem pow_piSub (V : ∀ p, (N p).Sub Unit) : (piSub V).pow ρ = piSub fun p => (V p).pow ρ :=
  eq_piSub fun p π hπ => by simp only [π.app_pow, hπ]
end Span

variable {T : Type} [Preorder T] (τ : TagSys T)

theorem exists_level (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteLengthSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, Below 𝓛 (l i)) →
      FiniteLengthSystem.lg (M := M) (span v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (sylvester τ 𝓛 n).exists_len
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l h𝓛 hl => ?_⟩
  rw [← rank_coe τ 𝓛 n h𝓛 hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [FiniteLengthSystem.coe_iSup, span, coe_finsetSup, Finset.sup_univ_eq_iSup]

theorem exists_level_rel (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteLengthSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (span v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := exists_level τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have window : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      FiniteLengthSystem.lg (M := M) (span v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← span_window, ← τ.r_window φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := window (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [span, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.r_empty, zero_add] at empty
  rw [FiniteLengthSystem.rel_eq_ofReal, ValLat.rel_eq_sup, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length, empty]
  exact congrArg _ (sub_eq_of_eq_add (window v l hl))

end AbcFoundations.TagRank
