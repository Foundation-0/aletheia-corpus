module
public import AbcConjecture.Foundations.WittJets.ExactJets.Submodules
import AbcConjecture.Foundations.WittJets.ExactJets.SmithNormalForm.Cover

@[expose] public section
noncomputable section
namespace AbcFoundations.WittJets
open JetTheory
variable {p m : ℕ} [Fact p.Prime] {N N₀ : Sm p m}

private theorem chain_of_fg (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (AA p m)).Finite := fg_iff_finite.1 hN
  refine Smith.reflTransGen_covBy (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem low_eq_diag (d : ℕ) : low p m d = diag (1 : FinitaryGLZModPow p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, Smith.gen (1 : FinitaryGLZModPow p m) (fun _ => m + 1) l = eA l := fun l => by
    rw [Smith.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (Smith.diag_le.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (Smith.gen_mem 1 _ ⟨l, hl⟩)

theorem exists_diag {d : ℕ} (h : N ≤ low p m d) : ∃ (g : FinitaryGLZModPow p m) (j : Fin d → ℕ),
    FinitaryGLRing.MemFiniteLevel g d ∧ FinitaryGLRing.MemFiniteLevel g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = diag g j := by
  have chain := chain_of_fg (fg_low d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, SubspacePoints.in_one d, SubspacePoints.in_inv (SubspacePoints.in_one d), fun _ => le_rfl, low_eq_diag d⟩
  | head cov _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := Smith.cover_frame hj cov
    refine ⟨g * g', _, SubspacePoints.in_mul hg hg', SubspacePoints.in_inv (SubspacePoints.in_mul hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem IsAdmissibleModule.exists_split (h : IsAdmissibleModule N) : ∃ g, Split g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := exists_diag hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := exists_diag (N := N ⊓ low p m d) inf_le_right
    have same : far g d = far 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [same, ← eq]; exact cof_eq hd)⟩

theorem chain_induction (hN : N.FG) (le : N₀ ≤ N) {P : Sm p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : FinitaryGLZModPow p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ diag g j →
      P (diag g j) → P (diag g (Function.update j l (j l + 1)))) : P N := by
  have chain := chain_of_fg hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain cov ih =>
    have below := ih (fg_of_le hN cov.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := exists_diag hd
    obtain ⟨g', l, -, pos, same, rfl⟩ := Smith.cover_frame hj cov
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← same] at up

end AbcFoundations.WittJets
